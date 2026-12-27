module
public import TsunagiGrpc.Words
public import TsunagiGrpc.Door
public import Tsunagi.Data.Protobuf
/-! gRPC. One task has a connection, and does all the sending and taking for it (`carry`). The calls belong to other tasks. All meet in the cell `all`: whoever puts something there says `ring`, which wakes those who wait for it. So a slow call holds up no other, and a slow client only its own.

A call is a `call` for a server and an `asked` for a client. Nothing of it is open in Linux, but the types see to it that each is ended once. -/

@[expose] public section
namespace Tsunagi.grpc
open http2

/-! ## What all tasks share -/

/-- Which call: its link, its number there, what its bell is, and until when there is time. -/
structure Ref where
  key : Nat
  id : Nat
  bell : Nat
  deadline : Nat
/-- Calls that nobody has taken yet, the oldest first. -/
abbrev Queue := List (Ref × Request)

structure All where
  links : Std.HashMap Nat Link := ∅
  next : Nat := 1
  back : Queue := []
  front : Queue := []
  /-- For which a task has begun already. -/
  handed : Queue := []
  bells : List Nat := []
  /-- The program is about to end. -/
  leaving : Bool := false
  /-- The most bytes of a message, and the most calls at once over a connection. -/
  messageMost : Nat := 4194304
  callsMost : Nat := 100
  /-- For `health`. -/
  services : List String := []
  /-- For who asks: how many tasks wait for a connection, how many of `keep` are just making one, and why the last one could not. -/
  waiting : Nat := 0
  making : Nat := 0
  trouble : Option String := none
  failures : Nat := 0
  /-- The last connection that has ended before the server said anything. -/
  silent : Option Nat := none

namespace All
/-! Bells that belong to no link. -/
def callBell : Nat := ticketBase - 1
def openBell : Nat := ticketBase - 2
def wantBell : Nat := ticketBase - 3
def doneBell : Nat := ticketBase - 4

/-- Only when the server has said something: before that, nobody knows whether it is one, and whether it would see a call. -/
def usable (l : Link) : Bool := !l.server && l.settled && l.gone.isNone && !l.leaving && l.over.isNone && l.streams.size < l.most
/-- Does something with a link. It is taken out meanwhile, so that nothing large is copied. `own`: the task of the link does it, so nobody needs to wake that. -/
def on {α : Type} (a : All) (key : Nat) (own : Bool) (other : α) (f : Link → α × Link) : α × All :=
  match a.links[key]? with
  | none => (other, a)
  | some l =>
    let { links, bells, waiting, .. } := a
    let a := { a with links := ∅, bells := [] }
    let links := links.erase key
    let (out, l) := f l
    let ring := l.bells
    let l := { l with bells := [] }
    let bells := ring ++ bells
    let bells := if !own && (l.control.size > 0 || !l.busy.isEmpty || l.over.isSome) then linkBell key :: bells else bells
    let bells := if waiting > 0 && usable l then openBell :: bells else bells
    if l.closed && l.streams.isEmpty then (out, { a with links, bells := doneBell :: bells }) else
    (out, { a with links := links.insert key l, bells })

/-- What is wrong with a request, before anybody looks at it: then it gets an answer of HTTP. -/
def refusal (h : Headers) : Option String :=
  if h.lookup ":method" != some "POST" then some "405" else if !isGrpc ((h.lookup "content-type").getD "") then some "415" else none
/-- Puts new calls into the queue. `now` are milliseconds. -/
def admit (a : All) (key now : Nat) : All :=
  let (calls, a) := a.on key true [] fun l =>
    let fresh := l.fresh.reverse
    fresh.foldl (init := ([], { l with fresh := [] })) fun (calls, l) id => match l.streams[id]? with
      | none => (calls, l)
      | some s => match refusal s.headers with
        | some status =>
          -- First all of it, so that what is wrong with the rest is seen too. But not if it is much: nobody reads it.
          if s.broken.isSome then (calls, l.leave id) else
          if !s.ended && s.came.size < 100000 then (calls, { l with fresh := id :: l.fresh }) else
          let l := { l with control := putHeaders id false [(":status", status), ("content-type", "text/plain")] l.control }
          (calls, ((l.say id "This server speaks gRPC.\n".toUTF8).finish id none).leave id)
        | none =>
          let time := match (s.headers.lookup "grpc-timeout").bind timeoutOf with | some ms => min ms 31536000000 | none => 31536000000
          (({ key, id, bell := s.ticket, deadline := now + time }, { method := (s.headers.lookup ":path").getD "", headers := s.headers.filter fun (n, _) => !ours n }) :: calls, l)
  if calls.isEmpty then a else { a with back := calls ++ a.back, bells := callBell :: a.bells }

/-- The next call for which nobody works yet. One that was broken off meanwhile is passed over. -/
def hand : (fuel : Nat) → All → Bool × All
  | 0, a => (false, a)
  | fuel + 1, a => match a.front with
    | [] => if a.back.isEmpty then (false, a) else hand fuel { a with front := a.back.reverse, back := [] }
    | (r, q) :: front =>
      let a := { a with front }
      if ((a.links[r.key]?).bind (·.streams[r.id]?)).any (·.broken.isNone) then (true, { a with handed := a.handed ++ [(r, q)] })
      else hand fuel (a.on r.key false () fun l => ((), l.leave r.id)).2
end All

tsu cell all : All := {}

/-- how long a message may be that comes, 4 MB if nothing is said. For all connections -/
tsu function limitMessages (most : nat) -> ok writes all := ok { all with messageMost := most }
/-- how many calls may be there at once over one connection of a client, 100 if nothing is said. For connections that come after this -/
tsu function limitCalls (most : nat) -> ok writes all := ok { all with callsMost := max 1 most }
/-- the names of the services, such as `test.v1.Talk`, for who asks for `grpc.health.v1.Health` -/
tsu function serveNames (names : texts) -> ok writes all := ok { all with services := names }

tsu function nextBell -> bell (key : nat) | quiet writes all :=
  match all.bells with
  | [] => quiet all
  | b :: bells => bell b { all with bells := bells.dropWhile (· == b) }
/-- wakes all who wait for what has changed -/
tsu part ring -> done
  repeat
    nextBell
      | quiet => return done
      | bell => tell; continue

/-! ## A connection -/

tsu function enter (server : Bool, name : text, scheme : text) -> ok (key : nat) writes all :=
  let l := { Link.start server name all.next all.callsMost with scheme }
  let l := if all.leaving then l.retire else l
  ok all.next { all with links := all.links.insert all.next l, next := all.next + 1 }
tsu function bellOf (key : nat) -> ok (bell : nat) := ok (linkBell key)
tsu function took (key : nat, data : bytes, now : time) -> ok writes all :=
  let most := all.messageMost
  let ((), a) := all.on key true () fun l => ((), l.feed data most (now.ms / 1000))
  let a := if a.failures > 0 && a.links[key]?.any (fun l => !l.server && l.settled) then { a with trouble := .none, failures := 0 } else a
  ok (a.admit key now.ms)
/-- `over`: it is not needed any more, or something was wrong. `begun` is when it was made: who says nothing for ten seconds has to go -/
tsu function toSend (key : nat, begun : time, now : time) -> some (data : bytes) | nothing | over writes all :=
  match all.on key true (.none, true) fun l =>
    let (out, l) := l.pull
    ((out, l.over.isSome || (l.streams.isEmpty && (l.leaving || l.gone.isSome)) || (!l.settled && now.ms > begun.ms + 10000)), l) with
  | ((.some data, _), a) => some data a
  | ((.none, true), a) => over a
  | ((.none, false), a) => nothing a
/-- the connection has ended, and whoever waits for a call there has to look -/
tsu function leave (key : nat) -> ok writes all :=
  let silent := if all.links[key]?.any (fun l => !l.server && !l.settled) then .some key else all.silent
  let ((), a) := all.on key true () fun l => ((), l.close)
  ok { a with silent, bells := All.wantBell :: All.openBell :: a.bells }
/-- all the sending and taking of a connection, to its end -/
tsu part carry (conn : connection, key : nat) -> over
  after seconds=0 deadline=begun
  bellOf
  repeat
    after seconds=0 deadline=now
    toSend
      | over =>
        leave
        ring
        net.closeGently seconds=5
        return over
      | some =>
        ring
        Tsunagi.send
          | done => continue
          | err => close it=conn; leave; ring; return over
          | part =>
            -- Who takes nothing for a minute is not there any more.
            repeat
              after seconds=60
              net.receiveWhileSending most=65536
                | sent => break
                | eof | late | failed => close it=conn; leave; ring; return over
                | got =>
                  after seconds=0 deadline=now
                  took
                  ring
                  continue
            continue
      | nothing => ring
    after seconds=10
    net.receiveOrTold most=65536 key=bell
      | told | late => continue
      | eof | failed => close it=conn; leave; ring; return over
      | got =>
        after seconds=0 deadline=now
        took
        ring

tsu function forServer -> ok (server : Bool, name : text) := ok true ""
/-- for a server: a connection of a client, to its end. The calls over it go to whoever does `waitCall` -/
tsu part serveOn (conn : connection) -> over
  grpcDoor.prepare
    | failed => return over
  forServer
  grpcDoor.scheme
  enter
  carry
  return over

/-! ## Calls that come -/

/-- A call that has to be answered. It ends with `finish` or `reply`, or was broken off: then a part says `over`, and it is gone. -/
tsu state call of nothing with ref : Ref

tsu function handOver -> yes | no writes all :=
  match All.hand (all.back.length + all.front.length + 2) all with | (true, a) => yes a | (false, a) => no a
tsu function callBellOf -> ok (key : nat) := ok All.callBell
/-- waits for a call, over whatever connection. Then `split`, and let the new task do `takeCall` -/
tsu part waitCall -> ok
  callBellOf
  repeat
    handOver
      | yes => ring; return ok
      | no =>
        ring
        after seconds=3600
        waitTold
          | told | timeout => continue

tsu function handed -> ok (ref : Ref, request : Request) | none writes all :=
  match all.handed with | [] => none all | (r, q) :: rest => ok r q { all with handed := rest }

/-- What became of something that a task has asked for. `gone`: the call is over already. -/
inductive Now | ok | gone deriving DecidableEq

def withHead (l : Link) (id : Nat) (more : Headers) : Link := match l.streams[id]? with
  | some s => if s.said || s.broken.isSome || s.closing.isSome then l else { (l.change id ({ · with said := true })) with control := putHeaders id false (answerHead ++ more) l.control }
  | none => l
def alive (l : Link) (id : Nat) : Bool := (l.streams[id]?).any fun s => s.broken.isNone && !s.left
tsu function putMessage (ref : Ref, data : bytes) -> ok | gone writes all :=
  match all.on ref.key false false fun l => if alive l ref.id then (true, (withHead l ref.id []).say ref.id (framed data)) else (false, l.leave ref.id) with
  | (true, a) => ok a | (false, a) => gone a
tsu function putHead (ref : Ref, headers : Headers) -> ok writes all :=
  ok (all.on ref.key false () fun l => ((), withHead l ref.id (plain headers))).2
/-- the end of a call. If nothing was sent yet, all is in one piece -/
tsu function putStatus (ref : Ref, status : Status) -> ok writes all :=
  ok (all.on ref.key false () fun l => ((), match l.streams[ref.id]? with
    | .none => l
    | .some s =>
      let l := if s.broken.isSome then l else l.finish ref.id (some ((if s.said then [] else answerHead) ++ status.headers))
      l.leave ref.id)).2
/-- the last message and the end at once -/
tsu function putReply (ref : Ref, data : bytes) -> ok writes all :=
  ok (all.on ref.key false () fun l => ((), if alive l ref.id then (((withHead l ref.id []).say ref.id (framed data)).finish ref.id (some { : Status }.headers)).leave ref.id else l.leave ref.id)).2
tsu function isFull (ref : Ref) -> yes | no | gone reads all :=
  match (all.links[ref.key]?).bind (·.streams[ref.id]?) with
  | .none => gone
  | .some s => if s.broken.isSome then gone else if s.waiting < 65536 then no else yes
tsu function timeOf (ref : Ref) -> ok (key : nat, deadline : time) := ok ref.bell ⟨ref.deadline⟩
tsu function letGo (ref : Ref) -> ok writes all := ok (all.on ref.key false () fun l => ((), l.leave ref.id)).2
tsu function tooLate -> ok (status : Status) := ok (.deadlineExceeded)

/-- ends a call with a status. If the client has gone meanwhile, nothing happens -/
tsu part finish (call : call, status : Status) -> done
  call.open it=call
  putStatus
  ring
  return done
/-- one message for the client, and the good end of the call. That is all for a method without streams -/
tsu part reply (call : call, data : bytes) -> done
  call.open it=call
  putReply
  ring
  return done
/-- headers for the client before the first message. Later ones are too late, and nobody gets them -/
tsu part sendHeaders (call : call, headers : Headers) -> ok (call : call)
  call.open it=call
  putHead
  ring
  call.make it=call
  return ok
/-- one message of several for the client. It waits while the client takes nothing. `over`: the client has gone, or there is no more time, and the call is ended already -/
tsu part send (call : call, data : bytes) -> ok (call : call) | over
  call.open it=call
  putMessage
    | gone => ring; return over
  ring
  timeOf
  repeat
    isFull
      | gone => letGo; ring; return over
      | no => call.make it=call; return ok
      | yes =>
        waitTold
          | told => continue
          | timeout => tooLate; putStatus; ring; return over

tsu function earlier (ref : Ref, until_ : time) -> ok (key : nat, deadline : time) := ok ref.bell ⟨min ref.deadline until_.ms⟩
tsu function where_ (ref : Ref, until_ : time, now : time) -> on | done | late | gone reads all :=
  if !(all.links[ref.key]?).any (alive · ref.id) then gone else if until_.ms ≤ now.ms then done else if ref.deadline ≤ now.ms then late else on
/-- waits until then, for work that takes time elsewhere. `over`: the client has gone meanwhile, or there is no more time, and the call is ended already -/
tsu part pause (call : call, until_ : time) -> ok (call : call) | over
  call.open it=call
  earlier
  repeat
    after seconds=0 deadline=now
    where_
      | done => call.make it=call; return ok
      | gone => letGo; ring; return over
      | late => tooLate; putStatus; ring; return over
      | on =>
        waitTold
          | told | timeout => continue

tsu function nextMessage (ref : Ref) -> got (data : bytes) | last | wait | gone | bad (status : Status) writes all :=
  let most := all.messageMost
  match all.on ref.key false .none fun l => if !alive l ref.id then (.none, l) else let (m, l) := l.message ref.id most; (some m, l) with
  | (.none, a) => gone a
  | (.some m, a) => match m with
    | .ok 0 data => got data a
    | .ok _ _ => bad (.unimplemented "this side does not unpack messages") a
    | .long n => bad (.resourceExhausted s!"a message of {n} bytes, and no more than {most} are allowed") a
    | .wait => wait a
    | .last => last a
    | .cut => bad (.internal "the last message is not whole") a
/-- the next message of the client. `last`: it will send no more. `over`: it has gone, there is no more time, or it sends nonsense, and the call is ended already -/
tsu part receive (call : call) -> got (call : call, data : bytes) | last (call : call) | over
  call.open it=call
  timeOf
  repeat
    nextMessage
      | got => ring; call.make it=call; return got
      | last => call.make it=call; return last
      | gone => letGo; ring; return over
      | bad => putStatus; ring; return over
      | wait =>
        ring
        waitTold
          | told => continue
          | timeout => tooLate; putStatus; ring; return over
tsu function justOne -> ok (status : Status) := ok (.unimplemented "this method takes just one message")
tsu function keepData (data : bytes) -> ok (first : bytes) := ok data
tsu function sameData (first : bytes) -> ok (data : bytes) := ok first
/-- the one message of a method that takes no stream -/
tsu part receiveOne (call : call) -> ok (call : call, data : bytes) | over
  receive
    | over => return over
    | last => justOne; finish; return over
  keepData
  receive
    | over => return over
    | got => justOne; finish; return over
  sameData
  return ok

/-! ## Health (`grpc.health.v1`): balancers ask for it, to know whom to send calls -/

tsu function isHealth (request : Request) -> check | watch | no := match request.method with
  | "/grpc.health.v1.Health/Check" => check | "/grpc.health.v1.Health/Watch" => watch | _ => no
/-- 1: we work. 2: we are about to end. 3: there is no such service -/
def healthOf (all : All) (data : ByteArray) : Nat :=
  let name := (proto.fold data "" fun s n r => if n == 1 then proto.string.get r s id else some s).getD ""
  if !name.isEmpty && !all.services.contains name then 3 else if all.leaving then 2 else 1
tsu function health (data : bytes) -> ok (code : nat, answer : bytes) reads all :=
  let code := healthOf all data; ok code (proto.uint32.put 1 code.toUInt32 .empty)
tsu function isKnown (code : nat) -> yes | no (status : Status) := if code == 3 then no (.notFound "no such service") else yes
tsu function watched (ref : Ref, data : bytes, code : nat) -> same | new | gone reads all :=
  if !(all.links[ref.key]?).any (alive · ref.id) then gone else if healthOf all data == code then same else new
/-- `no`: the call is about something else -/
tsu part answerHealth (call : call, request : Request) -> done | no (call : call)
  isHealth
    | no => return no
    | check =>
      receiveOne
        | over => return done
      health
      isKnown
        | no => finish; return done
      reply data=answer
      return done
    | watch =>
      receiveOne
        | over => return done
      repeat
        health
        send data=answer
          | over => return done
        repeat
          call.open it=call
          timeOf
          after seconds=5
          waitTold
            | told | timeout => watched
                | gone => letGo; ring; return done
                | new => call.make it=call; break
                | same => call.make it=call; continue

/-- in the new task after `waitCall`: the call that is waiting. `none`: there is nothing for you to do, so `finish` -/
tsu part takeCall -> ok (call : call, request : Request) | none
  handed
    | none => return none
  call.make it=call
  answerHealth
    | done => return none
  return ok
/-- what a server says when nobody has the method -/
tsu function noMethod (request : Request) -> ok (status : Status) := ok (.unimplemented s!"there is no method {request.method}")

/-! ## The end of a server -/

tsu function retire -> ok writes all :=
  ok { all with leaving := true, links := all.links.map fun _ l => l.retire, bells := all.links.toList.map (linkBell ·.1) ++ all.bells }
tsu function isEmpty -> yes | no (key : nat) reads all := if all.links.isEmpty then yes else no All.doneBell
/-- takes no more calls, tells all clients so, and waits until those that are there have ended, or for `seconds`. New clients are told so at once. After that the program can `exit` -/
tsu part drain (seconds : nat) -> done | late
  retire
  ring
  after
  repeat
    isEmpty
      | yes => return done
    waitTold
      | told => continue
      | timeout => return late

/-! ## Who asks -/

tsu function wanted -> yes | no (key : nat) | over writes all :=
  if all.leaving then over all
  -- One at a time, and only if there is none that takes a call.
  else if all.waiting > 0 && all.making == 0 && !all.links.any (fun _ l => All.usable l || (!l.settled && l.over.isNone)) then yes { all with making := 1 }
  else no All.wantBell all
tsu function forClient (server : Server) -> ok (client : Bool, name : text) writes all := ok false server.name { all with making := 0 }
/-- `bad`: the server has ended it before it has said anything -/
tsu function wasGood (key : nat) -> yes | bad (why : text) reads all := if all.silent != some key then yes else bad "the server has ended the connection before it said anything"
tsu function noLuck (why : text) -> ok (milliseconds : nat) writes all :=
  ok (min 30000 (500 * 2 ^ min all.failures 6)) { all with making := 0, trouble := .some why, failures := all.failures + 1, bells := All.openBell :: all.bells }
tsu function tryAgain -> ok writes all := ok { all with trouble := .none }

/-- makes a connection to a server when there is a call for it, and a new one when that has ended, until `stop`. This is a task of its own. Begin two of them: a server that ends a connection lets the old calls go on, and then the other one takes the new ones -/
tsu part keep (server : Server) -> over
  repeat
    wanted
      | over => return over
      | no =>
        after seconds=3600
        waitTold
          | told | timeout => continue
      | yes =>
        grpcDoor.reach
          | failed =>
            noLuck
            ring
            afterMilliseconds
            -- Meanwhile all calls fail at once, with the same words.
            sleepUntil
            tryAgain
            continue
        forClient
        grpcDoor.scheme
        enter server=client
        ring
        carry
        wasGood
          | yes => continue
          | bad =>
            noLuck
            ring
            afterMilliseconds
            sleepUntil
            tryAgain
            continue

/-- A call that we have made. It ends when `over` gives its status, or with `cancel`. -/
tsu state asked of nothing with ref : Ref

tsu function wait -> ok writes all := ok { all with waiting := all.waiting + 1, bells := All.wantBell :: all.bells }
tsu function waited -> ok writes all := ok { all with waiting := all.waiting - 1 }
/-- What became of a new call. -/
inductive Placed | ok (ref : Ref) | full | no (status : Status)
def placeIn (all : All) (method : String) (headers : Headers) (deadline now : Nat) : Placed × All :=
  let best := all.links.fold (init := (none : Option (Nat × Nat))) fun best key l =>
    if All.usable l && best.all (fun (_, n) => l.streams.size < n) then some (key, l.streams.size) else best
  if !goodValue method || !method.startsWith "/" then (.no (.internal "this is no method"), all) else
  if all.leaving then (.no (.unavailable "this program is about to end"), all) else
  match best with
  | none => (match all.trouble with | some why => .no { code := 14, message := why, untouched := true } | none => .full, all)
  | some (key, _) => all.on key false .full fun l =>
      let h := [(":method", "POST"), (":scheme", l.scheme), (":path", method), (":authority", l.name), ("content-type", "application/grpc"), ("te", "trailers"), ("grpc-timeout", timeoutText (deadline - now))] ++ plain headers
      match l.open h with
      | some (id, l) => (.ok { key, id, bell := l.ticket id, deadline }, l)
      | none => (.full, l)
/-- Over the connection with the fewest calls. -/
tsu function place (method : text, headers : Headers, deadline : time, now : time) -> ok (ref : Ref) | full (key : nat) | no (status : Status) writes all :=
  match placeIn all method headers deadline.ms now.ms with
  | (.ok ref, a) => ok ref a
  | (.full, a) => full All.openBell a
  | (.no st, a) => no st a
/-- begins a call with streams. `headers` go with it; take `noHeaders` if there are none. `seconds` is for all of it, to its end -/
tsu part openCall (method : text, headers : Headers, seconds : nat) -> ok (call : asked) | failed (status : Status)
  after
  wait
  repeat
    after seconds=0 deadline=now
    place
      | ok => waited; ring; asked.make it=call; return ok
      | no => waited; ring; return failed
      | full =>
        ring
        waitTold
          | told => continue
          | timeout => waited; tooLate; return failed
tsu function noHeaders -> ok (headers : Headers) := ok []

/-- How it ended, if it did. -/
def statusOf (s : Stream) : Status := match s.broken with
  | some n => if s.heard && s.ended then (Status.of s.trailers).getD (ofFault n) else ofFault n
  | none =>
    let code := (s.headers.lookup ":status").getD ""
    -- Without any message all is in the first headers.
    match Status.of (if s.trailers.isEmpty then s.headers else s.trailers) with
    | some st => st
    | none => if code != "200" then ofHttp code else .unknown "the answer has no status"
def lost : Status := .unavailable "the connection has ended"
/-- We need no more of it. -/
def _root_.Tsunagi.http2.Link.abandon (l : Link) (id : Nat) : Link := match l.streams[id]? with
  | some s => (if s.done || s.broken.isSome then l else l.reset id fault.cancel).leave id
  | none => l
tsu function abandon (ref : Ref) -> ok writes all := ok (all.on ref.key false () fun l => ((), l.abandon ref.id)).2
/-- What a call has for who made it. -/
inductive Answered | got (data : ByteArray) | over (status : Status) | wait
def answerIn (all : All) (ref : Ref) : Answered × All :=
  let most := all.messageMost
  all.on ref.key false (.over lost) fun l => match l.streams[ref.id]? with
    | none => (.over lost, l)
    | some s =>
      let other := s.heard && !isGrpc ((s.headers.lookup "content-type").getD "")
      if other || (s.broken.isSome && !(s.ended && s.whole)) then (.over (statusOf s), l.abandon ref.id) else
      let (m, l) := l.message ref.id most
      match m with
      | .last => (.over (statusOf s), l.abandon ref.id)
      | .cut => (.over (.internal "the last message is not whole"), l.abandon ref.id)
      | .long n => (.over (.resourceExhausted s!"a message of {n} bytes, and no more than {most} are allowed"), l.abandon ref.id)
      | .ok flag data => if flag == 0 then (.got data, l) else (.over (.internal "a packed message, which nobody asked for"), l.abandon ref.id)
      | .wait => (.wait, l)
tsu function answerNext (ref : Ref) -> got (data : bytes) | over (status : Status) | wait writes all :=
  match answerIn all ref with
  | (.got data, a) => got data a
  | (.over st, a) => over st a
  | (.wait, a) => wait a
/-- the next message of the server. `over`: there is no other, and this is how it ended. Look at `status.code`, 0 is good -/
tsu part nextAnswer (call : asked) -> got (call : asked, data : bytes) | over (status : Status)
  asked.open it=call
  timeOf
  repeat
    answerNext
      | got => ring; asked.make it=call; return got
      | over => ring; return over
      | wait =>
        ring
        waitTold
          | told => continue
          | timeout => abandon; ring; tooLate; return over
tsu function putAsk (ref : Ref, data : bytes) -> ok writes all := ok (all.on ref.key false () fun l => ((), l.say ref.id (framed data))).2
tsu function putEnd (ref : Ref) -> ok writes all := ok (all.on ref.key false () fun l => ((), l.finish ref.id .none)).2
/-- one message of several for the server. It waits while the server takes nothing. If the call has ended meanwhile, the message is lost, and `nextAnswer` says how it ended -/
tsu part askMore (call : asked, data : bytes) -> ok (call : asked)
  asked.open it=call
  putAsk
  ring
  timeOf
  repeat
    isFull
      | gone | no => asked.make it=call; return ok
      | yes =>
        waitTold
          | told => continue
          | timeout => asked.make it=call; return ok
/-- the server gets no more messages. It can still answer -/
tsu part endAsking (call : asked) -> ok (call : asked)
  asked.open it=call
  putEnd
  ring
  asked.make it=call
  return ok
/-- the answer is not needed any more, and the server is told so -/
tsu part cancel (call : asked) -> done
  asked.open it=call
  abandon
  ring
  return done

tsu function twice -> ok (times : nat) := ok 2
/-- The one message, and a good status after it. -/
tsu function hasOne (status : Status) -> yes | no (status : Status) := if status.code == 0 then yes else no status
tsu function noneCame (status : Status) -> ok (status : Status) := ok (if status.code == 0 then .internal "the server sent no message" else status)
tsu function tooMany -> ok (status : Status) := ok (.internal "the server sent more than one message")
tsu function mayRepeat (status : Status, times : nat) -> yes (times : nat) | no :=
  if status.untouched && times > 0 then yes (times - 1) else no
/-- one question, one answer. `seconds` is for all of it. If the server has not seen the question, for example since it is about to end, it is asked again -/
tsu part askWith (method : text, headers : Headers, data : bytes, seconds : nat) -> ok (data : bytes) | failed (status : Status)
  twice
  repeat
    openCall
      | failed => return failed
    askMore
    endAsking
    nextAnswer data=answer
      | over => mayRepeat
          | yes => continue
          | no => noneCame; return failed
    nextAnswer data=more
      | got => cancel; tooMany; return failed
    hasOne
      | no => return failed
    sameData first=answer
    return ok
/-- the same without headers -/
tsu part ask (method : text, data : bytes, seconds : nat) -> ok (data : bytes) | failed (status : Status)
  noHeaders
  askWith
    | failed => return failed
  return ok

/-- ends `keep`, and with it the connections, when the calls that are there have ended -/
tsu part stop -> ok
  retire
  ring
  return ok

end Tsunagi.grpc
