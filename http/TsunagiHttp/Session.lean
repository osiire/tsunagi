module
public import TsunagiHttp.Server
public import TsunagiHttp.Message
public import Tsunagi.Door
/-! HTTP/1.1 for clients that stay: one request after the other over the same connection. `welcome` makes a `client` of a connection, `nextRequest` waits for a request, and then the connection is `owing`, as in `Server.lean`. Only an answer makes it a `client` again. So no request stays without an answer, none gets two, and nobody asks for the next one before.

What is wrong with a request is answered here, and `over` always means that the connection is closed already. -/

@[expose] public section

/-! Whether the server is to end. It is one for `http` and `https`, so it stands outside of both. -/
namespace Tsunagi.httpEnd
/-- From `http.drain` on. An `updateWhen` of the program in which a browser listens without an end reads this too, and has an outcome for it: else `drain` waits for that browser in vain -/
tsu cell ending : Bool := false
tsu update begin -> ok of ending := ok true
tsu function isNear -> yes | no reads ending := if ending then yes else no
/-- waits until it is so -/
tsu updateWhenBy comes -> ok reads ending := if ending then ok else wait
end Tsunagi.httpEnd

namespace Tsunagi.http

/-- What a client has sent already, and how many answers it had. -/
structure Rest where
  data : ByteArray := .empty
  count : Nat := 0
  counted : Bool := false
  /-- What the log shows of this client, in each of its requests. -/
  context : log.Fields := {}
  /-- What the lines of the library show of it. -/
  peer : log.Fields := {}

/-- a connection without a request that waits for its answer -/
tsu state client of connection with left : Rest

/-! ## Clients that say nothing

They stay, so that they need not connect again, but each holds a seat of `door`. So there is a limit. Whoever may not stay has to hear of it in the head of the answer, or its next request could be on the way when the connection is closed. So a client is counted before the answer goes out, and until its next request comes. An answer whose length nobody knows can go on for hours, and somebody who listens is not silent: there the head only looks whether there is room, and the client is counted at the end. -/

tsu cell idleClients : nat := 0
tsu cell mostIdle : nat := 32
/-- how many clients may stay without a request at a time. Take less than `door.next` allows, or silent ones could keep all others out. It is 32 if nothing is said. Whoever comes after that gets `Connection: close` with the answer, and has to connect again -/
tsu function limitIdle (most : nat) -> ok writes mostIdle := ok most
/-- before the head of an answer whose length is known: from here on the client is counted, or may not stay -/
tsu function mayStay (now : Exchange) -> ok (now : Exchange) reads mostIdle writes idleClients :=
  if !now.willIdle then ok now idleClients
  else if idleClients < mostIdle then ok { now with counted := true } (idleClients + 1)
  else ok { now with stays := false } idleClients
/-- the same for an answer without a known length. Nobody is counted yet -/
tsu function mayStayLater (now : Exchange) -> ok (now : Exchange) reads mostIdle, idleClients :=
  ok (if now.willIdle && idleClients ≥ mostIdle then { now with stays := false } else now)
/-- after an answer: it was told that it may stay, so it is counted even if there are too many now -/
tsu function staysNow (left : Rest) -> ok (left : Rest) writes idleClients :=
  if left.counted then ok left idleClients else ok { left with counted := true } (idleClients + 1)
/-- it asks again, or has gone -/
tsu function asksAgain (left : Rest) -> ok writes idleClients := ok (if left.counted then idleClients - 1 else idleClients)
/-- it did not get all of the answer, and its connection is closed -/
tsu function staysNot (now : Exchange) -> ok writes idleClients := ok (if now.counted then idleClients - 1 else idleClients)

/-! ## The end of a server -/

/-- a request that is there. `logged`: the access log wants to know. Both in one, as it is asked at each request -/
tsu function lastOne (now : Exchange) -> ok (now : Exchange) | logged (now : Exchange) reads httpEnd.ending, log.state :=
  let now := if ending then { now with stays := false } else now
  if httpLog.wantedIn state then logged now else ok now
tsu function anybody -> yes (tasks : nat) | no reads door.guests := if guests == 0 then no else yes guests

/-- ends well, for example after SIGTERM: from now on `httpEnd.ending` is true, for `https` too. Who has no request is let go, and all others get their answer and nothing more. Then it waits until all tasks that began with a connection are over, or for `seconds`. Nobody new comes in through `door.next` from then on. After it the program can `exit`. `late`: so many `tasks` are still there. Who waits in an answer without an end must hear of it: see `httpEnd.ending`. Do not call it from such a task, as that would wait for itself -/
tsu part drain (seconds : nat) -> done | late (tasks : nat)
  door.stop
  httpEnd.begin
  after
  repeat
    anybody
      | no => return done
    isOver
      | yes => return late
    afterMilliseconds milliseconds=20 deadline=soon
    sleepUntil deadline=soon

/-- waits until the program is asked to end, by Ctrl-C or SIGTERM. This is for a task of its own, at the beginning of the program -/
tsu part untilStopped -> stop | failed (why : reason)
  openSignals
    | err => return failed
  repeat
    after seconds=3600
    waitRead conn=signals
      | timeout => continue
      | err => close it=signals; return failed
    nextSignal
      | again | reload => continue
      | err => close it=signals; return failed
      | stop => close it=signals; return stop

/-! ## Requests -/

tsu function newClient (peer : log.Fields) -> ok (left : Rest) := ok { peer }
tsu function clientWith (peer : log.Fields, context : log.Fields) -> ok (left : Rest) := ok { context, peer := peer.also fun _ => context.all.get }
tsu function peerOf (left : Rest) -> ok (peer : log.Fields) := ok left.peer
/-- a client, who may now ask. From here on `nextRequest` goes on with it -/
tsu part welcome (conn : connection) -> ok (conn : client)
  httpDoor.atOnce
  httpDoor.who
  newClient
  client.make it=conn
  return ok
/-- the same, and each line of the log that takes a `request` of this client shows what is in `context`, such as its address -/
tsu part welcomeAs (conn : connection, context : log.Fields) -> ok (conn : client)
  httpDoor.atOnce
  httpDoor.who
  clientWith
  client.make it=conn
  return ok

/-- `first`: nothing has come yet, and `idle`: nor since the last answer -/
tsu function beginning (left : Rest) -> there (rest : bytes) | first | idle :=
  if !left.data.isEmpty then there left.data else if left.count == 0 then first else idle
/-- Whoever sends one request after the other without a pause would keep all other tasks waiting. So the others get their turn after every answer. With several answers in a row, a few more fit into a second, but with many clients each waits for all those rows. -/
tsu function turn (left : Rest) -> others | mine := if left.count > 0 then others else mine
tsu function wasThere -> ok (idle : Bool) := ok true
tsu function isNew -> ok (idle : Bool) := ok false
tsu function isIdle (idle : Bool) -> yes | no := if idle then yes else no
/-- lets the other tasks go on -/
tsu part pause -> done
  after seconds=0
  sleepUntil
  return done

/-- the request at the begin of `rest`. The first `seen` bytes of it were looked at already -/
tsu function requestIn (rest : bytes, seen : nat, left : Rest) -> ok (now : Exchange, request : Request) | more (rest : bytes, seen : nat) | bad (answer : Answer) :=
  let no (r : Refusal) := bad (.text r.says r.status)
  let start := withoutEmpty rest rest.size 0
  let rest := if start == 0 then rest else rest.extract start rest.size
  let seen := seen - start
  let tooLong : Refusal := ⟨431, "The head is too long.\n"⟩
  match scan rest (rest.size - seen) seen with
  | .bad => no ⟨400, "This is no request.\n"⟩
  | .none => if rest.size ≥ longestHead then no tooLong else more rest rest.size
  | .end i =>
    if i > longestHead then no tooLong else
    match requestOf (rest.extract 0 (i - 4)) (rest.extract i rest.size) with
    | .ok now => let request := { now.request with context := left.context }; ok { now with count := left.count, request, note := { peer := left.peer } } request
    | .error r => no r

tsu function tooLate -> ok (answer : Answer) := ok (.text "This took too long.\n" 408)
tsu function nothingSeen -> ok (seen : nat) := ok 0

/-- The status that a program may send. The others, such as 100, are no answers. -/
def sound (a : Answer) : Answer := if a.status < 200 || a.status > 599 then .text "error\n" 500 else a
/-- what a client has left that stays after an answer -/
def Exchange.left (now : Exchange) (rest : ByteArray) : Rest := { data := rest, count := now.count + 1, counted := now.counted, context := now.request.context, peer := now.note.peer }
tsu function afterwards (out : Out) -> stay (left : Rest, sent : Sent) | leave (now : Exchange, sent : Sent) :=
  match out.next with | some rest => stay (out.now.left rest) out.ended | none => leave out.now out.ended

tsu part sendHead (conn : connection, data : bytes, out : Out, seconds : nat) -> ok (conn : sending) | over (sent : Sent)
  net.sendAll
    | failed => without; close it=conn; httpLog.answeredOut; return over
  sending.make it=conn
  return ok

/-- ends an answer in pieces, and the client may ask again. `over`: the connection is closed, since the client did not want to stay, or something of the body is missing, and the client can see that. `sent` says which it was -/
tsu part last (conn : sending, seconds : nat) -> next (conn : client, sent : Sent) | over (sent : Sent)
  sending.open it=conn
  finishing
    | short => soFar; close it=conn; httpLog.answeredOut; return over
    | send => net.sendAll
        | failed => soFar; close it=conn; httpLog.answeredOut; return over
  afterwards
    | leave => httpLog.answered; leave; return over
  httpLog.answeredOut
  staysNow
  client.make it=conn
  return next

/-- the bytes of an answer, and whether the connection stays after it. `pack`: `data` has to be packed first, and `packedAnswer` puts it into the answer. `pieces`: it is packed and long, so it goes out piece by piece -/
tsu function answerIn (now : Exchange, answer : Answer, today : nat) -> stay (data : bytes, left : Rest, sent : Sent) | leave (data : bytes, sent : Sent) | pack (answer : Answer, data : bytes) | pieces (data : bytes, out : Out, body : bytes) :=
  let a := sound answer
  let can := a.canPack && a.body.size ≥ leastPacked
  let a := if can then a.varies else a
  let packs := can && now.request.unpacks
  let a := now.request.fresh (if packs then a.weak else a)
  let packs := packs && a.status != 304
  let long := packs && a.body.size > 65536
  let whole := a.body
  let a := if packs then { a.isPacked with body := .empty } else a
  if packs && !long then pack a whole else
  let next := if now.stays then now.nextOne else none
  let head := headBytes a (.size a.body.size) next.isSome now.request.old today
  let data := if now.head || bodiless a.status then head else head ++ a.body
  if long then
    let out : Out := { sent := { status := a.status }, left := some whole.size, chunked := true, bare := now.head, now, pack := some {}, next }
    let head := headBytes a .chunks next.isSome now.request.old today ++ out.start
    pieces head (out.adds head) (if now.head then .empty else whole)
  else
  let sent : Sent := { status := a.status, bytes := data.size, whole := true }
  match next with
  | some rest => stay data (now.left rest) sent
  | none => leave data sent
/-- the client has gone, and has nothing of the answer, or nobody knows how much -/
tsu function broken (sent : Sent) -> ok (sent : Sent) := ok { sent with bytes := 0, whole := false }

/-- It says already how it is packed, so `answerIn` does not do it once more. -/
tsu function packedAnswer (answer : Answer, data : bytes) -> ok (answer : Answer) := ok { answer with body := data }

/-- the next piece of what is there as a whole -/
tsu function pieceOf (body : bytes, place : nat) -> ok (data : bytes, place : nat) | done :=
  if place ≥ body.size then done else ok (body.extract place (place + 65536)) (place + 65536)
tsu part packPieces (conn : sending, body : bytes, seconds : nat) -> next (conn : client, sent : Sent) | over (sent : Sent)
  nothingSeen seen=place
  repeat
    pieceOf
      | done => break
    more
      | tooMuch => break
      | failed => return over
  last
    | over => return over
  return next

/-- a whole answer. `next`: the client may ask again. `over`: it has not all of the answer, or did not want to stay, and the connection is closed. `sent` has the status that the client really got, how many bytes, and whether that was all. The client has `seconds` for each piece that it takes -/
tsu part reply (conn : owing, answer : Answer, seconds : nat) -> next (conn : client, sent : Sent) | over (sent : Sent)
  owing.open it=conn
  clock seconds=today
  mayStay
  repeat
    answerIn
      | pack => gzip.pack; packedAnswer; continue
      | leave =>
        net.sendAll
          | failed => broken; close it=conn; httpLog.answered; return over
        httpLog.answered
        leave
        return over
      | pieces =>
        sendHead
          | over => staysNot; return over
        packPieces
          | over => staysNot; return over
        return next
    net.sendAll
      | failed => staysNot; broken; close it=conn; httpLog.answered; return over
    httpLog.answered
    client.make it=conn
    return next

/-- nobody knows where the next request would begin -/
tsu function lose (now : Exchange) -> ok (now : Exchange) := ok { now with body := .lost, stays := false }
tsu function nobody -> ok (now : Exchange) := ok { body := .lost }
/-- the status of such an answer, for whoever keeps a log -/
tsu function statusOf (answer : Answer) -> ok (status : nat) := ok answer.status
/-- nobody said no: the client has gone, or was silent for so long that it is no use to say anything -/
tsu function justGone -> ok (status : nat) := ok 0
/-- for the `status` of `nextRequest` and `takeBody`: whether something was wrong, and the client was told -/
tsu function wasRefused (status : nat) -> yes | no := if status == 0 then no else yes
/-- says no, and closes. What the client still sends is not read -/
tsu part sayNo (conn : connection, answer : Answer, now : Exchange) -> done
  lose
  owing.make it=conn
  reply seconds=2
    | next => client.open it=conn; net.close; return done
  return done

/-- the first piece of a request. A client that has just come may have sent it already, so at the end of the server it has one more second. `idle`: it has had an answer, and nothing of its own can get lost -/
tsu part firstPiece (conn : connection, deadline : time, idle : Bool) -> got (conn : connection, rest : bytes) | over
  repeat
    httpEnd.isNear
      | yes =>
        isIdle
          | yes => net.close; return over
        after seconds=1
        net.receiveBy most=16384 data=rest
          | eof | late => net.close; return over
          | failed => close it=conn; return over
        return got
    net.receiveNow most=16384 data=rest
      | got => return got
      | eof => net.close; return over
      | failed => close it=conn; return over
      | again =>
    httpEnd.comes.orRead
      | ok | ready => continue
      | late => net.close; return over
      | err => close it=conn; return over

/-- the next request. A client that has had an answer may be silent for `idle` seconds. Once it begins, `seconds` are for the whole head, as for its first request. The body is still to come: see `takeBody`. `over`: the client has gone or was silent, or its request made no sense, which it was told; and the connection is closed. `status` is what it was told, such as 400, 408 or 431, or 0 if it was told nothing. `wasRefused` asks for that -/
tsu part nextRequest (conn : client, idle : nat, seconds : nat) -> got (conn : owing, request : Request) | over (status : nat)
  client.open it=conn
  turn
    | others => pause
  beginning
    | idle =>
      after seconds=idle
      wasThere idle=silent
      firstPiece idle=silent
        | over => asksAgain; justGone; return over
      asksAgain
      after
    | first =>
      after
      isNew idle=silent
      firstPiece idle=silent
        | over => justGone; return over
    | there => asksAgain; after
  nothingSeen
  repeat
    requestIn
      | ok =>
        lastOne
          | logged => httpLog.begins
        owing.make it=conn
        return got
      | bad => statusOf; peerOf; httpLog.refused; nobody; sayNo; return over
    net.receiveBy most=16384
      | eof => justGone; net.close; return over
      | late => tooLate; statusOf; peerOf; httpLog.refused; nobody; sayNo; return over
      | failed => justGone; close it=conn; return over
    join first=rest second=data data=rest

/-! ## Bodies -/

/-- the next piece of the body that is there already -/
tsu function stepIn (now : Exchange) -> got (now : Exchange, data : bytes) | whole (now : Exchange) | more (now : Exchange) | bad (now : Exchange) :=
  let on (body : Body) (i : Nat) : Exchange := { now with body, rest := if i == 0 then now.rest else now.rest.extract i now.rest.size }
  match now.step with
  | .got data body i => got (on body i) data
  | .whole i => whole (on .whole i)
  | .more body i => more (on body i)
  | .bad => bad { now with body := .lost, stays := false }
/-- whether the client waits until it is told to go on, and that only once -/
tsu function invited (now : Exchange) -> no (now : Exchange) | yes (now : Exchange, data : bytes) :=
  if now.waits then yes { now with waits := false } "HTTP/1.1 100 Continue\r\n\r\n".toUTF8 else no now
tsu function received (now : Exchange, data : bytes) -> ok (now : Exchange) := ok { now with rest := now.rest ++ data }

/-- the next piece of the body, for one that should not be in memory as a whole. `whole`: that was all. After `bad` and `late` an answer can still be given, and closes the connection. For those from `readHead` it is always `bad` -/
tsu part takePiece (conn : owing, deadline : time) -> got (conn : owing, data : bytes) | whole (conn : owing) | bad (conn : owing) | late (conn : owing) | gone (conn : handle)
  owing.open it=conn
  stepIn
    | got => owing.make it=conn; return got
    | whole => owing.make it=conn; return whole
    | bad => owing.make it=conn; return bad
  invited
    | yes => net.sendAll seconds=5
        | failed => httpLog.left; return gone
  repeat
    net.receiveBy most=65536
      | eof | failed => httpLog.left; return gone
      | late => lose; owing.make it=conn; return late
    received
    stepIn
      | got => owing.make it=conn; return got
      | whole => owing.make it=conn; return whole
      | bad => owing.make it=conn; return bad
      | more => continue

tsu function lengthFits (now : Exchange, most : nat) -> yes | no := match now.body with | .size n => if n ≤ most then yes else no | _ => yes
tsu function noPieces -> ok (pieces : Pieces) := ok {}
tsu function addPiece (pieces : Pieces, data : bytes, most : nat) -> ok (pieces : Pieces) | tooMuch :=
  if pieces.size + data.size > most then tooMuch else ok (pieces.add data)
tsu function together (pieces : Pieces) -> ok (body : bytes) := ok pieces.together
tsu function tooLarge -> ok (answer : Answer) := ok (.text "The body is too long.\n" 413)
tsu function senseless -> ok (answer : Answer) := ok (.text "This body makes no sense.\n" 400)

/-- the whole body, at most `most` bytes, and empty if there is none. `seconds` is for all of it. `over`: it was too long, too late or made no sense, which the client was told, or the client has gone; and the connection is closed. `status` is what it was told, 413, 408 or 400, or 0 if it has gone -/
tsu part takeBody (conn : owing, most : nat, seconds : nat) -> got (conn : owing, body : bytes) | over (status : nat)
  owing.open it=conn
  lengthFits
    | no => tooLarge; statusOf; sayNo; return over
  owing.make it=conn
  after
  noPieces
  repeat
    takePiece
      | whole => together; return got
      | gone => justGone; close it=conn; return over
      | bad => owing.open it=conn; senseless; statusOf; sayNo; return over
      | late => owing.open it=conn; tooLate; statusOf; sayNo; return over
    addPiece
      | tooMuch => owing.open it=conn; tooLarge; statusOf; sayNo; return over

/-! ## Answers in pieces -/

/-- the head for a body of `size` bytes. If `answer` says `packs`, that is decided already -/
tsu function sizedHead (now : Exchange, answer : Answer, size : nat, today : nat) -> ok (data : bytes, out : Out) :=
  let next := if now.stays then now.nextOne else none
  let out : Out := { sent := { status := answer.status }, left := some size, chunked := answer.packs, bare := now.head || bodiless answer.status, now, next, pack := if answer.packs then some {} else none }
  let head := headBytes answer (if answer.packs then .chunks else .size size) next.isSome now.request.old today ++ out.start
  ok head (out.adds head)
/-- the head for a body whose length nobody knows yet, and its first piece. `long`: that has to be packed first, so it comes after the head. HTTP/1.0 has no chunks: there the body ends with the connection -/
tsu function streamHead (now : Exchange, answer : Answer, today : nat) -> ok (data : bytes, out : Out) | long (data : bytes, out : Out, first : bytes) :=
  let a := sound answer
  let old := now.request.old
  let next := if now.stays && !old then now.nextOne else none
  let bare := now.head || bodiless a.status
  let packs := a.canPack && now.request.unpacks
  let first := a.body
  let a := if a.canPack then a.varies else a
  let a := if packs then a.weak.isPacked else a
  let out : Out := { sent := { status := a.status }, chunked := !old, bare, now, next, pack := if packs then some {} else none }
  let head := headBytes a (if old then .close else .chunks) next.isSome old today ++ out.start
  if (out.toPack first).isSome then long head (out.adds head) first else
  let (after, data) := out.wrap first
  ok (head ++ data) (after.adds (head ++ data))
/-- begins an answer whose length is not known yet. What `answer` has as its body is the first piece, `more` sends the others, and `last` ends it. If it goes out packed, hand over pieces of some kilobytes, since each is packed for itself. Pieces shorter than 1000 bytes go as they are -/
tsu part replyStream (conn : owing, answer : Answer, seconds : nat) -> ok (conn : sending) | over (sent : Sent)
  owing.open it=conn
  clock seconds=today
  mayStayLater
  streamHead
    | long =>
      sendHead
        | over => return over
      more data=first
        | tooMuch => sending.open it=conn; soFar; close it=conn; httpLog.answeredOut; return over
        | failed => return over
      return ok
  sendHead
    | over => return over
  return ok

/-- One event for `EventSource` in a browser, for `more`. The answer has the type `text/event-stream`. `id`: what the browser says as `Last-Event-ID` when it comes again. A line that ends in `data` begins no field of its own. -/
def event (data : String) (name id : String := "") : ByteArray :=
  let field (n v : String) := if v.isEmpty then "" else s!"{n}: {plainHeader v}\n"
  let lines := ((data.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"
  (field "event" name ++ field "id" id ++ String.join (lines.map fun l => s!"data: {l}\n") ++ "\n").toUTF8
/-- Says nothing. Now and then something has to be sent, or nobody sees that a browser has gone. -/
def quietEvent : ByteArray := ":\n\n".toUTF8

/-- keeps what the client asks for already, before it has all of this answer. What is left of the body of its request is thrown away -/
tsu function early (out : Out, data : bytes) -> ok (out : Out) | tooMuch :=
  let now := { out.now with rest := out.now.rest ++ data }.pastBody
  if now.rest.size > longestHead then tooMuch else ok { out with now, next := if out.next.isSome then now.nextOne else none }
/-- closes in the middle of an answer that cannot be brought to its end. A client can see that something is missing, but not one with HTTP/1.0 -/
tsu part breakOff (conn : sending) -> done (sent : Sent)
  sending.open it=conn
  soFar
  close it=conn
  httpLog.answeredOut
  return done

/-- what to do in the middle of an answer when an `orRead` says `ready`. `ok`: the client has sent something, which is kept if it is its next request, and one can go on and wait again. `over`: it has gone, which is noticed at once, and the connection is closed. A client that only says that it will ask nothing more counts as gone too -/
tsu part heard (conn : sending) -> ok (conn : sending) | over (sent : Sent)
  sending.open it=conn
  net.receiveNow most=16384
    | again => sending.make it=conn; return ok
    | eof | failed => soFar; close it=conn; httpLog.answeredOut; return over
  early
    | tooMuch => soFar; close it=conn; httpLog.answeredOut; return over
  sending.make it=conn
  return ok

/-! ## Files -/

/-- the file that a request names after `start`, such as `/` or `/pictures/`. `%2F` and the like count for what they mean, and a `/` at the end stands for `index.html` there -/
tsu function fileOf (request : Request, start : text) -> ok (path : path) | no :=
  let path := request.path
  let path := if path.endsWith "/" then path ++ "index.html" else path
  match nameIn (path ++ " ").toUTF8 start decoded decoded_safe with | some p => ok p | none => no

/-- How a client can tell whether it has a file already. -/
structure Marks where
  tag : Option String := none
  changed : Option String := none
/-- What was changed just now could change once more in the same second, and nobody could see it. So it gets no marks yet. -/
def marksOf (size changed today : Nat) : Marks :=
  let hex (n : Nat) := String.ofList (Nat.toDigits 16 n)
  if changed + 2 > today then {} else { tag := some s!"\"{hex changed}-{hex size}\"", changed := some (dateText changed) }
tsu function marksOfFile (size : nat, changed : nat, today : nat) -> ok (marks : Marks, before : nat) := ok (marksOf size changed today) size
tsu function noMarks -> ok (marks : Marks, before : nat) := ok {} 0

tsu function readsOnly (now : Exchange) -> yes | no := if now.request.reads then yes else no
tsu function onlyReading -> ok (answer : Answer) := ok ((Answer.text "This can only be read.\n" 405).with "Allow" "GET, HEAD")
tsu function unreadable -> ok (answer : Answer) := ok (.text "This file cannot be read.\n" 500)

/-- `send`: `size` bytes from `first` on. `head`: the same, but nobody wants the bytes. `only`: an answer without the file -/
tsu function plan (now : Exchange, like : Answer, size : nat, marks : Marks, before : nat) -> send (answer : Answer, first : nat, size : nat) | head (answer : Answer, size : nat) | only (answer : Answer) :=
  -- The marks were looked at before the file was opened. If it was replaced between the two, they are older than the file, and the client only asks once more.
  let marks : Marks := if before == size then marks else {}
  let r := now.request
  let said (name : String) (v : Option String) := (v.map fun v => (name, v)).toList
  let can := like.packs && size ≥ leastPacked
  let range := rangeOf r size marks.tag marks.changed
  let packs := can && r.unpacks && range matches .all
  let a : Answer := { type := like.type, packs, headers := said "ETag" marks.tag ++ said "Last-Modified" marks.changed ++ like.headers }
  let a := if can then a.varies else a
  let a := if packs then a.weak else a
  let whole := if packs then a.isPacked else a.with "Accept-Ranges" "bytes"
  if r.differs marks.tag then only (.text "The file has changed.\n" 412)
  else if r.has marks.tag marks.changed then only { a with status := 304 }
  else if now.head then head whole size
  else match range with
    | .all => send whole 0 size
    | .part first last => send ({ a with status := 206 }.with "Content-Range" s!"bytes {first}-{last}/{size}") first (last + 1 - first)
    | .outside => only ((Answer.text "The file is not that long.\n" 416).with "Content-Range" s!"bytes */{size}")

/-- goes on to the byte `first`. Linux has no short way for this kind of file, so it reads all before it. The other tasks go on meanwhile -/
tsu part skip (file : file, first : nat) -> ok (file : file) | short (file : file)
  repeat
    readFile left=first
      | done => return ok
      | short | err => return short
    pause

/-- What `replyFile` says of a file besides: its type, by the end of its name, and `cache` if it is not empty. With `with` and `replyFileAs` it can say more. -/
def Answer.ofFile (path : { b : ByteArray // Tsunagi.Core.safe b.data.toList }) (cache : String := "") : Answer :=
  let type := contentType path.1.data.toList
  { type, packs := getsSmaller type, headers := if cache.isEmpty then [] else [("Cache-Control", cache)] }
tsu function likeFile (path : path, cache : text) -> ok (answer : Answer) := ok (.ofFile path cache)
tsu function sameAs (answer : Answer) -> ok (like : Answer) := ok answer

/-- `replyFile` with the file that is open. `like`: what the answer says besides -/
tsu part replyOpened (conn : connection, now : Exchange, file : file, like : Answer, marks : Marks, before : nat, seconds : nat) -> next (conn : client, sent : Sent) | over (sent : Sent) | missing (conn : owing)
  fileSize
    | other | err => close it=file; owing.make it=conn; return missing
  clock seconds=today
  plan
    | only =>
      close it=file
      owing.make it=conn
      reply
        | over => return over
      return next
    | head =>
      close it=file
      mayStay
      sizedHead
      sendHead
        | over => staysNot; return over
      last
        | over => staysNot; return over
      return next
  mayStay
  sizedHead
  skip
    | short => staysNot; without; close it=file; close it=conn; httpLog.answeredOut; return over
  sendHead
    | over => staysNot; close it=file; return over
  repeat
    readFile left=size
      | done | short | err => break
    more
      | tooMuch => break
      | failed => staysNot; close it=file; return over
  close it=file
  last
    | over => staysNot; return over
  return next

/-- `replyFile` with an `answer` that says what else stands in the head, for example a Content-Security-Policy. `http.Answer.ofFile path` is the one that `replyFile` takes, and `with` adds to it. Its type and headers count, and text is packed only if it says `packs`. Answers without the file, such as 405, 412, 416 and 500, do not have these headers -/
tsu part replyFileAs (conn : owing, path : path, answer : Answer, seconds : nat) -> next (conn : client, sent : Sent) | over (sent : Sent) | missing (conn : owing)
  sameAs
  owing.open it=conn
  readsOnly
    | no =>
      owing.make it=conn
      onlyReading
      reply
        | over => return over
      return next
  clock seconds=today
  fileInfo
    | file => marksOfFile
    | directory | missing => owing.make it=conn; return missing
    | other | err => noMarks
  openFile
    | missing => owing.make it=conn; return missing
    | err =>
      owing.make it=conn
      unreadable
      reply
        | over => return over
      return next
  replyOpened
    | over => return over
    | missing => return missing
  return next

/-- answers with a file, or with what the client has not of it: 304 if it has the same already, 206 for a range, and text goes out packed to those who can unpack it. `cache` says how long others may keep it, such as `max-age=3600` or `no-cache`, or is empty. `missing`: there is no such file that can be served, and an answer is still owed. Anything but GET and HEAD gets a 405. `sent` is as with `reply` -/
tsu part replyFile (conn : owing, path : path, cache : text, seconds : nat) -> next (conn : client, sent : Sent) | over (sent : Sent) | missing (conn : owing)
  likeFile
  replyFileAs
    | over => return over
    | missing => return missing
  return next

/-- the same with a file anywhere, such as one from `storeForm`. `answer` says what it is: take `http.Answer.download` or `http.Answer.shown`, or any other whose type and headers count. Text is packed only if it says `packs`. Whether this client may have the file is for the program to ask before -/
tsu part replyPlace (conn : owing, path : place, answer : Answer, seconds : nat) -> next (conn : client, sent : Sent) | over (sent : Sent) | missing (conn : owing)
  sameAs
  owing.open it=conn
  readsOnly
    | no =>
      owing.make it=conn
      onlyReading
      reply
        | over => return over
      return next
  clock seconds=today
  fileInfo
    | file => marksOfFile
    -- Whatever else lies there is not for clients, and to open it could have effects.
    | directory | missing | other | err => owing.make it=conn; return missing
  openFile
    | missing => owing.make it=conn; return missing
    | err =>
      owing.make it=conn
      unreadable
      reply
        | over => return over
      return next
  replyOpened
    | over => return over
    | missing => return missing
  return next

end Tsunagi.http
