module
public import TsunagiRedis.Door
public import Std.Data.HashMap
/-! The one connection to Redis. One task has it, and does all the sending and taking (`session`). All others see what is in the cell `all`. -/

@[expose] public section
namespace Tsunagi.redis

structure All where
  link : Option Link := none
  /-- What has come for each channel or pattern. It stays when the connection breaks. -/
  boxes : Std.HashMap String Box := ∅
  /-- Of those who have published something and wait for the answer, by their tickets. `none`: there is none yet. -/
  fates : Std.HashMap Nat (Option Fate) := ∅
  next : Nat := 1
  /-- Somebody has said `leave`. From then on there is no connection any more. -/
  left : Bool := false
  /-- Somebody connects again if the connection breaks (`stay`). -/
  staying : Bool := false
  /-- There was a connection once. So the password and all else was right. -/
  opened : Bool := false
  /-- How often it became open or broke, and why, if it broke last. -/
  turns : Nat := 0
  broken : Option String := none
tsu cell all : All := {}

def All.isOpen (a : All) : Bool := a.link.any fun l => l.stage = .open && l.over.isNone
def All.settle (a : All) (ticket : Nat) (fate : Fate) : All :=
  let { fates, .. } := a
  let a := { a with fates := ∅ }
  -- Whoever has not waited so long is not there any more.
  if fates.contains ticket then { a with fates := fates.insert ticket (some fate) } else { a with fates }
def All.box (a : All) (name : String) (f : Box → Box) : All :=
  let { boxes, .. } := a
  let a := { a with boxes := ∅ }
  { a with boxes := boxes.alter name fun b => some (f (b.getD {})) }
def All.take (a : All) (most : Nat) : News → All
  | .begins name => a.box name (·.begin_)
  | .message name m => a.box name (·.add most m)
  | .fate ticket fate => a.settle ticket fate
/-- Does something with the link. It is taken out meanwhile, so that nothing large is copied. -/
def All.on (a : All) (f : Link → Link) : All := match a.link with
  | some l =>
    let a := { a with link := none }
    let before := l.stage
    let l := f l
    let a := if l.stage = .open && before ≠ .open then { a with opened := true, turns := a.turns + 1, broken := none } else a
    let a := l.news.reverse.foldl (·.take l.server.waitMost ·) a
    { a with link := some { l with news := [] } }
  | none => a

tsu function check (server : Server) -> ok | no (why : text) := match server.wrong with | some why => no why | none => ok
tsu function enter (server : Server, now : time) -> ok | left writes all :=
  if all.left then left all else ok { all with link := some (Link.start server now.ms) }
tsu function took (data : bytes, now : time) -> ok writes all := ok (all.on (·.feed data now.ms))
tsu function toDo (now : time) -> some (data : bytes) | nothing (deadline : time) | over writes all :=
  let { link, .. } := all
  let a := { all with link := .none }
  match link with
  | .none => over a
  | .some l => match l.next now.ms with
    | (.send data, l) => some data { a with link := .some l }
    | (.wait t, l) => nothing ⟨t⟩ { a with link := .some l }
    | (.over, l) => over { a with link := .some l }
/-- until when something has to come while we send -/
tsu function patience -> ok (deadline : time) reads all := ok ⟨match all.link with | some l => l.last | none => 0⟩
tsu function lost (why : text) -> ok writes all := ok (all.on (·.fail why))
tsu function late -> ok writes all := ok (all.on (·.late))
tsu function wentAway -> ok (why : text) := ok "the server has ended the connection"
tsu function textOf (why : reason) -> ok (why : text) := ok why.text
/-- waits until there is something to do for the connection, because another task has changed something. That time goes by is not seen here -/
tsu updateWhenBy wanted (now : time) -> ok reads all := if all.link.any (·.rests now.ms) then wait else ok

/-- all the sending and taking of the connection, to its end -/
tsu part carry (conn : connection) -> over
  repeat
    after seconds=0 deadline=now
    toDo
      | over => net.closeGently seconds=0; return over
      | some =>
        send
          | done => continue
          | err => close it=conn; textOf; lost; return over
          | part =>
            repeat
              patience
              net.receiveWhileSending most=65536
                | sent => break
                | eof => close it=conn; wentAway; lost; return over
                | late => close it=conn; late; return over
                | failed => close it=conn; textOf; lost; return over
                | got =>
                  after seconds=0 deadline=now
                  took
                  continue
            continue
      | nothing =>
    -- First what is there already: over TLS nobody else says so.
    net.receiveNow most=65536
      | got => took; continue
      | eof => close it=conn; wentAway; lost; return over
      | failed => close it=conn; textOf; lost; return over
      | again =>
    wanted.orRead
      | ok | ready | late => continue
      | err => close it=conn; textOf; lost; return over

tsu function outcome -> closed | refused (problem : Problem) | failed (why : text) writes all :=
  let l := all.link
  let a := { all with link := .none }
  let broken (why : String) := ((l.map (·.orphans)).getD []).foldl (·.settle · (.unknown why)) a
  match l.bind (·.over) with
  | .some (.refused p) => refused p (broken p.text)
  | .some (.failed why) => failed why (broken why)
  | _ => closed (broken "the connection was ended")

/-- one connection, from its beginning to its end. `closed`: somebody has said `leave`. `refused`: Redis does not want us. `failed`: it was not to be reached, it is not the primary, or the connection broke -/
tsu part session (server : Server) -> closed | refused (problem : Problem) | failed (why : text)
  redisDoor.reach
    | failed => return failed
  after seconds=0 deadline=now
  enter
    | left => net.closeGently seconds=0; return closed
  carry
  outcome
    | closed => return closed
    | refused => return refused
    | failed => return failed

tsu updateWhenBy opened -> ok reads all := if all.isOpen then ok else wait
/-- waits until the connection is open, and all channels are heard. `late`: it is not after `seconds` -/
tsu part waitOpen (seconds : nat) -> ok | late
  after
  opened
    | late => return late
  return ok

/-- what Redis says of itself, such as `8.12.2`. Empty if there is no connection -/
tsu function version -> ok (version : text) reads all := ok (match all.link with | some l => l.version | none => "")

tsu function goodbye -> ok writes all := ok { all.on (·.stop .closed) with left := true }
/-- ends the connection for good. What was published and has no answer yet is `unknown`. `stay` gives `closed`. If it is just about to reach a server, it tries that to its end first -/
tsu part leave -> ok
  goodbye
  return ok

end Tsunagi.redis
