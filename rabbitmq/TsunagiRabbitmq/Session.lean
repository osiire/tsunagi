module
public import TsunagiRabbitmq.Door
/-! The one connection to RabbitMQ. One task has it, and does all the sending and taking (`session`). All others see what is in the cell `all`. -/

@[expose] public section
namespace Tsunagi.rmq

structure All where
  link : Option Link := none
  /-- Of those who have sent something and wait for the answer, by their tickets. -/
  groups : Std.HashMap Nat Group := ∅
  next : Nat := 1
  /-- How many messages have been taken, and nobody has said yet what became of them. -/
  working : Nat := 0
  /-- We want no more messages. -/
  stopped : Bool := false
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
/-- Tells those whose messages they are. -/
def All.settle (a : All) (l : List (Nat × Nat × Fate)) : All :=
  let { groups, .. } := a
  let a := { a with groups := ∅ }
  { a with groups := l.foldl (init := groups) fun groups (ticket, i, fate) => groups.modify ticket (·.settle i fate) }
/-- Does something with the link. It is taken out meanwhile, so that nothing large is copied. -/
def All.on (a : All) (f : Link → Link) : All := match a.link with
  | some l =>
    let a := { a with link := none }
    let before := l.stage
    let l := f l
    let a := if l.stage = .open && before ≠ .open then { a with opened := true, turns := a.turns + 1, broken := none } else a
    let settled := l.settled
    { a with link := some { l with settled := [] } }.settle settled
  | none => a

tsu function check (server : Server) -> ok | no (why : text) := match server.wrong with | some why => no why | none => ok
tsu function enter (server : Server, now : time) -> ok | busy (why : text) | left writes all :=
  if all.left then left all else
  if all.link.isSome then busy "there is a connection already; tsu use makes a copy of rmq, for one more" all else ok { all with next := all.next + 1, link := some { Link.start server all.next now.ms with stopped := all.stopped } }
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

/-- how long RabbitMQ gets to end its side. Whoever has fallen silent will not do it -/
tsu function grace -> ok (seconds : nat) reads all := ok (match all.link.bind (·.over) with | some (.failed _) => 0 | _ => 5)
/-- all the sending and taking of the connection, to its end -/
tsu part carry (conn : connection) -> over
  repeat
    after seconds=0 deadline=now
    toDo
      | over => grace; net.closeGently; return over
      | some =>
        send
          | done => continue
          | err => close it=conn; textOf; lost; return over
          | part =>
            -- RabbitMQ may take nothing for long while it has too much, but it goes on to say that it is there.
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
  let harmless := match all.link.bind (·.over) with | .some (.failed _) => true | .some (.refused p) => p.code == 320 || p.code == 0 | _ => false
  let a := match all.link with
    | .some l => { all with link := .none, groups := if harmless then all.groups.map (fun _ (g : Group) => { g with broke := true }) else all.groups }.settle l.orphans
    | .none => all
  match all.link.bind (·.over) with
  | .some (.refused p) => refused p a
  | .some (.failed why) => failed why a
  | _ => closed a

/-- connects to RabbitMQ, says who we are, and keeps the connection until it ends. So it needs a task of its own. `closed`: somebody has said `leave`. `refused`: RabbitMQ has ended it, and says why. `failed`: it was not to be reached, or the connection broke. That is noticed also without a word from anybody, after twice the `heartbeat` -/
tsu part session (server : Server) -> closed | refused (problem : Problem) | failed (why : text)
  check
    | no => return failed
  rmqDoor.reach
    | failed => return failed
  after seconds=0 deadline=now
  enter
    | busy => net.closeGently seconds=0; return failed
    | left => net.closeGently seconds=0; return closed
  carry
  outcome
    | closed => return closed
    | refused => return refused
    | failed => return failed

tsu updateWhenBy opened -> ok reads all := if all.isOpen then ok else wait
/-- waits until the connection is open. `late`: it is not after `seconds` -/
tsu part waitOpen (seconds : nat) -> ok | late
  after
  opened
    | late => return late
  return ok

/-- whether RabbitMQ takes nothing to publish for now, and why, such as a full disk -/
tsu function isBlocked -> yes (why : text) | no reads all := match all.link.bind (·.blocked) with | some why => yes why | none => no
/-- what RabbitMQ says of itself, such as `4.4.2`. Empty if there is no connection -/
tsu function version -> ok (version : text) reads all := ok (match all.link with | some l => l.about.text "version" | none => "")

tsu function goodbye (now : time) -> ok writes all := ok { all.on (·.leave now.ms) with left := true }
/-- ends the connection for good. `session` and `stay` give `closed` as soon as RabbitMQ has heard it, or after five seconds. If they are just about to reach a server, they try that to its end first -/
tsu part leave -> ok
  after seconds=0 deadline=now
  goodbye
  return ok

end Tsunagi.rmq
