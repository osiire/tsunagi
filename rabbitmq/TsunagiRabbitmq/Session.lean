module
public import TsunagiRabbitmq.Door
/-! The one connection to RabbitMQ. One task has it, and does all the sending and taking (`session`). All others see what is in the cell `all`. -/

@[expose] public section
namespace Tsunagi.rabbitmq

/-! Whoever does the sending and taking waits with the first one, and whoever waits for the connection to change with the second. A copy that `tsu use` has made has the same ones: then somebody is woken for nothing, looks, and waits again. -/
def linkBell : Nat := 2305843009213692951
def stateBell : Nat := 2305843009213692950
/-- Whoever wants a message with this. -/
def inboxBell : Nat := 2305843009213692949
/-- And whoever waits for the fates of messages with this. -/
def ticketBell (ticket : Nat) : Nat := 4611686018427387904 + ticket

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
  bells : List Nat := []
tsu cell all : All := {}

def All.isOpen (a : All) : Bool := a.link.any fun l => l.stage = .open && l.over.isNone
/-- Tells those whose messages they are. -/
def All.tell (a : All) (l : List (Nat × Nat × Fate)) : All :=
  let { groups, bells, .. } := a
  let a := { a with groups := ∅, bells := [] }
  let (groups, bells) := l.foldl (init := (groups, bells)) fun (groups, bells) (ticket, i, fate) =>
    let groups := groups.modify ticket (·.settle i fate)
    (groups, if groups[ticket]?.any (·.left == 0) then ticketBell ticket :: bells else bells)
  { a with groups, bells }
/-- Does something with the link. It is taken out meanwhile, so that nothing large is copied. -/
def All.on (a : All) (f : Link → Link) : All := match a.link with
  | some l =>
    let a := { a with link := none }
    let before := l.stage
    let l := f l
    let a := if l.stage = .open && before ≠ .open then { a with opened := true, turns := a.turns + 1, broken := none } else a
    let settled := l.settled
    let a := if l.news then { a with bells := inboxBell :: a.bells } else a
    { a with link := some { l with settled := [], news := false } }.tell settled
  | none => a

tsu function nextBell -> bell (key : nat) | quiet writes all :=
  match all.bells with
  | [] => quiet all
  | b :: bells => bell b { all with bells := bells.dropWhile (· == b) }
/-- wakes all who wait for what has changed -/
tsu part ring -> done
  repeat
    nextBell
      | quiet => tell key=2305843009213692950; return done
      | bell => tell; continue

tsu function check (server : Server) -> ok | no (why : text) := match server.wrong with | some why => no why | none => ok
tsu function enter (server : Server, now : time) -> ok | busy (why : text) | left writes all :=
  if all.left then left all else
  if all.link.isSome then busy "there is a connection already; tsu use makes a copy of rabbitmq, for one more" all else ok { all with next := all.next + 1, link := some { Link.start server all.next now.ms with stopped := all.stopped } }
tsu function took (data : bytes, now : time) -> ok writes all := ok (all.on (·.feed data now.ms))
tsu function toDo (now : time) -> some (data : bytes) | nothing (deadline : time) | over writes all :=
  match all.link with
  | .none => over all
  | .some l => match l.next now.ms with
    | (.send data, l) => some data { all with link := .some l }
    | (.wait t, l) => nothing ⟨t⟩ { all with link := .some l }
    | (.over, l) => over { all with link := .some l }
/-- until when something has to come while we send -/
tsu function patience -> ok (deadline : time) reads all := ok ⟨match all.link with | some l => l.last | none => 0⟩
tsu function lost (why : text) -> ok writes all := ok (all.on (·.fail why))
tsu function late -> ok writes all := ok (all.on (·.late))
tsu function wentAway -> ok (why : text) := ok "the server has ended the connection"
tsu function textOf (why : reason) -> ok (why : text) := ok why.text
tsu function bells -> ok (mine : nat, state : nat) := ok linkBell stateBell

/-- how long RabbitMQ gets to end its side. Whoever has fallen silent will not do it -/
tsu function grace -> ok (seconds : nat) reads all := ok (match all.link.bind (·.over) with | some (.failed _) => 0 | _ => 5)
/-- all the sending and taking of the connection, to its end -/
tsu part carry (conn : connection) -> over
  bells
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
                  ring
                  continue
            continue
      | nothing => ring
    net.receiveOrTold most=65536 key=mine
      | told | late => continue
      | eof => close it=conn; wentAway; lost; return over
      | failed => close it=conn; textOf; lost; return over
      | got =>
        after seconds=0 deadline=now
        took
        ring

tsu function outcome -> closed | refused (problem : Problem) | failed (why : text) writes all :=
  let harmless := match all.link.bind (·.over) with | .some (.failed _) => true | .some (.refused p) => p.code == 320 || p.code == 0 | _ => false
  let a := match all.link with
    | .some l => { all with link := .none, groups := if harmless then all.groups.map (fun _ (g : Group) => { g with broke := true }) else all.groups }.tell l.orphans
    | .none => all
  match all.link.bind (·.over) with
  | .some (.refused p) => refused p a
  | .some (.failed why) => failed why a
  | _ => closed a

/-- connects to RabbitMQ, says who we are, and keeps the connection until it ends. So it needs a task of its own. `closed`: somebody has said `leave`. `refused`: RabbitMQ has ended it, and says why. `failed`: it was not to be reached, or the connection broke. That is noticed also without a word from anybody, after twice the `heartbeat` -/
tsu part session (server : Server) -> closed | refused (problem : Problem) | failed (why : text)
  check
    | no => return failed
  rabbitmqDoor.reach
    | failed => return failed
  after seconds=0 deadline=now
  enter
    | busy => net.closeGently seconds=0; return failed
    | left => net.closeGently seconds=0; return closed
  carry
  outcome
    | closed => ring; return closed
    | refused => ring; return refused
    | failed => ring; return failed

tsu function isOpen -> yes | no reads all := if all.isOpen then yes else no
/-- waits until the connection is open. `late`: it is not after `seconds` -/
tsu part waitOpen (seconds : nat) -> ok | late
  bells
  after
  repeat
    isOpen
      | yes => return ok
      | no =>
        waitTold key=state
          | told => continue
          | timeout => return late

/-- whether RabbitMQ takes nothing to publish for now, and why, such as a full disk -/
tsu function isBlocked -> yes (why : text) | no reads all := match all.link.bind (·.blocked) with | some why => yes why | none => no
/-- what RabbitMQ says of itself, such as `4.4.2`. Empty if there is no connection -/
tsu function version -> ok (version : text) reads all := ok (match all.link with | some l => l.about.text "version" | none => "")

tsu function goodbye (now : time) -> ok writes all := ok { all.on (·.leave now.ms) with left := true }
/-- ends the connection for good. `session` and `stay` give `closed` as soon as RabbitMQ has heard it, or after five seconds. If they are just about to reach a server, they try that to its end first -/
tsu part leave -> ok
  after seconds=0 deadline=now
  goodbye
  bells
  tell key=mine
  ring
  return ok

end Tsunagi.rabbitmq
