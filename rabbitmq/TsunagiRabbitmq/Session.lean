module
public import TsunagiRabbitmq.Door
/-! The one connection to RabbitMQ. One task has it, and does all the sending and taking (`session`). All others see what is in the cell `all`. -/

@[expose] public section
namespace Tsunagi.rabbitmq

/-! Whoever does the sending and taking waits with the first one, and whoever waits for the connection to change with the second. A copy that `tsu use` has made has the same ones: then somebody is woken for nothing, looks, and waits again. -/
def linkBell : Nat := 2305843009213692951
def stateBell : Nat := 2305843009213692950

structure All where
  link : Option Link := none
tsu cell all : All := {}

def All.isOpen (a : All) : Bool := a.link.any fun l => l.stage = .open && l.over.isNone
/-- Does something with the link. It is taken out meanwhile, so that nothing large is copied. -/
def All.on (a : All) (f : Link → Link) : All := match a.link with
  | some l => let a := { a with link := none }; { a with link := some (f l) }
  | none => a

tsu function check (server : Server) -> ok | no (why : text) := match server.wrong with | some why => no why | none => ok
tsu function enter (server : Server, now : time) -> ok | busy (why : text) writes all :=
  if all.link.isSome then busy "there is a connection already; tsu use makes a copy of rabbitmq, for one more" all else ok { all with link := some (.start server now.ms) }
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
                  tell key=state
                  continue
            continue
      | nothing => tell key=state
    net.receiveOrTold most=65536 key=mine
      | told | late => continue
      | eof => close it=conn; wentAway; lost; return over
      | failed => close it=conn; textOf; lost; return over
      | got =>
        after seconds=0 deadline=now
        took
        tell key=state

tsu function outcome -> closed | refused (problem : Problem) | failed (why : text) writes all :=
  let a := { all with link := .none }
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
  carry
  outcome
    | closed => bells; tell key=state; return closed
    | refused => bells; tell key=state; return refused
    | failed => bells; tell key=state; return failed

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

tsu function goodbye (now : time) -> ok writes all := ok (all.on (·.leave now.ms))
/-- ends the connection. `session` gives `closed` as soon as RabbitMQ has heard it, or after five seconds -/
tsu part leave -> ok
  after seconds=0 deadline=now
  goodbye
  bells
  tell key=mine
  return ok

end Tsunagi.rabbitmq
