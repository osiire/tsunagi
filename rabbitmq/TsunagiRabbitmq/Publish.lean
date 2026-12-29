module
public import TsunagiRabbitmq.Session
/-! To send messages. Any task can do it, many at once, over the one connection: `carry` in `Session.lean` does the sending, and RabbitMQ says of each message whether it has it. -/

@[expose] public section
namespace Tsunagi.rabbitmq

/-- What is known already, if some have been sent before and the connection broke. -/
structure Sofar where
  refused : Messages := []
  why : String := ""
  sent : Bool := false
tsu function fresh -> ok (sofar : Sofar) := ok {}
tsu function put (messages : Messages) -> ok (ticket : nat) | wait | never writes all :=
  if all.left then never all else
  if !all.link.any Link.ready then wait all else
  let ticket := all.next
  let a := { all with next := ticket + 1, groups := all.groups.insert ticket (.start messages.length) }
  ok ticket (a.on fun l => (messages.foldl (init := (l, 0)) fun (l, i) m => (l.publish ticket i m, i + 1)).1)
/-- these were not sent, or not again -/
tsu function unsent_ (messages : Messages, sofar : Sofar) -> ok (refused : Messages, unknown : Messages, why : text) reads all :=
  if sofar.sent then ok sofar.refused messages sofar.why else ok messages [] (match all.link with
  | .none => "there is no connection to RabbitMQ"
  | .some l => match l.blocked with | .some why => s!"RabbitMQ takes nothing for now: {why}" | .none => if l.stage = .open then "RabbitMQ takes too little" else "there is no connection to RabbitMQ")
tsu function bellOf (ticket : nat) -> ok (key : nat) := ok (ticketBell ticket)
tsu function isSettled (ticket : nat) -> yes | no reads all := if all.groups[ticket]?.all (·.left == 0) then yes else no
/-- what has become of them. What has no answer yet gets none any more. `again`: the connection has broken, but there will be another one -/
tsu function fates (ticket : nat, messages : Messages, sofar : Sofar) -> accepted | left (refused : Messages, unknown : Messages, why : text) | again (messages : Messages, sofar : Sofar) writes all :=
  let a := { all with groups := all.groups.erase ticket }
  match all.groups[ticket]? with
  | .none => accepted a
  | .some g =>
    let (refused, unknown, why) := g.rest messages
    let why := if sofar.refused.isEmpty then why else sofar.why
    let refused := sofar.refused ++ refused
    if refused.isEmpty && unknown.isEmpty then accepted a else
    -- If one of them has no answer at all, the time is over.
    if !unknown.isEmpty && g.broke && g.left == 0 && all.staying && !all.left then again unknown { refused, why, sent := true } a else
    left refused unknown why a

/-- sends messages, and waits until RabbitMQ has said of each that it has it. If there is no connection, it waits for one. If the connection breaks before the answer and `stay` makes a new one, it sends them again, with the same `id`, so they may be there twice. All that within `seconds`.
`left`: some were not accepted. `refused`: RabbitMQ does not have these, or does not answer for them. `unknown`: nobody knows, as when the time was over before the answer. To lose nothing, send both again with the same `id`. `why` is about the first of them -/
tsu part publishAll (messages : Messages, seconds : nat) -> accepted | left (refused : Messages, unknown : Messages, why : text)
  after
  bells
  fresh
  repeat
    repeat
      put
        | ok => break
        | never => unsent_; return left
        | wait =>
          waitTold key=state
            | told => continue
            | timeout => unsent_; return left
    tell key=mine
    bellOf
    repeat
      isSettled
        | yes => break
        | no =>
          waitTold
            | told => continue
            | timeout => break
    fates
      | accepted => return accepted
      | left => return left
      | again => continue

tsu function alone (message : Message) -> ok (messages : Messages) := ok [message]
tsu function which (refused : Messages) -> no | unsure := if refused.isEmpty then unsure else no
/-- sends one message, and waits until RabbitMQ has said that it has it: then it is written to the disk, in a cluster on most of the computers. `refused` and `unknown` are as with `publishAll` -/
tsu part publish (message : Message, seconds : nat) -> accepted | refused (why : text) | unknown (why : text)
  alone
  publishAll
    | left =>
      which
        | no => return refused
        | unsure => return unknown
  return accepted

end Tsunagi.rabbitmq
