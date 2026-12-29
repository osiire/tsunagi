module
public import TsunagiRabbitmq.Session
/-! To send messages. Any task can do it, many at once, over the one connection: `carry` in `Session.lean` does the sending, and RabbitMQ says of each message whether it has it. -/

@[expose] public section
namespace Tsunagi.rabbitmq

tsu function put (messages : Messages) -> ok (ticket : nat) | wait writes all :=
  if !all.link.any Link.ready then wait all else
  let ticket := all.next
  let a := { all with next := ticket + 1, groups := all.groups.insert ticket (.start messages.length) }
  ok ticket (a.on fun l => (messages.foldl (init := (l, 0)) fun (l, i) m => (l.publish ticket i m, i + 1)).1)
/-- none of them was sent -/
tsu function unsent_ (messages : Messages) -> ok (refused : Messages, unknown : Messages, why : text) reads all := ok messages [] (match all.link with
  | .none => "there is no connection to RabbitMQ"
  | .some l => match l.blocked with | .some why => s!"RabbitMQ takes nothing for now: {why}" | .none => if l.stage = .open then "RabbitMQ takes too little" else "there is no connection to RabbitMQ")
tsu function bellOf (ticket : nat) -> ok (key : nat) := ok (ticketBell ticket)
tsu function isSettled (ticket : nat) -> yes | no reads all := if all.groups[ticket]?.all (·.left == 0) then yes else no
/-- what has become of them. What has no answer yet gets none any more -/
tsu function fates (ticket : nat, messages : Messages) -> accepted | left (refused : Messages, unknown : Messages, why : text) writes all :=
  let a := { all with groups := all.groups.erase ticket }
  match all.groups[ticket]? with
  | .none => accepted a
  | .some g => match g.rest messages with | ([], [], _) => accepted a | (refused, unknown, why) => left refused unknown why a

/-- sends messages, and waits until RabbitMQ has said of each that it has it. If there is no connection, it waits for one. All that within `seconds`.
`left`: some were not accepted. `refused`: RabbitMQ does not have these, or does not answer for them. `unknown`: nobody knows, as when the connection has broken before the answer. To lose nothing, send both again with the same `id`: those of `unknown` may then be there twice. `why` is about the first of them -/
tsu part publishAll (messages : Messages, seconds : nat) -> accepted | left (refused : Messages, unknown : Messages, why : text)
  after
  bells
  repeat
    put
      | ok => break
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
    | left => return left
  return accepted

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
