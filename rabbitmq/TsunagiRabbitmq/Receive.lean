module
public import TsunagiRabbitmq.Session
/-! To receive messages. Whoever takes one has to say what became of it, just once, or the program does not build. Until then RabbitMQ keeps it, and if the program ends before that, somebody gets it again. -/

@[expose] public section
namespace Tsunagi.rabbitmq

/-- A message that we have taken. It ends with `ack`, `nack` or `reject`. -/
tsu state delivery of nothing with ref : Ref

tsu function takeOne (queue : text) -> got (ref : Ref, received : Received) | none | ended writes all :=
  if all.stopped then ended all else
  let { link, working, .. } := all
  match link with
  | .none => none { all with link := .none }
  | .some l =>
    let a := { all with link := .none }
    let key := l.key
    match l.take queue with
    | (.some m, l) => got ⟨key, m.tag⟩ m { a with link := .some l, working := working + 1 }
    | (.none, l) => none { a with link := .some l }
tsu function inbox -> ok (key : nat) := ok inboxBell

/-- the next message of a queue, which must be in `Server.queues`. It waits until there is one, also while there is no connection. So this belongs into a task that does nothing else, or into several, if several messages are to be worked on at once. `ended`: somebody has said `drain`, and no more will come -/
tsu part receive (queue : text) -> got (delivery : delivery, received : Received) | ended
  inbox
  repeat
    takeOne
      | got => delivery.make it=delivery; return got
      | ended => return ended
      | none =>
        after seconds=3600
        waitTold
          | told | timeout => continue

tsu function judge (ref : Ref, verdict : Verdict) -> ok | gone writes all :=
  let { link, working, .. } := all
  let a := { all with link := .none, working := working - 1 }
  match link with
  | .none => gone a
  | .some l => match l.judge ref verdict with
    | .some l => ok { a with link := .some l }
    | .none => gone { a with link := link }
tsu part settle (ref : Ref, verdict : Verdict) -> ok | gone
  bells
  judge
    | gone => ring; return gone
  tell key=mine
  ring
  return ok

tsu function done -> ok (verdict : Verdict) := ok .done
tsu function toOthers -> ok (verdict : Verdict) := ok .again
tsu function toDead -> ok (verdict : Verdict) := ok .dead
/-- the work is done, and RabbitMQ may forget the message. Say it only when all that came of it is kept, such as after the `commit` in the database. `gone`: the connection has broken since it came, so RabbitMQ gives it to somebody again. That can also happen after `ok`, if it breaks just now -/
tsu part ack (delivery : delivery) -> ok | gone
  delivery.open it=delivery
  done
  settle
    | gone => return gone
  return ok
/-- it did not work now, but may later: the message goes back into the queue, and somebody gets it again, at once or after `Queue.retryAfter`. After `Queue.failures` times it goes to the dead ones -/
tsu part nack (delivery : delivery) -> ok | gone
  delivery.open it=delivery
  toOthers
  settle
    | gone => return gone
  return ok
/-- nobody can ever use this message: it goes to the queue of the dead ones -/
tsu part reject (delivery : delivery) -> ok | gone
  delivery.open it=delivery
  toDead
  settle
    | gone => return gone
  return ok

tsu function stopAll -> ok writes all := ok { all.on (·.stopReceiving) with stopped := true, bells := [inboxBell] }
tsu function atWork -> none | some (messages : nat) reads all := if all.working == 0 then none else some all.working
/-- takes no more messages, gives back those that nobody has taken, and waits until all others have their `ack`, `nack` or `reject`. `late`: of so many `messages` nobody has said anything after `seconds`. RabbitMQ gives them to somebody again when the connection ends. Say `leave` after it -/
tsu part drain (seconds : nat) -> ok | late (messages : nat)
  after
  stopAll
  bells
  tell key=mine
  ring
  repeat
    atWork
      | none => return ok
      | some =>
        waitTold key=state
          | told => continue
          | timeout => return late

end Tsunagi.rabbitmq
