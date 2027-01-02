module
public import TsunagiRabbitmq.Session
/-! To receive messages. Whoever takes one has to say what became of it, just once, or the program does not build. Until then RabbitMQ keeps it, and if the program ends before that, somebody gets it again. -/

@[expose] public section
namespace Tsunagi.rmq

/-- A message that we have taken. It ends with `ack`, `nack` or `reject`. -/
tsu state delivery of nothing with ref : Ref

tsu updateWhen takeOne (queue : text) -> got (ref : Ref, received : Received) | ended of all :=
  if all.stopped then ended all else
  match all.link.bind fun l => (l.first queue).map (l.key, ·) with
  | .none => wait
  | .some (key, m, rest) =>
    let { link, working, .. } := all
    let a := { all with link := .none }
    got ⟨key, m.tag⟩ m { a with link := link.map (·.keep queue rest), working := working + 1 }

/-- the next message of a queue, which must be in `Server.queues`. It waits until there is one, also while there is no connection. So this belongs into a task that does nothing else, or into several, if several messages are to be worked on at once. `ended`: somebody has said `drain`, and no more will come -/
tsu part receive (queue : text) -> got (delivery : delivery, received : Received) | ended
  takeOne
    | ended => return ended
  delivery.make it=delivery
  return got

tsu function judge (ref : Ref, verdict : Verdict) -> ok | gone writes all :=
  let { link, working, .. } := all
  let a := { all with link := .none, working := working - 1 }
  match link with
  | .none => gone a
  | .some l => match l.judge ref verdict with
    | (true, l) => ok { a with link := .some l }
    | (false, l) => gone { a with link := .some l }
tsu function done -> ok (verdict : Verdict) := ok .done
tsu function toOthers -> ok (verdict : Verdict) := ok .again
tsu function toDead -> ok (verdict : Verdict) := ok .dead
/-- the work is done, and RabbitMQ may forget the message. Say it only when all that came of it is kept, such as after the `commit` in the database. `gone`: the connection has broken since it came, so RabbitMQ gives it to somebody again. That can also happen after `ok`, if it breaks just now -/
tsu part ack (delivery : delivery) -> ok | gone
  delivery.open it=delivery
  done
  judge
    | gone => return gone
  return ok
/-- it did not work now, but may later: the message goes back into the queue, and somebody gets it again, at once or after `Queue.retryAfter`. After `Queue.failures` times it goes to the dead ones -/
tsu part nack (delivery : delivery) -> ok | gone
  delivery.open it=delivery
  toOthers
  judge
    | gone => return gone
  return ok
/-- nobody can ever use this message: it goes to the queue of the dead ones -/
tsu part reject (delivery : delivery) -> ok | gone
  delivery.open it=delivery
  toDead
  judge
    | gone => return gone
  return ok

tsu function stopAll -> ok writes all := ok { all.on (·.stopReceiving) with stopped := true }
tsu updateWhenBy atRest -> ok reads all := if all.working == 0 then ok else wait
tsu function atWork -> none | some (messages : nat) reads all := if all.working == 0 then none else some all.working
/-- takes no more messages, gives back those that nobody has taken, and waits until all others have their `ack`, `nack` or `reject`. `late`: of so many `messages` nobody has said anything after `seconds`. RabbitMQ gives them to somebody again when the connection ends. Say `leave` after it -/
tsu part drain (seconds : nat) -> ok | late (messages : nat)
  after
  stopAll
  atRest
    | ok => return ok
    | late =>
  atWork
    | none => return ok
  return late

end Tsunagi.rmq
