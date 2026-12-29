module
public import TsunagiRabbitmqPostgres.Plans
/-! To do what a message says, and to say so to RabbitMQ only when it is kept. -/

@[expose] public section
namespace Tsunagi
/-- who carries out the work for `rmqPostgres.handle` -/
tsu plans rmqPostgresWork of rmqPostgres.Outcome
end Tsunagi
namespace Tsunagi.rmqPostgres

/-- Whoever sends what waits is woken with this. -/
def outBell : Nat := 2305843009213692948
tsu function outBell_ -> ok (key : nat) := ok outBell
/-- wakes `sendNext`, so that it looks at once. `handle` does it itself. Say it after another plan with `put` was kept: without it, the message goes half a second later -/
tsu part wake -> ok
  outBell_
  tell
  return ok

/-- Whether a problem comes from what was in the message, so that it stays the same each time: values that make no sense (22), a rule of a table that is broken (23), and what a function of the database refuses (P0, 44, 21). All else, such as a table that is not there, a server that is stopping, or two that were in each other's way, has nothing to do with this message, and is the same for all of them. -/
def isOfMessage (p : postgres.Problem) : Bool := ["22", "23", "P0", "44", "21"].contains (p.code.take 2).toString
tsu function planOf (received : rmq.Received, work : Work) -> ok (plan : rmqPostgresWork.Plan) := ok (once received.queue received.message.id work)
tsu function sortOf (problem : postgres.Problem) -> message (why : text) | database (why : text) := if isOfMessage problem then message problem.safeText else database problem.safeText
tsu function outcomeOf (result : Outcome) -> done | twice | never (why : text) := match result with | .done => done | .twice => twice | .never why => never why
tsu part aMoment -> ok
  after seconds=1
  sleepUntil
  return ok

/-- does what a message brings about, in one transaction, and says `ack` only when it is kept. If the message was here before, by its `id` and its queue, it does nothing and says `ack`.
`done`, `twice`: all is well. `later`: the work has `failed`, or the database did not take what was in the message. It comes again, and goes to the dead ones after `Queue.failures` times. `never`: it went to the dead ones.
`stuck`: the database is not to be had, or something is wrong that has nothing to do with this message. **You still have the message**, so say the same again. It was not given back, since then it would soon be with the dead ones, with all others. One second has passed already. This is right also if nobody knows whether the work was kept: the next time shows it. `seconds` is for each question -/
tsu part handle (delivery : rmq.delivery, received : rmq.Received, work : Work, seconds : nat) -> done | twice | later (why : text) | never (why : text) | stuck (delivery : rmq.delivery, why : text)
  planOf
  rmqPostgresWork.poolRun
    | none | lost | unknown => aMoment; return stuck
    | failed =>
      rmq.nack
        | ok | gone => return later
    | refused =>
      sortOf
        | database => aMoment; return stuck
        | message =>
          rmq.nack
            | ok | gone => return later
  outcomeOf
    | done =>
      wake
      -- If the connection is gone, the message comes again, and is known then.
      rmq.ack
        | ok | gone => return done
    | twice =>
      rmq.ack
        | ok | gone => return twice
    | never =>
      rmq.reject
        | ok | gone => return never

end Tsunagi.rmqPostgres
