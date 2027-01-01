module
public import TsunagiRabbitmqPostgres.Handle
/-! To send what waits in the database. A message is taken out only when RabbitMQ has said that it has it. If the program ends between the two, it is sent once more, with the same `id`. -/

@[expose] public section
namespace Tsunagi.rmqPostgres

abbrev Numbers := List Nat
tsu function dueNow -> ok (sql : postgres.Sql) := ok due
tsu function read (rows : postgres.Rows) -> none | some (messages : rmq.Messages, numbers : Numbers) | bad (why : text) := match rows.all waitingIn with
  | .none => bad "the table rabbitmq_out has a row that is not as expected"
  | .some [] => none
  | .some l => some (l.map (·.message)) (l.map (·.no))
tsu function allSent (numbers : Numbers) -> ok (sql : postgres.Sql) := ok (gone numbers)
/-- Which of them RabbitMQ has, and which not. -/
tsu function someSent (messages : rmq.Messages, numbers : Numbers, refused : rmq.Messages, unknown : rmq.Messages, why : text) -> ok (sql : postgres.Sql, rest : Numbers, count : nat, trouble : text) :=
  let left := refused ++ unknown
  let (rest, sent) := (messages.zip numbers).partition fun (m, _) => isIn left m
  ok (gone (sent.map (·.2))) (rest.map (·.2)) sent.length s!"{rest.length} of {messages.length} messages were not accepted: {why}"
tsu function putOff (rest : Numbers, trouble : text) -> ok (sql : postgres.Sql) := ok (later rest trouble)
tsu function asWhy (trouble : text) -> ok (why : text) := ok trouble
tsu function countOf (numbers : Numbers) -> ok (messages : nat) := ok numbers.length
tsu function whyOf (problem : postgres.Problem) -> ok (why : text) := ok problem.safeText

tsu function wakes -> ok (seen : nat) reads woken := ok woken
tsu updateWhenBy wokenAgain (seen : nat) -> ok reads woken := if woken > seen then ok else wait

/-- waits until there is something to be sent, sends it, up to 100 messages at once, and takes out what RabbitMQ has. So it needs a task of its own, which says it again and again. `sent`: so many are gone. `trouble`: something did not work, and `why` is for the log. Nothing is lost by that, and a second has passed already. `ended`: somebody has said `rmq.leave`. While there is no connection to RabbitMQ it just waits: `rmq.watch` tells of that. `seconds` is for each question to the database, and for the answer of RabbitMQ -/
tsu part sendNext (seconds : nat) -> sent (messages : nat) | trouble (why : text) | ended
  repeat
    rmq.isLeft
      | yes => return ended
      | no =>
        rmq.waitOpen seconds=1
          | late => continue
    -- Before we look, so that nothing is missed that comes meanwhile.
    wakes
    dueNow
    postgres.poolBeginWith
      | none | lost => aMoment; return trouble
      | refused => postgres.poolUndo; whyOf; aMoment; return trouble
    read
      | bad => postgres.poolRollback; aMoment; return trouble
      | none =>
        postgres.poolRollback
        afterMilliseconds milliseconds=500
        wokenAgain
          | ok | late => continue
      | some =>
        rmq.publishAll
          | accepted =>
            allSent
            postgres.poolQueryIn
              | lost => aMoment; return trouble
              | refused => postgres.poolUndo; whyOf; aMoment; return trouble
            postgres.poolCommit
              | unknown => aMoment; return trouble
              | refused => whyOf; aMoment; return trouble
            countOf
            return sent
          | left =>
            someSent
            postgres.poolQueryIn
              | lost => aMoment; return trouble
              | refused => postgres.poolUndo; whyOf; aMoment; return trouble
            putOff
            postgres.poolQueryIn
              | lost => aMoment; return trouble
              | refused => postgres.poolUndo; whyOf; aMoment; return trouble
            postgres.poolCommit
              | unknown => aMoment; return trouble
              | refused => whyOf; aMoment; return trouble
            asWhy
            aMoment
            return trouble

end Tsunagi.rmqPostgres
