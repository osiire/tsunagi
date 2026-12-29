import TsunagiRabbitmqPostgres
import TsunagiRabbitmqPostgres.Tls
/-! What `rmqPostgres` asks of the database, without one: this one here gives the answers that stand beside it. -/
open Tsunagi rmqPostgres
/-- What a plan has asked, and whether what it did is kept. -/
def ran {α : Type} : postgres.Db α → List postgres.Rows → List String × Option (α × Bool)
  | .done a, _ => ([], some (a, true))
  | .undone a, _ => ([], some (a, false))
  | .failed _, _ | .attempt .., _ => ([], none)
  | .ask sql _, [] => ([sql.text], none)
  | .ask sql next, r :: rest => let (l, x) := ran (next r) rest; (sql.text :: l, x)
def rows (n : Nat) : postgres.Rows := .of [] s!"INSERT 0 {n}"
def work (a : Work) : Work := do let _ ← postgres.Db.query sql!"work"; a
def known := "insert into rabbitmq_in (queue, id) values ($1, $2) on conflict do nothing"
def say (n : String) (ok : Bool) : IO Unit := do IO.println s!"{if ok then "ok  " else "FAIL"} {n}"; unless ok do throw (.userError n)
def message : rmq.Message := { exchange := "e", key := "k", id := "m", body := "x".toUTF8, contentType := "text/plain", kind := "a", correlation := "c", replyTo := "r", time := some 5, headers := [("n", .int 3)] }
#eval do
  say "the first time" (ran (once "q" "m" (work (return Answer.done))) [rows 1, rows 1] == ([known, "work"], some (Outcome.done, true)))
  say "the second time nothing is done" (ran (once "q" "m" (work (return Answer.done))) [rows 0, rows 1] == ([known], some (Outcome.twice, false)))
  say "never, and nothing is kept" (ran (once "q" "m" (work (never "no"))) [rows 1, rows 1] == ([known, "work"], some (Outcome.never "no", false)))
  say "nor if it is said in another way" (ran (once "q" "m" (work (return Answer.never "no"))) [rows 1, rows 1] == ([known, "work"], some (Outcome.never "no", false)))
  say "it fails" (ran (once "q" "m" (work (.failed "no"))) [rows 1, rows 1] == ([known, "work"], none))
  say "without an id the database is not asked" (ran (once "q" "" (work (return Answer.done))) [] matches ([], some (.never _, false)))
  say "a message that waits" ((ran (put message) [rows 1]).2 == some ((), true))
  say "one without an id" (ran (put { message with id := "" }) [rows 1] == ([], none))
  say "one that is too large" (ran (put { message with body := ⟨.replicate (bodyMost + 1) 0⟩ }) [rows 1] == ([], none) && (ran (put { message with body := ⟨.replicate bodyMost 0⟩ }) [rows 1]).2 == some ((), true))
  let some beside := message.properties | say "beside it" false
  let back : Option Waiting := ((postgres.Rows.of [[.nat 7, .text "m", .text "e", .text "k", .bytes beside, .bytes message.body]]).all waitingIn).bind (·.head?)
  say "and comes back as it was" (back.any fun (w : Waiting) => w.no == 7 && w.message.id == "m" && w.message.exchange == "e" && w.message.key == "k" && w.message.body == message.body && w.message.contentType == "text/plain" && w.message.kind == "a" && w.message.correlation == "c" && w.message.replyTo == "r" && w.message.time == some 5 && w.message.headers.length == 1)
  for (code, mine) in [("22P02", true), ("23505", true), ("23514", true), ("P0001", true), ("40001", false), ("40P01", false), ("42P01", false), ("42501", false), ("53300", false), ("57P01", false), ("25006", false), ("", false)] do
    say s!"{code} {if mine then "is" else "is not"} the fault of a message" (isOfMessage { (default : postgres.Problem) with code } == mine)
