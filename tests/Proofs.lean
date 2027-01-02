import Tsunagi
import Tsunagi.Run.Safe
import TsunagiHttp
import TsunagiGrpc
import TsunagiOidc
import TsunagiPostgres
import TsunagiPostgres.TlsSettings
import TsunagiRabbitmq
import TsunagiRabbitmqPostgres
import TsunagiRedis
import Tsunagi.Boost.Straight
import Tsunagi.Data
import Tsunagi.Log
import Tsunagi.Schedule
import Tsunagi.Metrics
/-! What the main theorems rest on. `tests/all.sh` allows only the three axioms of Lean. -/
open Tsunagi Tsunagi.Core
#print axioms Machine.step_safe
#print axioms Prog.safe
#print axioms Prog.data
#print axioms Prog.threads_safe
#print axioms Prog.data_other
#print axioms Linux.Runs.apart
#print axioms Linux.replaceFile_safe
#print axioms Slots.open_close
#print axioms Sources.plan_run
#print axioms At.turn_fast
#print axioms At.turns_fast
#print axioms Did.go_fast
#print axioms http.fieldValue_fieldText
#print axioms http.plainHeader_fast
#print axioms json.quotedChars_safe
#print axioms oidc.backTo_ours
#print axioms json.read_line
#print axioms json.line_fast
#print axioms json.read_fast
#print axioms Decimal.add_rat
#print axioms Decimal.sub_rat
#print axioms Decimal.neg_rat
#print axioms Decimal.mul_rat
#print axioms Decimal.lt_rat
#print axioms Decimal.le_rat
#print axioms Decimal.beq_rat
#print axioms Decimal.divide_near
#print axioms Decimal.divide_half
#print axioms Decimal.divide_exact
#print axioms Decimal.round_longer
#print axioms Decimal.ofRat_near
#print axioms Decimal.ofRat_back
#print axioms Decimal.short_rat
#print axioms Decimal.read_text
#print axioms Decimal.readAny_text
#print axioms http.Html.esc_safe
#print axioms log.Event.line_one
#print axioms log.put_fast
#print axioms log.Event.lineWith_one
#print axioms log.State.add_fits
#print axioms log.State.add_counts
#print axioms log.take_alone
#print axioms schedule.Cron.next_fits
#print axioms schedule.Plan.next_later
#print axioms schedule.Plan.step_once
#print axioms schedule.Plan.step_waits
#print axioms postgres.take_message
#print axioms rmq.take_frame
#print axioms rmq.Link.next_waits
#print axioms rmq.Link.next_late
#print axioms rmq.Link.settle_others
#print axioms rmq.Link.settle_named
#print axioms rmq.Link.judge_old
#print axioms rmq.worthwhile_opened
#print axioms rmq.pauseFor_le
#print axioms rmqPostgres.once_twice
#print axioms redis.Row.push_toList
#print axioms redis.Row.take_toList
#print axioms redis.Box.add_keeps
#print axioms redis.Box.add_size
#print axioms redis.Box.begin_missed
#print axioms redis.Link.next_waits
#print axioms redis.Link.next_late
#print axioms redis.Link.value_first
#print axioms redis.worthwhile_opened
#print axioms redis.pauseFor_le
#print axioms http2.Link.pull_idle
#print axioms metrics.readLabel_labelChars
#print axioms metrics.Family.change_fits

-- A line of which a part was written before is the same as one that is written at once, also if the format has changed in between.
def someFields : List (String × Tsunagi.json.Value) := [("client", .text "a\"b\n"), ("n", .int (-3)), ("l", .list [.null, .bool true])]
def ownFields : List (String × Tsunagi.json.Value) := [("status", .int 200), ("whole", .bool true)]
#guard [Tsunagi.log.Format.text, .json].all fun was => [Tsunagi.log.Format.text, .json].all fun is => [[], someFields].all fun first => [[], ownFields].all fun own => [Tsunagi.log.Level.trace, .debug, .info, .warn, .error].all fun level =>
  let e : Tsunagi.log.Event := { name := "a.b", level, message := "c", fields := own }
  (e.lineWith (.of first was) is "now").data == (({ e with fields := first ++ own } : Tsunagi.log.Event).line is "now").data
#guard [0, 7, 42, 999, 1000, 61042].all fun ms => (({} : Tsunagi.log.State).stamp ms) == s!"1970-01-01T00:00:00.{Tsunagi.digits.padded 3 (ms % 1000)}Z"
-- Where a database is, for `postgresTlsSettings`: what is read, and written again.
#guard ["db.example.com:5432", "10.0.0.7:1", "[2001:db8::1]:5432"].all fun s => (postgresTlsSettings.Where.read s).toOption.map (·.text) == some s
#guard ["", "db", "db:", ":5432", "db:0", "db:65536", "db:1_0", "2001:db8::1:5432", "[]:5432", "/run/x:1", "a b:1", "[a:1", "postgresql://db:5432"].all fun s => (postgresTlsSettings.Where.read s).toOption.isNone

-- The operations as the runtime for releases does them, `Tsunagi/Boost`: each is the same as in `perform`.
open Lean Elab Command in
run_cmd do
  let mut n : Nat := 0
  for (_, k) in Tsunagi.Core.acts.zipIdx do
    let c := `Tsunagi.Boost.Acts ++ .mkSimple s!"a{k}_same"
    if (← getEnv).contains c then n := n + 1; elabCommand (← `(#print axioms $(mkIdent c)))
  unless n ≥ 140 do throwError "only {n} operations have a proof"
