import Tsunagi
import Tsunagi.Run.Safe
import TsunagiHttp
import TsunagiOidc
import TsunagiPostgres
import TsunagiRabbitmq
import TsunagiRabbitmqPostgres
import TsunagiRedis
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
#print axioms http.fieldValue_fieldText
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
#print axioms Decimal.short_rat
#print axioms Decimal.read_text
#print axioms http.Html.esc_safe
#print axioms log.Event.line_one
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
#print axioms metrics.readLabel_labelChars
#print axioms metrics.Family.change_fits
