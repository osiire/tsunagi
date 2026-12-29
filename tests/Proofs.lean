import Tsunagi
import Tsunagi.Run.Safe
import TsunagiHttp
import TsunagiOidc
import TsunagiPostgres
import TsunagiRabbitmq
import Tsunagi.Data
import Tsunagi.Log
import Tsunagi.Schedule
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
#print axioms rabbitmq.take_frame
#print axioms rabbitmq.Link.next_waits
#print axioms rabbitmq.Link.next_late
#print axioms rabbitmq.Link.settle_others
#print axioms rabbitmq.Link.settle_named
#print axioms rabbitmq.Link.judge_old
#print axioms rabbitmq.worthwhile_opened
#print axioms rabbitmq.pauseFor_le
