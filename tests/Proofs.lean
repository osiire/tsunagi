import Tsunagi
import Tsunagi.Run.Safe
/-! What the main theorems rest on. `tests/all.sh` allows only the three axioms of Lean. -/
open Tsunagi Tsunagi.Core
#print axioms Machine.step_safe
#print axioms Prog.safe
#print axioms Prog.data
#print axioms Linux.replaceFile_safe
#print axioms Slots.open_close
