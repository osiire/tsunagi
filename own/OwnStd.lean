module
public import Tsunagi
/-! Small things that the written steps need of Lean. -/
@[expose] public section
namespace Own
open Tsunagi Linux
def msOf (t : Time) : Nat := t.ms
def reason (e : UInt32) : Reason := .of e
end Own
