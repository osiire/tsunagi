module
public import Tsunagi
/-! Small things that the written steps need of Lean. -/
@[expose] public section
namespace Tsunagi.Boost
open Tsunagi Linux
def msOf (t : Time) : Nat := t.ms
def reason (e : UInt32) : Reason := .of e
end Tsunagi.Boost
