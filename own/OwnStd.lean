module
public import Tsunagi
/-! Small things that the written steps need of Lean. -/
@[expose] public section
namespace Own
open Tsunagi Linux
def time (n : Nat) : Time := ⟨n⟩
def msOf (t : Time) : Nat := t.ms
def reason (e : UInt32) : Reason := .of e
def impossible (_ : Nat) : Reason := .impossible
def reasonText (why : Reason) : String := why.text
def acceptAgain (e : UInt32) : Bool := Linux.acceptAgain.contains e
def four (n : UInt32) (port : UInt16) : Address := ⟨.four n, port⟩
def six (high low : UInt64) (zone : UInt32) (port : UInt16) : Address := ⟨Ip.plain (.six high low zone), port⟩
def ipSix (a : Address) : Bool := a.ip.isSix
def ipHigh (a : Address) : UInt64 := match a.ip with | .four _ => 0 | .six h _ _ => h
def ipLow (a : Address) : UInt64 := match a.ip with | .four n => n.toUInt64 | .six _ l _ => l
def ipZone (a : Address) : UInt32 := match a.ip with | .four _ => 0 | .six _ _ z => z
def portOf (a : Address) : UInt16 := a.port
end Own
