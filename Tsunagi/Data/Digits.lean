module
/-! Numbers with a fixed number of digits, as dates and times have them. -/

@[expose] public section
namespace Tsunagi.digits

/-- `n` with at least `width` digits. -/
def padded (width n : Nat) : String := let s := toString n; "".pushn '0' (width - s.length) ++ s
/-- Just `width` digits from 0 to 9, and nothing else: no sign, no space, no `_`. -/
def read (width : Nat) (s : String) : Option Nat := if s.length == width && s.all Char.isDigit then s.toNat? else none

end Tsunagi.digits
