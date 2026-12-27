module
/-! Bytes as hexadecimal digits. -/

@[expose] public section
namespace Tsunagi.hex

/-- The digit for a number below 16, with small letters. -/
def small (n : UInt8) : UInt8 := if n < 10 then 0x30 + n else 0x57 + n
/-- The same with large letters, as addresses have it (`%2F`). -/
def large (n : UInt8) : UInt8 := if n < 10 then 0x30 + n else 0x37 + n
def smallValue (c : UInt8) : Option UInt8 :=
  if 0x30 ≤ c && c ≤ 0x39 then some (c - 0x30) else if 0x61 ≤ c && c ≤ 0x66 then some (c - 0x57) else none
/-- Of small and of large letters. -/
def value (c : UInt8) : Option UInt8 :=
  if 0x30 ≤ c && c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c && c ≤ 0x46 then some (c - 0x37)
  else if 0x61 ≤ c && c ≤ 0x66 then some (c - 0x57)
  else none

theorem value_large : ∀ n : Fin 256,
    value (large (UInt8.ofNat n / 16)) = some (UInt8.ofNat n / 16) ∧
    value (large (UInt8.ofNat n % 16)) = some (UInt8.ofNat n % 16) ∧
    16 * (UInt8.ofNat n / 16) + UInt8.ofNat n % 16 = UInt8.ofNat n := by decide +kernel

/-- Two digits for each byte, with small letters. -/
def encode (b : ByteArray) : ByteArray := b.foldl (fun out c => (out.push (small (c / 16))).push (small (c % 16))) (.emptyWithCapacity (2 * b.size))
/-- What stands from `start` on, only as `encode` writes it. -/
def decode (b : ByteArray) (start : Nat := 0) : Option ByteArray :=
  if b.size < start || (b.size - start) % 2 != 0 then none else
  let rec go : Nat → Nat → ByteArray → Option ByteArray
    | 0, _, out => some out
    | n + 1, i, out => match smallValue b[i]!, smallValue b[i + 1]! with
      | some x, some y => go n (i + 2) (out.push (16 * x + y))
      | _, _ => none
  go ((b.size - start) / 2) start (.emptyWithCapacity ((b.size - start) / 2))

/-! ## In texts -/

/-- The digit for a number below 16, with small letters. -/
def char (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
/-- Of small and of large letters. -/
def ofChar (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48) else if 97 ≤ n && n ≤ 102 then some (n - 87) else if 65 ≤ n && n ≤ 70 then some (n - 55) else none
/-- `encode`, as a text. -/
def text (b : ByteArray) : String := String.ofList (b.data.toList.flatMap fun c => [char (c.toNat / 16), char (c.toNat % 16)])

end Tsunagi.hex
