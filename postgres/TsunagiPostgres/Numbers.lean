module
public import TsunagiPostgres.Sql
public import Tsunagi.Data.Decimal
/-! Numbers with a point. `numeric` is exact, so it is read as the `Decimal` of `Tsunagi.Data`, which is exact too. `double precision` and `real` are a `Float`. -/

@[expose] public section
namespace Tsunagi.postgres

/-- Digits, and nothing else. -/
def digitsIn (s : String) : Option Nat := if !s.isEmpty && s.all Char.isDigit then s.toNat? else none
/-- Without the sign, and whether there was a `-`. -/
def signIn (s : String) : Bool × String := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
/-- `12.50` or `12`, without a sign, as its digits and how many of them stand behind the point. -/
def pointIn (s : String) : Option (Nat × Nat) := match s.splitOn "." with
  | [a] => (digitsIn a).map (·, 0)
  | [a, b] => do let _ ← digitsIn a; let _ ← digitsIn b; return (← digitsIn (a ++ b), b.length)
  | _ => none
/-- For a `numeric`. -/
def Value.decimal (d : Decimal) : Value := .text d.text
instance : Param Decimal := ⟨.decimal⟩
/-- `NaN` and `Infinity` are none. -/
instance : Column Decimal where read b := (textIn b).bind Decimal.read

/-! ## `Float`

What Lean has for this drops digits when it writes. So here it is calculated with whole numbers, up to the last bit. -/

/-- The nearest one to `n / d`, and of two that are as near the one that is even. `none`: it is too large. -/
def nearest (n d : Nat) : Option Float :=
  if n == 0 then some 0 else
  -- With this, `n / d` has 53 bits or one more; and there is nothing below `2 ^ -1074`.
  let e : Int := (n.log2 : Int) - d.log2 - 53
  let at_ (e : Int) : Nat × Nat := if e ≥ 0 then (n, d <<< e.toNat) else (n <<< (-e).toNat, d)
  let e := let (n, d) := at_ e; if n / d ≥ 2 ^ 53 then e + 1 else e
  let e := max e (-1074)
  let (n, d) := at_ e
  let q := n / d; let r := 2 * (n % d)
  let q := if r > d || (r == d && q % 2 == 1) then q + 1 else q
  let (q, e) := if q == 2 ^ 53 then (2 ^ 52, e + 1) else (q, e)
  if e > 971 then none else
  some (.ofBits (.ofNat (if q < 2 ^ 52 then q else (e + 1075).toNat * 2 ^ 52 + (q - 2 ^ 52))))

/-- As PostgreSQL writes a `double precision` or a `real`: `0.1`, `1e+20`, `-Infinity`, `NaN`. -/
def floatIn (s : String) : Option Float := do
  if s == "NaN" then return .ofBits 0x7ff8000000000000
  let (minus, s) := signIn s
  let f ← if s == "Infinity" then some (.ofBits 0x7ff0000000000000) else do
    let (s, e) ← match s.splitOn "e" with
      | [s] => some (s, (0 : Int))
      | [s, e] =>
        let (below, e) := signIn e
        (digitsIn (if e.startsWith "+" && !below then (e.drop 1).toString else e)).map fun e => (s, if below then -(e : Int) else e)
      | _ => none
    let (n, scale) ← pointIn s
    let e := e - scale
    -- Somebody could write an exponent that would fill the memory.
    if e.natAbs > 20000 then none else if e ≥ 0 then nearest (n * 10 ^ e.toNat) 1 else nearest n (10 ^ (-e).toNat)
  return if minus then .ofBits (f.toBits ||| 0x8000000000000000) else f

/-- `n / d` with `width` digits: `(q, k)` is `q * 10 ^ k`. -/
def rounded (n d width : Nat) : Nat × Int :=
  let rec go : Nat → Int → Nat × Int
    | 0, k => (0, k)
    | fuel + 1, k =>
      let (n, d) := if k ≥ 0 then (n, d * 10 ^ k.toNat) else (n * 10 ^ (-k).toNat, d)
      let q := (2 * n + d) / (2 * d)
      -- From just the middle to the one that is even.
      let q := if (2 * n + d) % (2 * d) == 0 && q % 2 == 1 then q - 1 else q
      if q ≥ 10 ^ width then go fuel (k + 1) else (q, k)
  -- 30103 / 100000 is the logarithm of 2. This is too small by three at most.
  go 6 (((n.log2 : Int) - d.log2 - 1) * 30103 / 100000 - width)
/-- Without zeros at its end. -/
def shortened : Nat → Nat → Int → Nat × Int
  | 0, q, k => (q, k)
  | fuel + 1, q, k => if q != 0 && q % 10 == 0 then shortened fuel (q / 10) (k + 1) else (q, k)

/-- With as few digits as are needed to read the same again, as PostgreSQL does it: `0.1`, and not `0.1000000000000000055`. -/
def floatText (f : Float) : String :=
  let bits := f.toBits.toNat
  let exponent := bits / 2 ^ 52 % 2048; let rest := bits % 2 ^ 52
  if exponent == 2047 then (if rest != 0 then "NaN" else if bits < 2 ^ 63 then "Infinity" else "-Infinity") else
  let sign := if bits < 2 ^ 63 then "" else "-"
  if exponent == 0 && rest == 0 then sign ++ "0" else
  let m := if exponent == 0 then rest else rest + 2 ^ 52
  let e : Int := (max exponent 1 : Nat) - 1075
  let (n, d) := if e ≥ 0 then (m <<< e.toNat, 1) else (m, 1 <<< (-e).toNat)
  let bare := f.toBits &&& 0x7fffffffffffffff
  let same : Nat × Int → Bool := fun (q, k) => ((if k ≥ 0 then nearest (q * 10 ^ k.toNat) 1 else nearest q (10 ^ (-k).toNat)).map Float.toBits) == some bare
  let (q, k) := (([15, 16].map (rounded n d)).find? same).getD (rounded n d 17)
  let (q, k) := shortened 20 q k
  sign ++ if 0 ≤ k && k ≤ 15 then toString (q * 10 ^ k.toNat) else if -20 ≤ k && k < 0 then (Decimal.mk q (-k).toNat).text else s!"{q}e{k}"

/-- For a `double precision` or a `real`. For a `numeric` there is `.decimal`. -/
def Value.float (f : Float) : Value := .text (floatText f)
instance : Param Float := ⟨.float⟩
instance : Column Float where read b := (textIn b).bind floatIn

end Tsunagi.postgres
