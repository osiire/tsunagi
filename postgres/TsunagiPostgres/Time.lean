module
public import TsunagiPostgres.Values
public import Std.Time.DateTime
/-! Dates and times, as the types of `Std.Time`, which comes with Lean. Only its values and its calculations are used here. What it has to ask the
computer for the time or for its time zone goes past Tsunagi.

A `timestamptz` is a moment and nothing else: PostgreSQL does not keep the offset that was written. So it is read as a `Timestamp`. -/

@[expose] public section
namespace Tsunagi.postgres
open Std.Time

/-- `n` with at least `width` digits. -/
def padded (width n : Nat) : String := let s := toString n; "".pushn '0' (width - s.length) ++ s

/-- What is less than a microsecond is cut off, as PostgreSQL has no place for it. -/
def timeText (t : PlainTime) : String :=
  s!"{padded 2 t.hour.val.toNat}:{padded 2 t.minute.val.toNat}:{padded 2 t.second.val.toNat}.{padded 6 (t.nanosecond.val.toNat / 1000)}"
/-- The year 0 of `Std.Time` is 1 BC, and that stands at the end of all. -/
def dateText (d : PlainDate) (rest : String := "") : String :=
  let (year, era) := if d.year > 0 then (d.year.toNat, "") else ((1 - d.year).toNat, " BC")
  s!"{padded 4 year}-{padded 2 d.month.val.toNat}-{padded 2 d.day.val.toNat}{rest}{era}"

/-- For a `date`. -/
def Value.date (d : PlainDate) : Value := .text (dateText d)
/-- For a `time`. -/
def Value.time (t : PlainTime) : Value := .text (timeText t)
/-- For a `timestamp`: what a calendar and a clock on the wall show, without saying where. -/
def Value.plain (t : PlainDateTime) : Value := .text (dateText t.date (" " ++ timeText t.time))
/-- For a `timestamptz`: a moment. -/
def Value.moment (t : Timestamp) : Value :=
  let t := (DateTime.ofTimestampWithZone t .UTC).toPlainDateTime
  .text (dateText t.date (" " ++ timeText t.time ++ "+00"))
/-- For a `timestamptz` too, from a time with its zone. The moment is kept, and the zone is not. -/
def Value.zoned (t : DateTime) : Value := .moment t.toTimestamp

/-- Just `width` digits. -/
def digitsIn (width : Nat) (s : String) : Option Nat := if s.length == width && s.all Char.isDigit then s.toNat? else none
/-- Only the years 1 to 9999. `infinity`, BC and later years are none. -/
def dateIn (s : String) : Option PlainDate := do
  let [y, m, d] := s.splitOn "-" | none
  let y ← digitsIn 4 y
  guard (y > 0)
  PlainDate.ofYearMonthDay? (.ofNat y) (← Internal.Bounded.LE.ofInt (← digitsIn 2 m)) (← Internal.Bounded.LE.ofInt (← digitsIn 2 d))
/-- PostgreSQL leaves out the zeros at the end of a fraction. Its `24:00:00` is none. -/
def timeIn (s : String) : Option PlainTime := do
  let (s, part) ← match s.splitOn "." with
    | [s] => some (s, 0)
    | [s, f] => if f.length > 6 then none else (digitsIn f.length f).bind fun n => if f.isEmpty then none else some (s, n * 10 ^ (9 - f.length))
    | _ => none
  let [h, m, s] := s.splitOn ":" | none
  let s ← digitsIn 2 s
  guard (s < 60)
  return ⟨← Internal.Bounded.LE.ofInt (← digitsIn 2 h), ← Internal.Bounded.LE.ofInt (← digitsIn 2 m), ← Internal.Bounded.LE.ofInt s, ← Internal.Bounded.LE.ofInt part⟩
def plainIn (s : String) : Option PlainDateTime := do
  let [d, t] := s.splitOn " " | none
  return ⟨← dateIn d, ← timeIn t⟩
/-- `09`, `05:30` or `05:30:20`, in seconds. -/
def offsetIn (s : String) : Option Nat := do
  let l ← (s.splitOn ":").mapM (digitsIn 2)
  guard (l.length ≤ 3 && l.all (· < 60))
  return l.getD 0 0 * 3600 + l.getD 1 0 * 60 + l.getD 2 0
/-- There must be an offset, so a `timestamp` is not taken for a moment. -/
def momentIn (s : String) : Option Timestamp := do
  let [d, t] := s.splitOn " " | none
  let (t, offset) ← match t.splitOn "+", t.splitOn "-" with
    | [t, o], [_] => (offsetIn o).map fun n => (t, (n : Int))
    | [_], [t, o] => (offsetIn o).map fun n => (t, -(n : Int))
    | _, _ => none
  return (DateTime.ofPlainDateTimeWithZone ⟨← dateIn d, ← timeIn t⟩ .UTC).toTimestamp.subSeconds (.ofInt offset)

instance : Column PlainDate := ⟨fun b => (textIn b).bind dateIn⟩
instance : Column PlainTime := ⟨fun b => (textIn b).bind timeIn⟩
instance : Column PlainDateTime := ⟨fun b => (textIn b).bind plainIn⟩
instance : Column Timestamp := ⟨fun b => (textIn b).bind momentIn⟩

end Tsunagi.postgres
