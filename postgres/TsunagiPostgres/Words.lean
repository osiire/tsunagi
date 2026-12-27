module
public import Tsunagi.Log
/-! The messages of PostgreSQL (protocol 3.0): one byte says which kind, four say how long it is, then comes the rest. What is written so is
read as the same again, whatever stands before and behind it: that is proved here. -/

@[expose] public section
namespace Tsunagi.postgres

def number2 (n : Nat) : ByteArray := ⟨#[.ofNat (n / 256), .ofNat n]⟩
def number4 (n : Nat) : ByteArray := ⟨#[.ofNat (n / 16777216), .ofNat (n / 65536), .ofNat (n / 256), .ofNat n]⟩
def number2At (b : ByteArray) (i : Nat) : Nat := 256 * b[i]!.toNat + b[i + 1]!.toNat
def number4At (b : ByteArray) (i : Nat) : Nat := 16777216 * b[i]!.toNat + 65536 * b[i + 1]!.toNat + 256 * b[i + 2]!.toNat + b[i + 3]!.toNat

/-- The length counts itself, but not the kind. -/
def message (kind : UInt8) (body : ByteArray) : ByteArray := ⟨#[kind]⟩ ++ number4 (body.size + 4) ++ body

inductive Taken
  /-- `next`: where the one after it begins. -/
  | message (kind : UInt8) (body : ByteArray) (next : Nat)
  /-- Its end is not here yet. -/
  | part
  | tooLong
  | bad
/-- The message that begins at `i`. -/
def take (b : ByteArray) (i most : Nat) : Taken :=
  if b.size < i + 5 then .part else
  let size := number4At b (i + 1)
  if size < 4 then .bad else
  if size > most then .tooLong else
  if b.size < i + 1 + size then .part else .message b[i]! (b.extract (i + 5) (i + 1 + size)) (i + 1 + size)

theorem at_append (a b : ByteArray) (i : Nat) (h : i < b.size) : (a ++ b)[a.size + i]! = b[i]! := by
  rw [getElem!_pos (a ++ b) _ (by simp [ByteArray.size_append]; omega), getElem!_pos b i h, ByteArray.getElem_append_right (by omega)]
  simp
theorem at_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) _ (by simp [ByteArray.size_append]; omega), getElem!_pos a i h, ByteArray.getElem_append_left h]

theorem middle (a b c : ByteArray) (i j : Nat) (hi : i = a.size) (hj : j = a.size + b.size) : (a ++ (b ++ c)).extract i j = b := by
  have e : a.extract a.size (a.size + b.size) = .empty := ByteArray.extract_eq_empty_iff.mpr (by omega)
  rw [← ByteArray.append_assoc, ByteArray.extract_append]
  simp [hi, hj, ByteArray.size_append, ByteArray.extract_append, e]

theorem number4_read (n : Nat) (h : n < 4294967296) (a b : ByteArray) : number4At (a ++ (number4 n ++ b)) a.size = n := by
  have at_ (i : Nat) (hi : i < 4) : (a ++ (number4 n ++ b))[a.size + i]! = (number4 n)[i]! := by
    have : (number4 n).size = 4 := rfl
    rw [at_append _ _ _ (by simp [ByteArray.size_append]; omega), at_left _ _ _ (by omega)]
  have h0 := at_ 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [number4At, h0, at_ 1 (by omega), at_ 2 (by omega), at_ 3 (by omega)]
  show 16777216 * (UInt8.ofNat (n / 16777216)).toNat + 65536 * (UInt8.ofNat (n / 65536)).toNat + 256 * (UInt8.ofNat (n / 256)).toNat + (UInt8.ofNat n).toNat = n
  simp only [UInt8.toNat_ofNat']
  omega

/-- Whatever comes before and behind, a message is read as it was written. -/
theorem take_message (kind : UInt8) (body before after : ByteArray) (most : Nat) (h : body.size + 4 ≤ most) (small : most < 4294967296) :
    take (before ++ (message kind body ++ after)) before.size most = .message kind body (before.size + (message kind body).size) := by
  have one : (⟨#[kind]⟩ : ByteArray).size = 1 := rfl
  have four : (number4 (body.size + 4)).size = 4 := rfl
  have size : (message kind body).size = body.size + 5 := by simp [message, ByteArray.size_append, one, four]; omega
  have total : (before ++ (message kind body ++ after)).size = before.size + (body.size + 5) + after.size := by
    simp [ByteArray.size_append, size]; omega
  have length : number4At (before ++ (message kind body ++ after)) (before.size + 1) = body.size + 4 := by
    have e : before ++ (message kind body ++ after) = (before ++ ⟨#[kind]⟩) ++ (number4 (body.size + 4) ++ (body ++ after)) := by
      simp [message, ByteArray.append_assoc]
    have s : before.size + 1 = (before ++ (⟨#[kind]⟩ : ByteArray)).size := by simp [ByteArray.size_append, one]
    rw [e, s, number4_read _ (by omega)]
  have first : (before ++ (message kind body ++ after))[before.size]! = kind := by
    have := at_append before (message kind body ++ after) 0 (by simp [ByteArray.size_append]; omega)
    simp only [Nat.add_zero] at this
    rw [this, at_left _ _ _ (by omega), message, ByteArray.append_assoc, at_left _ _ _ (by omega)]
    rfl
  have rest : (before ++ (message kind body ++ after)).extract (before.size + 5) (before.size + 1 + (body.size + 4)) = body := by
    have e : before ++ (message kind body ++ after) = (before ++ ⟨#[kind]⟩ ++ number4 (body.size + 4)) ++ (body ++ after) := by
      simp [message, ByteArray.append_assoc]
    have s : (before ++ (⟨#[kind]⟩ : ByteArray) ++ number4 (body.size + 4)).size = before.size + 5 := by simp [ByteArray.size_append, one, four]
    rw [e, middle _ _ _ _ _ s.symm (by omega)]
  unfold take
  simp only [length, total, first, rest, size]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

/-! ## Texts in messages. They end with a zero. -/

def zero : ByteArray := ⟨#[0]⟩
/-- A text with a zero in it would end too early, so it does not become one. -/
def ended (s : String) : Option ByteArray := let b := s.toUTF8; if b.toList.contains 0 then none else some (b ++ zero)
/-- The bytes up to the next zero, and what comes after that. -/
def endedAt (b : ByteArray) (i : Nat) : Option (ByteArray × Nat) := (b.findIdx? (· == 0) i).map fun e => (b.extract i e, e + 1)

/-- Why the server has not done something. -/
structure Problem where
  /-- Five signs, such as `23505`: they are in the manual of PostgreSQL. Empty if the server was never asked. -/
  code : String := ""
  /-- For people, in the language of the server. -/
  message : String := ""
  detail : String := ""
  /-- The name of the rule that was broken, if it is one of a table. -/
  constraint : String := ""
  /-- What the server thinks might help. -/
  hint : String := ""
  /-- Where in the SQL text it is, counted in signs from 1. -/
  position : Option Nat := none
  /-- The table and the column, if the server names them. For a column that is not there it does not. -/
  table : String := ""
  column : String := ""
  /-- What the server was doing, such as the line of a function in the database. It can have many lines. -/
  context : String := ""
  deriving Repr, DecidableEq, Inhabited
def Problem.text (p : Problem) : String := (if p.code.isEmpty then "" else s!"{p.code}: ") ++ p.message 
  ++ (if p.detail.isEmpty then "" else s!" ({p.detail})") ++ (match p.position with | some n => s!" at sign {n}" | none => "") ++ if p.hint.isEmpty then "" else s!" hint: {p.hint}"

/-- Whether PostgreSQL's own messages with this code only name tables, columns, rules and people of the database, and have no value in them. `22P02` for example says `invalid input syntax for type integer: "..."`, and `42601` has a piece of the SQL text. -/
def saysNoValue (code : String) : Bool :=
  ["08", "23", "25", "26", "28", "3D", "3F", "40", "42", "53", "55", "57", "58"].contains (code.take 2).toString && !["42601", "42602", "42622"].contains code
/-- For a log, where nobody should find what is in the rows: the code, the message if PostgreSQL puts no value into those of this kind, and which table, column and rule it is about. `detail`, `hint` and `context` are left out always. A function in the database that raises an error with a code of PostgreSQL's own can still say what it likes. -/
def Problem.safeText (p : Problem) : String :=
  let names := [("table", p.table), ("column", p.column), ("constraint", p.constraint)].filterMap fun (what, name) => if name.isEmpty then none else some s!"{what} {name}"
  (if p.code.isEmpty then "a problem without a code" else p.code) ++ (if saysNoValue p.code then s!": {p.message}" else "") ++ (if names.isEmpty then "" else s!" ({", ".intercalate names})")
instance : log.Shown Problem := ⟨fun p => .text p.safeText⟩

/-- The body of an `ErrorResponse`: a letter and a text, many times, then a zero. Before we have said that we want UTF-8, it can be anything. -/
def problemIn (b : ByteArray) : Problem :=
  let rec go : Nat → Nat → Problem → Problem
    | 0, _, p => p
    | fuel + 1, i, p => match endedAt b (i + 1) with
      | none => p
      | some (text, next) =>
        let text := String.fromUTF8Lossy text
        go fuel next <| match b[i]! with
          | 0x43 => { p with code := text } | 0x4d => { p with message := text } | 0x44 => { p with detail := text } | 0x6e => { p with constraint := text }
          | 0x48 => { p with hint := text } | 0x50 => { p with position := text.toNat? } | 0x74 => { p with table := text } | 0x63 => { p with column := text } | 0x57 => { p with context := text } | _ => p
  go 100 0 {}

end Tsunagi.postgres
