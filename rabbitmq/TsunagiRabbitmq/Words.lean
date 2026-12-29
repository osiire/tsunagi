module
public import Tsunagi.Data.Bytes
/-! The words of AMQP 0-9-1: frames, texts and tables. What is written as a frame is read as the same again, whatever stands before and behind it: that is proved here. -/

@[expose] public section
namespace Tsunagi.rabbitmq
open big

/-! ## Frames: which kind, which channel, how long, the body, and a sign for the end -/

def frameEnd : UInt8 := 0xce
def frame (kind : UInt8) (channel : Nat) (body : ByteArray) : ByteArray := ⟨#[kind]⟩ ++ (number2 channel ++ (number4 body.size ++ (body ++ ⟨#[frameEnd]⟩)))

inductive Taken
  /-- `next`: where the one after it begins. -/
  | frame (kind : UInt8) (channel : Nat) (body : ByteArray) (next : Nat)
  /-- Its end is not here yet. -/
  | part
  | tooLong
  | bad
/-- The frame that begins at `i`. `most` is for all of it. -/
def take (b : ByteArray) (i most : Nat) : Taken :=
  if b.size < i + 7 then .part else
  let size := number4At b (i + 3)
  if size + 8 > most then .tooLong else
  if b.size < i + size + 8 then .part else
  if b[i + 7 + size]! != frameEnd then .bad else .frame b[i]! (number2At b (i + 1)) (b.extract (i + 7) (i + 7 + size)) (i + size + 8)

theorem number2_read (n : Nat) (h : n < 65536) (a b : ByteArray) : number2At (a ++ (number2 n ++ b)) a.size = n := by
  have at_ (i : Nat) (hi : i < 2) : (a ++ (number2 n ++ b))[a.size + i]! = (number2 n)[i]! := by
    have : (number2 n).size = 2 := rfl
    rw [at_append _ _ _ (by simp [ByteArray.size_append]; omega), at_left _ _ _ (by omega)]
  have h0 := at_ 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [number2At, h0, at_ 1 (by omega)]
  show 256 * (UInt8.ofNat (n / 256)).toNat + (UInt8.ofNat n).toNat = n
  simp only [UInt8.toNat_ofNat']
  omega

/-- **Whatever comes before and behind, a frame is read as it was written.** -/
theorem take_frame (kind : UInt8) (channel : Nat) (body before after : ByteArray) (most : Nat) (h : body.size + 8 ≤ most) (small : most < 4294967296) (c : channel < 65536) :
    take (before ++ (frame kind channel body ++ after)) before.size most = .frame kind channel body (before.size + (frame kind channel body).size) := by
  have one (x : UInt8) : (⟨#[x]⟩ : ByteArray).size = 1 := rfl
  have two : (number2 channel).size = 2 := rfl
  have four : (number4 body.size).size = 4 := rfl
  have size : (frame kind channel body).size = body.size + 8 := by simp [frame, ByteArray.size_append, one, two, four]; omega
  have total : (before ++ (frame kind channel body ++ after)).size = before.size + (body.size + 8) + after.size := by
    simp [ByteArray.size_append, size]; omega
  have first : (before ++ (frame kind channel body ++ after))[before.size]! = kind := by
    have := at_append before (frame kind channel body ++ after) 0 (by simp [ByteArray.size_append]; omega)
    simp only [Nat.add_zero] at this
    rw [this, at_left _ _ _ (by omega), frame, at_left _ _ _ (by simp [one])]
    rfl
  have where_ : number2At (before ++ (frame kind channel body ++ after)) (before.size + 1) = channel := by
    have e : before ++ (frame kind channel body ++ after) = (before ++ ⟨#[kind]⟩) ++ (number2 channel ++ (number4 body.size ++ (body ++ ⟨#[frameEnd]⟩) ++ after)) := by
      simp [frame, ByteArray.append_assoc]
    have s : before.size + 1 = (before ++ (⟨#[kind]⟩ : ByteArray)).size := by simp [ByteArray.size_append, one]
    rw [e, s, number2_read _ c]
  have length : number4At (before ++ (frame kind channel body ++ after)) (before.size + 3) = body.size := by
    have e : before ++ (frame kind channel body ++ after) = (before ++ ⟨#[kind]⟩ ++ number2 channel) ++ (number4 body.size ++ ((body ++ ⟨#[frameEnd]⟩) ++ after)) := by
      simp [frame, ByteArray.append_assoc]
    have s : before.size + 3 = (before ++ (⟨#[kind]⟩ : ByteArray) ++ number2 channel).size := by simp [ByteArray.size_append, one, two]
    rw [e, s, number4_read _ (by omega)]
  have e : before ++ (frame kind channel body ++ after) = (before ++ ⟨#[kind]⟩ ++ number2 channel ++ number4 body.size) ++ (body ++ (⟨#[frameEnd]⟩ ++ after)) := by
    simp [frame, ByteArray.append_assoc]
  have s : (before ++ (⟨#[kind]⟩ : ByteArray) ++ number2 channel ++ number4 body.size).size = before.size + 7 := by simp [ByteArray.size_append, one, two, four]
  have rest : (before ++ (frame kind channel body ++ after)).extract (before.size + 7) (before.size + 7 + body.size) = body := by
    rw [e, middle _ _ _ _ _ s.symm (by omega)]
  have last : (before ++ (frame kind channel body ++ after))[before.size + 7 + body.size]! = frameEnd := by
    have q : before.size + 7 + body.size = (before ++ (⟨#[kind]⟩ : ByteArray) ++ number2 channel ++ number4 body.size).size + (body.size + 0) := by omega
    rw [e, q, at_append _ _ _ (by simp [ByteArray.size_append, one]; omega), at_append _ _ _ (by simp [ByteArray.size_append, one]; omega), at_left _ _ _ (by simp [one])]
    rfl
  unfold take
  simp only [length, total, first, where_, rest, last, size]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp
  omega

/-! ## Texts and tables -/

/-- A text of at most 255 bytes. `none`: it is longer. -/
def short (s : String) : Option ByteArray := let b := s.toUTF8; if b.size < 256 then some (⟨#[b.size.toUInt8]⟩ ++ b) else none
def long (b : ByteArray) : ByteArray := number4 b.size ++ b
def number8 (n : Nat) : ByteArray := number4 (n / 4294967296) ++ number4 n

/-- What can stand in a table, such as the headers of a message. -/
inductive Value
  | none
  | bool (b : Bool)
  | int (n : Int)
  | text (s : String)
  /-- Bytes, or a text that is not UTF-8. -/
  | bytes (b : ByteArray)
  /-- Seconds since 1970. -/
  | time (seconds : Nat)
  | list (l : List Value)
  | table (l : List (String × Value))
  /-- A number with a point, as it came: its letter in AMQP and its bytes. -/
  | other (kind : UInt8) (b : ByteArray)
  deriving Inhabited
abbrev Table := List (String × Value)
instance : Coe String Value := ⟨.text⟩
instance : Coe Bool Value := ⟨.bool⟩
instance : Coe Nat Value := ⟨fun n => .int n⟩
instance : Coe Int Value := ⟨.int⟩
instance (n : Nat) : OfNat Value n := ⟨.int n⟩

def letter (c : Char) : ByteArray := ⟨#[c.toNat.toUInt8]⟩
mutual
/-- With its letter before it. `none`: a name is longer than 255 bytes, or a number does not fit into eight. -/
def Value.written : Value → Option ByteArray
  | .none => some (letter 'V')
  | .bool b => some (letter 't' ++ ⟨#[if b then 1 else 0]⟩)
  | .int n => if -9223372036854775808 ≤ n ∧ n < 9223372036854775808 then some (letter 'l' ++ number8 (n % 18446744073709551616).toNat) else .none
  | .text s => some (letter 'S' ++ long s.toUTF8)
  | .bytes b => some (letter 'x' ++ long b)
  | .time n => if n < 18446744073709551616 then some (letter 'T' ++ number8 n) else .none
  | .list l => (Value.items l).map fun b => letter 'A' ++ long b
  | .table l => (Value.fields l).map fun b => letter 'F' ++ long b
  | .other kind b => some (⟨#[kind]⟩ ++ b)
def Value.items : List Value → Option ByteArray
  | [] => some .empty
  | v :: rest => match v.written, Value.items rest with | some a, some b => some (a ++ b) | _, _ => .none
def Value.fields : List (String × Value) → Option ByteArray
  | [] => some .empty
  | (name, v) :: rest => match short name, v.written, Value.fields rest with | some n, some a, some b => some (n ++ a ++ b) | _, _, _ => .none
end
def Table.written (t : Table) : Option ByteArray := (Value.fields t).map long

/-- What stands at `i`, and where the next begins. `none`: the bytes end before that. -/
def shortAt (b : ByteArray) (i : Nat) : Option (String × Nat) :=
  if i ≥ b.size then none else let n := b[i]!.toNat; if i + 1 + n > b.size then none else some (String.fromUTF8Lossy (b.extract (i + 1) (i + 1 + n)), i + 1 + n)
def longAt (b : ByteArray) (i : Nat) : Option (ByteArray × Nat) :=
  if i + 4 > b.size then none else let n := number4At b i; if i + 4 + n > b.size then none else some (b.extract (i + 4) (i + 4 + n), i + 4 + n)
def number8At (b : ByteArray) (i : Nat) : Nat := number4At b i * 4294967296 + number4At b (i + 4)
/-- The same bytes as a number that can be below zero. -/
def signed (bytes n : Nat) : Int := if 2 * n < 256 ^ bytes then n else (n : Int) - (256 ^ bytes : Nat)

mutual
/-- A value of a table, as RabbitMQ writes them. `fuel`: no more steps than that. -/
def valueAt (b : ByteArray) : (fuel i : Nat) → Option (Value × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    if i ≥ b.size then none else
    let kind := b[i]!; let i := i + 1
    let fixed (n : Nat) (f : Unit → Value) : Option (Value × Nat) := if i + n > b.size then none else some (f (), i + n)
    match Char.ofNat kind.toNat with
    | 'V' => some (.none, i)
    | 't' => fixed 1 fun _ => .bool (b[i]! != 0)
    | 'b' => fixed 1 fun _ => .int (signed 1 b[i]!.toNat)
    | 'B' => fixed 1 fun _ => .int b[i]!.toNat
    | 's' => fixed 2 fun _ => .int (signed 2 (number2At b i))
    | 'u' => fixed 2 fun _ => .int (number2At b i)
    | 'I' => fixed 4 fun _ => .int (signed 4 (number4At b i))
    | 'i' => fixed 4 fun _ => .int (number4At b i)
    | 'l' => fixed 8 fun _ => .int (signed 8 (number8At b i))
    | 'T' => fixed 8 fun _ => .time (number8At b i)
    | 'f' => fixed 4 fun _ => .other kind (b.extract i (i + 4))
    | 'd' => fixed 8 fun _ => .other kind (b.extract i (i + 8))
    | 'D' => fixed 5 fun _ => .other kind (b.extract i (i + 5))
    | 'S' => (longAt b i).map fun (s, next) => (match String.fromUTF8? s with | some s => .text s | none => .bytes s, next)
    | 'x' => (longAt b i).map fun (s, next) => (.bytes s, next)
    | 'A' => if i + 4 > b.size then none else
      let last := i + 4 + number4At b i
      if last > b.size then none else (itemsAt b last fuel (i + 4)).map fun l => (.list l, last)
    | 'F' => if i + 4 > b.size then none else
      let last := i + 4 + number4At b i
      if last > b.size then none else (fieldsAt b last fuel (i + 4)).map fun l => (.table l, last)
    | _ => none
def itemsAt (b : ByteArray) (last : Nat) : (fuel i : Nat) → Option (List Value)
  | 0, _ => none
  | fuel + 1, i => if i == last then some [] else if i > last then none else
    match valueAt b fuel i with
    | none => none
    | some (v, i) => (itemsAt b last fuel i).map (v :: ·)
def fieldsAt (b : ByteArray) (last : Nat) : (fuel i : Nat) → Option (List (String × Value))
  | 0, _ => none
  | fuel + 1, i => if i == last then some [] else if i > last then none else
    match shortAt b i with
    | none => none
    | some (name, i) => match valueAt b fuel i with
      | none => none
      | some (v, i) => (fieldsAt b last fuel i).map ((name, v) :: ·)
end
/-- A table with its length before it. -/
def tableAt (b : ByteArray) (i : Nat) : Option (Table × Nat) :=
  if i + 4 > b.size then none else
  let last := i + 4 + number4At b i
  if last > b.size then none else (fieldsAt b last (b.size + 1) (i + 4)).map fun l => (l, last)
def Table.text (t : Table) (name : String) : String := match t.lookup name with | some (.text s) => s | _ => ""

end Tsunagi.rabbitmq
