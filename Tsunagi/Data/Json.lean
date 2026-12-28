module
public import Tsunagi.Data.Hex
/-! JSON (RFC 8259) as a value, and how it is written. `ReadJson.lean` reads it. -/

@[expose] public section
namespace Tsunagi.json

/-- `<` too, so that it can stand in a page between `<script>` and `</script>`. -/
def quotedChar (c : Char) : List Char :=
  if c == '"' || c == '\\' || c == '<' || c.toNat < 32 then ['\\', 'u', '0', '0', hex.char (c.toNat / 16 % 16), hex.char (c.toNat % 16)] else [c]
def quotedChars (s : String) : List Char := s.toList.flatMap quotedChar

theorem char_plain (n : Nat) (h : n < 16) : hex.char n ≠ '"' ∧ hex.char n ≠ '<' ∧ 32 ≤ (hex.char n).toNat := by
  have all : ∀ k : Fin 16, hex.char k ≠ '"' ∧ hex.char k ≠ '<' ∧ 32 ≤ (hex.char k).toNat := by decide
  exact all ⟨n, h⟩
/-- **Whatever people write, it can neither end the text that it stands in, nor begin a tag, nor begin a new line,** which would be a new field of an `event`. -/
theorem quotedChars_safe (s : String) : ∀ c ∈ quotedChars s, c ≠ '"' ∧ c ≠ '<' ∧ 32 ≤ c.toNat := by
  intro c h
  simp only [quotedChars, List.mem_flatMap] at h
  obtain ⟨a, _, h⟩ := h
  unfold quotedChar at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact char_plain _ (Nat.mod_lt _ (by decide))
    · exact char_plain _ (Nat.mod_lt _ (by decide))
  · rename_i plain
    simp only [List.mem_singleton] at h
    subst h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at plain
    exact ⟨plain.1.1.1, plain.1.2, plain.2⟩

/-- A value to answer with. Texts, numbers and `true` can be written as they are: `.object [("name", "Ann"), ("age", 7), ("tags", .list ["a", "b"])]`. -/
inductive Value
  | null
  | bool (b : Bool)
  /-- Browsers know whole numbers only up to 9007199254740991. Larger ones are better sent as a text. -/
  | int (n : Int)
  /-- `digits * 10 ^ exponent`, so nothing is lost: `1.5` is `.decimal 15 (-1)`, and is written `15e-1`. -/
  | decimal (digits exponent : Int)
  | text (s : String)
  | list (l : List Value)
  | object (l : List (String × Value))
instance : Coe String Value := ⟨.text⟩
instance : Coe Bool Value := ⟨.bool⟩
instance : Coe Nat Value := ⟨fun n => .int n⟩
instance : Coe Int Value := ⟨.int⟩
instance (n : Nat) : OfNat Value n := ⟨.int n⟩
instance : OfScientific Value := ⟨fun digits below exponent => .decimal digits (if below then -exponent else exponent)⟩
/-- `null` if there is nothing. -/
def Value.option : Option Value → Value | some j => j | none => .null

def quoted (s : String) : String := "\"" ++ String.ofList (quotedChars s) ++ "\""
mutual
/-- As one line. -/
def Value.line : Value → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .decimal n e => toString n ++ "e" ++ toString e
  | .text s => quoted s
  | .list l => "[" ++ ",".intercalate (Value.lines l) ++ "]"
  | .object l => "{" ++ ",".intercalate (Value.members l) ++ "}"
def Value.lines : List Value → List String
  | [] => []
  | j :: rest => j.line :: Value.lines rest
def Value.members : List (String × Value) → List String
  | [] => []
  | (name, j) :: rest => (quoted name ++ ":" ++ j.line) :: Value.members rest
end

/-! ## The same, written faster

`line` says what is written, and all theorems are about it. It makes a text for each part and copies it for each value around it. So what runs is this: all goes to the end of one text. `line_fast` shows that it is the same, and only for that reason the compiler takes it. -/

/-- Whether this byte of a text stands for itself. Those of a character beyond ASCII are all 128 or more. -/
def isPlain (b : UInt8) : Bool := 32 ≤ b && b != 34 && b != 60 && b != 92
def plainFrom (s : String) (i : Nat) : Bool := if h : i < s.utf8ByteSize then isPlain (s.getUTF8Byte ⟨i⟩ h) && plainFrom s (i + 1) else true
termination_by s.utf8ByteSize - i
def putChar (out : String) (c : Char) : String := if c == '"' || c == '\\' || c == '<' || c.toNat < 32 then ((out ++ "\\u00").push (hex.char (c.toNat / 16 % 16))).push (hex.char (c.toNat % 16)) else out.push c
/-- Mostly there is nothing to mark, and then all is copied at once. -/
def putQuoted (s out : String) : String := ((if plainFrom s 0 then out.push '"' ++ s else s.foldl putChar (out.push '"'))).push '"'
mutual
def Value.put : Value → String → String
  | .null, out => out ++ "null"
  | .bool b, out => out ++ if b then "true" else "false"
  | .int n, out => out ++ toString n
  | .decimal n e, out => (out ++ toString n).push 'e' ++ toString e
  | .text s, out => putQuoted s out
  | .list [], out => out ++ "[]"
  | .list (j :: rest), out => (Value.putMore rest (j.put (out.push '['))).push ']'
  | .object [], out => out ++ "{}"
  | .object ((name, j) :: rest), out => (Value.putMembers rest (j.put ((putQuoted name (out.push '{')).push ':'))).push '}'
def Value.putMore : List Value → String → String
  | [], out => out
  | j :: rest, out => Value.putMore rest (j.put (out.push ','))
def Value.putMembers : List (String × Value) → String → String
  | [], out => out
  | (name, j) :: rest, out => Value.putMembers rest (j.put ((putQuoted name (out.push ',')).push ':'))
end

theorem plainFrom_all (s : String) (i : Nat) (h : plainFrom s i = true) : ∀ j, i ≤ j → (g : j < s.toByteArray.size) → isPlain s.toByteArray[j] = true := by
  fun_induction plainFrom s i with
  | case1 i small ih =>
    simp only [Bool.and_eq_true] at h
    intro j le g
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.1
    · exact ih h.2 j lt g
  | case2 i large => intro j le g; exact absurd (Nat.lt_of_le_of_lt le g) large
theorem plain_char (s : String) (h : plainFrom s 0 = true) (c : Char) (m : c ∈ s.toList) : quotedChar c = [c] := by
  unfold quotedChar
  split
  · rename_i marked
    exfalso
    have small : c.toNat < 128 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at marked
      rcases marked with ((rfl | rfl) | rfl) | h <;> first | decide | omega
    have all : ∀ n : Fin 128, let c := Char.ofNat n; (c == '"' || c == '\\' || c == '<' || c.toNat < 32) = true → c.utf8Size = 1 ∧ isPlain c.val.toUInt8 = false := by decide
    have one := all ⟨c.toNat, small⟩
    simp only [Char.ofNat_toNat] at one
    have ⟨size, bad⟩ := one marked
    have there : c.val.toUInt8 ∈ s.toByteArray.data.toList := by
      rw [← String.utf8Encode_toList]
      simp only [List.utf8Encode, List.mem_flatMap]
      exact ⟨c, m, by simp [String.utf8EncodeChar_eq_singleton size]⟩
    obtain ⟨j, g, same⟩ := List.getElem_of_mem there
    have := plainFrom_all s 0 h j (Nat.zero_le _) (by simpa using g)
    have same : s.toByteArray[j]'(by simpa using g) = c.val.toUInt8 := same
    rw [same, bad] at this
    contradiction
  · rfl
theorem putChar_eq (out : String) (c : Char) : putChar out c = out ++ String.ofList (quotedChar c) := by
  unfold putChar
  split <;> (rename_i h; simp only [quotedChar, h, Bool.false_eq_true, ite_true, ite_false]; apply String.toList_inj.mp; simp)
theorem putChars_eq (l : List Char) : ∀ out : String, l.foldl putChar out = out ++ String.ofList (l.flatMap quotedChar) := by
  induction l with
  | nil => intro out; simp
  | cons c l ih => intro out; rw [List.foldl_cons, ih, putChar_eq]; apply String.toList_inj.mp; simp
theorem putQuoted_eq (s out : String) : putQuoted s out = out ++ quoted s := by
  unfold putQuoted quoted quotedChars
  split
  · rename_i h
    have go (l : List Char) (all : ∀ c ∈ l, quotedChar c = [c]) : l.flatMap quotedChar = l := by
      induction l with
      | nil => rfl
      | cons c l ih => rw [List.flatMap_cons, all c (by simp), ih fun d m => all d (by simp [m])]; rfl
    have same := go s.toList (plain_char s h)
    rw [same]; apply String.toList_inj.mp; simp
  · rw [String.foldl_eq_foldl_toList, putChars_eq]; apply String.toList_inj.mp; simp

/-- What follows the first member, with its commas. -/
def commas (l : List String) : List Char := l.flatMap fun s => ',' :: s.toList
theorem intercalate_commas (s : String) (l : List String) : (",".intercalate (s :: l)).toList = s.toList ++ commas l := by
  rw [String.toList_intercalate]
  induction l generalizing s with
  | nil => simp [commas, List.intercalate]
  | cons t l ih =>
    have := ih t
    simp only [List.map_cons, List.intercalate, List.intersperse, List.flatten_cons, commas, List.flatMap_cons] at this ⊢
    rw [this]; simp [show ",".toList = [','] by decide]
mutual
theorem Value.put_eq : (j : Value) → (out : String) → j.put out = out ++ j.line
  | .null, _ | .bool _, _ | .int _, _ => by simp only [Value.put, Value.line]
  | .decimal .., _ => by simp only [Value.put, Value.line]; apply String.toList_inj.mp; simp
  | .text _, _ => by simp only [Value.put, Value.line, putQuoted_eq]
  | .list [], _ | .object [], _ => by simp only [Value.put, Value.line, Value.lines, Value.members]; apply String.toList_inj.mp; simp
  | .list (j :: rest), _ => by
    simp only [Value.put, Value.line, Value.lines, Value.putMore_eq rest, Value.put_eq j]
    apply String.toList_inj.mp; simp only [String.toList_append, intercalate_commas]; simp
  | .object ((name, j) :: rest), _ => by
    simp only [Value.put, Value.line, Value.members, Value.putMembers_eq rest, Value.put_eq j, putQuoted_eq]
    apply String.toList_inj.mp; simp only [String.toList_append, intercalate_commas]; simp
theorem Value.putMore_eq : (l : List Value) → (out : String) → Value.putMore l out = out ++ String.ofList (commas (Value.lines l))
  | [], _ => by simp only [Value.putMore, Value.lines]; apply String.toList_inj.mp; simp [commas]
  | j :: rest, _ => by
    simp only [Value.putMore, Value.lines, Value.putMore_eq rest, Value.put_eq j]
    apply String.toList_inj.mp; simp [commas]
theorem Value.putMembers_eq : (l : List (String × Value)) → (out : String) → Value.putMembers l out = out ++ String.ofList (commas (Value.members l))
  | [], _ => by simp only [Value.putMembers, Value.members]; apply String.toList_inj.mp; simp [commas]
  | (name, j) :: rest, _ => by
    simp only [Value.putMembers, Value.members, Value.putMembers_eq rest, Value.put_eq j, putQuoted_eq]
    apply String.toList_inj.mp; simp [commas]
end
def Value.lineFast (j : Value) : String := j.put ""
/-- **What runs writes what `line` says.** -/
@[csimp] theorem line_fast : @Value.line = @Value.lineFast := by
  funext j; simp only [Value.lineFast, Value.put_eq]; apply String.toList_inj.mp; simp

end Tsunagi.json

-- Here and not in `Tsunagi.Log`, so that types such as `Decimal` can say it without a log, and the log without them.
namespace Tsunagi.log
/-- How a value of a type stands in a line. To log values of a type of your own, make an instance: `instance : log.Shown Order := ⟨fun o => o.number⟩`. -/
class Shown (α : Type) where
  shown : α → json.Value
end Tsunagi.log
