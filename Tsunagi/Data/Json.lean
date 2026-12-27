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

end Tsunagi.json

-- Here and not in `Tsunagi.Log`, so that types such as `Decimal` can say it without a log, and the log without them.
namespace Tsunagi.log
/-- How a value of a type stands in a line. To log values of a type of your own, make an instance: `instance : log.Shown Order := ⟨fun o => o.number⟩`. -/
class Shown (α : Type) where
  shown : α → json.Value
end Tsunagi.log
