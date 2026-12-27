module
public import TsunagiHttp.Session
/-! What browsers and programs send each other: the fields of a form or of an address, and JSON to answer with. -/

@[expose] public section
namespace Tsunagi.http

/-! ## Fields: `name=Ann+Lee&city=K%C3%B6ln` -/

/-- One name or value as it was before it was sent. `none`: half a `%`, or no UTF-8. -/
def fieldValue (s : String) : Option String :=
  (decode (s.toUTF8.data.toList.map fun b => if b == 0x2b then 0x20 else b)).bind fun l => String.fromUTF8? ⟨l.toArray⟩
/-- The fields of a form or of an address, in their order. A name can be there more than once: `lookup` finds the first. `none`: one of them makes no sense. -/
def fieldsOf (s : String) : Option (List (String × String)) :=
  if s.isEmpty then some [] else
  (s.splitOn "&").mapM fun f => match f.splitOn "=" with
    | [k, v] => return (← fieldValue k, ← fieldValue v)
    | [k] => return (← fieldValue k, "")
    -- Browsers write a `=` in a value as `%3D`, but people do not.
    | k :: v => return (← fieldValue k, ← fieldValue ("=".intercalate v))
    | [] => none
/-- What comes after `?`, as fields. -/
def Request.fields (r : Request) : Option (List (String × String)) := fieldsOf r.query
/-- The fields of a form that came as a body, as browsers send it if nothing else is said (`application/x-www-form-urlencoded`). For files there is `takePiece`, but nothing here that reads `multipart/form-data`. -/
def formOf (body : ByteArray) : Option (List (String × String)) := (String.fromUTF8? body).bind fieldsOf

/-- What goes into an address as it is. -/
def goesPlain (b : UInt8) : Bool := (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x5a) || (0x61 ≤ b && b ≤ 0x7a) || b == 0x2d || b == 0x2e || b == 0x5f || b == 0x7e
def fieldByte (b : UInt8) : List UInt8 := if goesPlain b then [b] else [0x25, digit (b / 16), digit (b % 16)]
/-- A name or a value for an address, such as `"/?q=" ++ http.fieldText q`: all but letters, digits and `-._~` as `%XX`. -/
def fieldText (s : String) : String := String.ofList ((s.toUTF8.data.toList.flatMap fieldByte).map fun b => Char.ofNat b.toNat)

/-- With `∀ c ∈ ..` in place of `all`, this takes Lean 13 seconds. -/
theorem fieldByte_read : ∀ n : Fin 256, let b := UInt8.ofNat n
    (fieldByte b).all (fun c => c < 128 && c != 0x2b) = true ∧ (goesPlain b = true → b ≠ 0x25) := by decide +kernel
theorem decode_cons (b : UInt8) (rest : List UInt8) (h : b ≠ 0x25) : decode (b :: rest) = (decode rest).map (b :: ·) := by
  rw [decode.eq_def]; split
  · contradiction
  · rename_i same; exact absurd (List.cons.inj same).1 h
  · rename_i same; obtain ⟨rfl, rfl⟩ := List.cons.inj same; simp [h]
theorem decode_field (l : List UInt8) : decode (l.flatMap fieldByte) = some l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    have small := fieldByte_read ⟨b.toNat, b.toNat_lt⟩
    have digits := digits_value ⟨b.toNat, b.toNat_lt⟩
    simp only [UInt8.ofNat_toNat] at small digits
    rw [List.flatMap_cons]
    by_cases h : goesPlain b = true
    · rw [show fieldByte b = [b] by simp [fieldByte, h], List.singleton_append, decode_cons _ _ (small.2 h), ih]; rfl
    · rw [show fieldByte b = [0x25, digit (b / 16), digit (b % 16)] by simp [fieldByte, h]]
      simp [decode, digits, ih]
theorem field_ascii (l : List UInt8) : ∀ c ∈ l.flatMap fieldByte, c < 128 ∧ c ≠ 0x2b := by
  intro c h
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
  have := (fieldByte_read ⟨b.toNat, b.toNat_lt⟩).1
  simp only [UInt8.ofNat_toNat] at this
  simpa using List.all_eq_true.mp this c h
theorem ascii_byte (n : Fin 128) : String.utf8EncodeChar (Char.ofNat n) = [UInt8.ofNat n] := by
  have all : ∀ n : Fin 128, (Char.ofNat n).utf8Size = 1 ∧ (Char.ofNat n).val.toUInt8 = UInt8.ofNat n := by decide
  rw [String.utf8EncodeChar_eq_singleton (all n).1, (all n).2]
theorem ascii_bytes (l : List UInt8) (h : ∀ c ∈ l, c < 128) : (String.ofList (l.map fun b => Char.ofNat b.toNat)).toUTF8.data.toList = l := by
  show ((l.map fun b => Char.ofNat b.toNat).utf8Encode).data.toList = l
  simp only [List.utf8Encode]
  induction l with
  | nil => rfl
  | cons b rest ih =>
    have := ascii_byte ⟨b.toNat, by simpa [UInt8.lt_iff_toNat_lt] using h b (by simp)⟩
    simp only [UInt8.ofNat_toNat] at this
    simp only [List.map_cons, List.flatMap_cons, this]
    simpa using ih fun c m => h c (List.mem_cons_of_mem _ m)
/-- **Whatever text is written into an address, it is read as the same again.** -/
theorem fieldValue_fieldText (s : String) : fieldValue (fieldText s) = some s := by
  have ascii := field_ascii s.toUTF8.data.toList
  unfold fieldValue fieldText
  rw [ascii_bytes _ fun c h => (ascii c h).1]
  have same : (s.toUTF8.data.toList.flatMap fieldByte).map (fun b => if b == 0x2b then 0x20 else b) = s.toUTF8.data.toList.flatMap fieldByte := by
    conv => rhs; rw [← List.map_id (s.toUTF8.data.toList.flatMap fieldByte)]
    exact List.map_congr_left fun c h => by simp [(ascii c h).2]
  rw [same, decode_field]
  have valid : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  simp only [Option.bind_some, String.fromUTF8?]
  split
  · rfl
  · contradiction

/-! ## JSON -/

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
/-- `<` too, so that it can stand in a page between `<script>` and `</script>`. -/
def jsonChar (c : Char) : List Char :=
  if c == '"' || c == '\\' || c == '<' || c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)] else [c]
def jsonChars (s : String) : List Char := s.toList.flatMap jsonChar

theorem hexDigit_plain (n : Nat) (h : n < 16) : hexDigit n ≠ '"' ∧ hexDigit n ≠ '<' ∧ 32 ≤ (hexDigit n).toNat := by
  have all : ∀ k : Fin 16, hexDigit k ≠ '"' ∧ hexDigit k ≠ '<' ∧ 32 ≤ (hexDigit k).toNat := by decide
  exact all ⟨n, h⟩
/-- **Whatever people write, it can neither end the text that it stands in, nor begin a tag, nor begin a new line,** which would be a new field of an `event`. -/
theorem jsonChars_safe (s : String) : ∀ c ∈ jsonChars s, c ≠ '"' ∧ c ≠ '<' ∧ 32 ≤ c.toNat := by
  intro c h
  simp only [jsonChars, List.mem_flatMap] at h
  obtain ⟨a, _, h⟩ := h
  unfold jsonChar at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact hexDigit_plain _ (Nat.mod_lt _ (by decide))
    · exact hexDigit_plain _ (Nat.mod_lt _ (by decide))
  · rename_i plain
    simp only [List.mem_singleton] at h
    subst h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at plain
    exact ⟨plain.1.1.1, plain.1.2, plain.2⟩

/-- A value to answer with. Texts, numbers and `true` can be written as they are: `.object [("name", "Ann"), ("age", 7), ("tags", .list ["a", "b"])]`. -/
inductive Json
  | null
  | bool (b : Bool)
  /-- Browsers know whole numbers only up to 9007199254740991. Larger ones are better sent as a text. -/
  | int (n : Int)
  /-- `digits * 10 ^ exponent`, so nothing is lost: `1.5` is `.decimal 15 (-1)`, and is written `15e-1`. -/
  | decimal (digits exponent : Int)
  | text (s : String)
  | list (l : List Json)
  | object (l : List (String × Json))
instance : Coe String Json := ⟨.text⟩
instance : Coe Bool Json := ⟨.bool⟩
instance : Coe Nat Json := ⟨fun n => .int n⟩
instance : Coe Int Json := ⟨.int⟩
instance (n : Nat) : OfNat Json n := ⟨.int n⟩
instance : OfScientific Json := ⟨fun digits below exponent => .decimal digits (if below then -exponent else exponent)⟩
/-- `null` if there is nothing. -/
def Json.option : Option Json → Json | some j => j | none => .null

def jsonText (s : String) : String := "\"" ++ String.ofList (jsonChars s) ++ "\""
mutual
/-- As one line. -/
def Json.line : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .decimal n e => toString n ++ "e" ++ toString e
  | .text s => jsonText s
  | .list l => "[" ++ ",".intercalate (Json.lines l) ++ "]"
  | .object l => "{" ++ ",".intercalate (Json.members l) ++ "}"
def Json.lines : List Json → List String
  | [] => []
  | j :: rest => j.line :: Json.lines rest
def Json.members : List (String × Json) → List String
  | [] => []
  | (name, j) :: rest => (jsonText name ++ ":" ++ j.line) :: Json.members rest
end
def Json.answer (j : Json) (status : Nat := 200) : Answer := .json (j.line ++ "\n") status
/-- For `more`, see `event`. -/
def Json.event (j : Json) (name id : String := "") : ByteArray := http.event j.line name id

end Tsunagi.http
