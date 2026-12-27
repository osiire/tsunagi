module
public import TsunagiHttp.Forms
/-! Reads JSON (RFC 8259): first the characters as tokens, then the tokens as a value. Both go once over what came and keep what is open in a list, not on the stack, so that nobody can end the program with a long or deep text. -/

@[expose] public section
namespace Tsunagi.http
namespace Json

/-! ## Words: numbers, `true`, `false` and `null` -/

def digitOf (c : Char) : Option Nat := if 48 ≤ c.toNat && c.toNat ≤ 57 then some (c.toNat - 48) else none
/-- The digits that come first, after those that make up `n`, and what follows. -/
def digitsFrom (n : Nat) : List Char → Nat × List Char
  | [] => (n, [])
  | c :: rest => match digitOf c with
    | some d => digitsFrom (10 * n + d) rest
    | none => (n, c :: rest)
/-- At least one digit. -/
def digits : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest => (digitOf c).map fun d => digitsFrom d rest
/-- With its sign. A `+` is allowed only in an exponent. -/
def exponentOf : List Char → Option Int
  | '-' :: l => whole l |>.map fun n => -n
  | '+' :: l => whole l
  | l => whole l
where whole (l : List Char) : Option Int := (digits l).bind fun (n, rest) => if rest.isEmpty then some n else none
/-- What comes after the digits before the point. `sign` is 1 or -1. -/
def numberRest (sign : Int) (n : Nat) : List Char → Option Json
  | [] => some (.int (sign * n))
  | '.' :: l => do
    let (_, after) ← digits l
    let (all, _) := digitsFrom n l
    let places : Int := l.length - after.length
    match after with
    | [] => some (.decimal (sign * all) (-places))
    | e :: l => if e == 'e' || e == 'E' then (exponentOf l).map fun x => .decimal (sign * all) (x - places) else none
  | e :: l => if e == 'e' || e == 'E' then (exponentOf l).map fun x => .decimal (sign * n) x else none
def unsigned (sign : Int) : List Char → Option Json
  -- No digit can follow a 0, and `numberRest` takes none.
  | '0' :: l => numberRest sign 0 l
  | l => (digits l).bind fun (n, rest) => numberRest sign n rest
/-- The most characters of a number. The time for a long one grows with the square of its length. -/
def longest : Nat := 1000
def word (l : List Char) : Option Json :=
  if l = ['n', 'u', 'l', 'l'] then some .null else if l = ['t', 'r', 'u', 'e'] then some (.bool true) else if l = ['f', 'a', 'l', 's', 'e'] then some (.bool false)
  else if l.length > longest then none
  else match l with
    | '-' :: l => unsigned (-1) l
    | l => unsigned 1 l

/-! ## Texts -/

def hexOf (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48) else if 97 ≤ n && n ≤ 102 then some (n - 87) else if 65 ≤ n && n ≤ 70 then some (n - 55) else none
def short : Char → Option Nat
  | '"' => some 34 | '\\' => some 92 | '/' => some 47 | 'b' => some 8 | 'f' => some 12 | 'n' => some 10 | 'r' => some 13 | 't' => some 9 | _ => none
/-- The numbers of the characters, the last one first. A character that was sent as two `\u` is still two numbers. -/
def units (done : List Nat) : List Char → Option (List Nat)
  | [] => some done
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    match hexOf a, hexOf b, hexOf c, hexOf d with
    | some a, some b, some c, some d => units ((((a * 16 + b) * 16 + c) * 16 + d) :: done) rest
    | _, _, _, _ => none
  | '\\' :: c :: rest => match short c with
    | some n => units (n :: done) rest
    | none => none
  | c :: rest => if c == '\\' then none else units (c.toNat :: done) rest
/-- Takes them from the last to the first, which puts them in order. Half of a pair alone is no character. -/
def joined (done : List Char) : List Nat → Option (List Char)
  | [] => some done
  | n :: rest =>
    if 0xdc00 ≤ n && n < 0xe000 then match rest with
      | high :: rest => if 0xd800 ≤ high && high < 0xdc00 then joined (Char.ofNat (0x10000 + (high - 0xd800) * 0x400 + (n - 0xdc00)) :: done) rest else none
      | [] => none
    else if 0xd800 ≤ n && n < 0xdc00 then none
    else joined (Char.ofNat n :: done) rest
def textOf (l : List Char) : Option Json := ((units [] l).bind (joined [])).map fun l => .text (String.ofList l)

/-! ## Tokens -/

inductive Token
  /-- One of `[]{},:`. -/
  | sign (c : Char)
  /-- A value that has no others in it. -/
  | leaf (j : Json)
/-- Where in the characters we are, with what was seen of a word or a text, the last first. -/
inductive Place
  | between
  | word (seen : List Char)
  | text (seen : List Char)
  | escaped (seen : List Char)
def isSpace (c : Char) : Bool := c == ' ' || c == '\n' || c == '\r' || c == '\t'
def isSign (c : Char) : Bool := c == '[' || c == ']' || c == '{' || c == '}' || c == ',' || c == ':'
/-- The last token first. -/
def tokens (done : List Token) : Place → List Char → Option (List Token)
  | .between, [] => some done
  | .between, c :: rest =>
    if isSpace c then tokens done .between rest else if isSign c then tokens (.sign c :: done) .between rest
    else if c == '"' then tokens done (.text []) rest else tokens done (.word [c]) rest
  | .word seen, [] => (word seen.reverse).map fun j => .leaf j :: done
  | .word seen, c :: rest =>
    if isSpace c || isSign c then match word seen.reverse with
      | some j => tokens (if isSign c then .sign c :: .leaf j :: done else .leaf j :: done) .between rest
      | none => none
    else tokens done (.word (c :: seen)) rest
  | .text seen, c :: rest =>
    if c == '"' then match textOf seen.reverse with
      | some j => tokens (.leaf j :: done) .between rest
      | none => none
    else if c == '\\' then tokens done (.escaped (c :: seen)) rest
    else if c.toNat < 32 then none else tokens done (.text (c :: seen)) rest
  | .escaped seen, c :: rest => tokens done (.text (c :: seen)) rest
  | .text _, [] => none
  | .escaped _, [] => none

/-! ## Values -/

/-- A list or an object that has begun, the last member first. -/
inductive Begun
  | list (l : List Json)
  | object (l : List (String × Json)) (name : String)
/-- What must come next. `first`: it may also end here, since nothing came yet. -/
inductive Next
  | value (first : Bool)
  | name (first : Bool) (l : List (String × Json))
  | colon (l : List (String × Json)) (name : String)
  | after (j : Json)
/-- `room`: how many more can begin within each other. -/
def value : Next → List Begun → (room : Nat) → List Token → Option Json
  | .value _, up, room, .leaf j :: rest => value (.after j) up room rest
  | .value first, up, room, .sign c :: rest =>
    if c == '[' then match room with
      | room + 1 => value (.value true) (.list [] :: up) room rest
      | 0 => none
    else if c == '{' then match room with
      | room + 1 => value (.name true []) up room rest
      | 0 => none
    else if first && c == ']' then value (.after (.list [])) up.tail (room + 1) rest
    else none
  | .name _ l, up, room, .leaf (.text name) :: rest => value (.colon l name) up room rest
  | .name first _, up, room, .sign c :: rest => if first && c == '}' then value (.after (.object [])) up (room + 1) rest else none
  | .colon l name, up, room, .sign c :: rest => if c == ':' then value (.value false) (.object l name :: up) room rest else none
  | .after j, .list l :: up, room, .sign c :: rest =>
    if c == ',' then value (.value false) (.list (j :: l) :: up) room rest
    else if c == ']' then value (.after (.list (j :: l).reverse)) up (room + 1) rest else none
  | .after j, .object l name :: up, room, .sign c :: rest =>
    if c == ',' then value (.name false ((name, j) :: l)) up room rest
    else if c == '}' then value (.after (.object ((name, j) :: l).reverse)) up (room + 1) rest else none
  | .after j, [], _, [] => some j
  | _, _, _, _ => none

/-- How many lists and objects can stand within each other, so that a function that calls itself for each of them has enough stack. -/
def deepest : Nat := 500
/-- `none`: this is no JSON, or it is deeper than `deepest`, has a number of more than `longest` characters, or a text with half a character (`"\ud800"`). -/
def read (s : String) : Option Json := (tokens [] .between s.toList).bind fun l => value (.value false) [] deepest l.reverse

/-! ## To take it apart -/

/-- A member of an object, the first one if there are several of that name. -/
def field (j : Json) (name : String) : Option Json := match j with | .object l => l.lookup name | _ => none
def asText : Json → Option String | .text s => some s | _ => none
/-- Only what was written as a whole number, so neither `1.0` nor `1e3`. -/
def asInt : Json → Option Int | .int n => some n | _ => none
def asBool : Json → Option Bool | .bool b => some b | _ => none
def asList : Json → Option (List Json) | .list l => some l | _ => none

/-! ## What was written is read as the same -/

mutual
/-- What `read` takes at this place: not deeper than `room`, and no number longer than `longest`. -/
def fits : Json → (room : Nat) → Bool
  | .int n, _ => (toString n).toList.length ≤ longest
  | .decimal n e, _ => (toString n ++ "e" ++ toString e).toList.length ≤ longest
  | .list l, room => 0 < room && fitAll l (room - 1)
  | .object l, room => 0 < room && fitMembers l (room - 1)
  | _, _ => true
def fitAll : List Json → Nat → Bool
  | [], _ => true
  | j :: l, room => fits j room && fitAll l room
def fitMembers : List (String × Json) → Nat → Bool
  | [], _ => true
  | (_, j) :: l, room => fits j room && fitMembers l room
end

theorem digitChar_hex (d : Nat) (h : d < 10) : d.digitChar = hexDigit d := by
  match d, h with
  | 0, _ => exact Nat.digitChar_eq_zero.2 rfl
  | 1, _ => exact Nat.digitChar_eq_one.2 rfl
  | 2, _ => exact Nat.digitChar_eq_two.2 rfl
  | 3, _ => exact Nat.digitChar_eq_three.2 rfl
  | 4, _ => exact Nat.digitChar_eq_four.2 rfl
  | 5, _ => exact Nat.digitChar_eq_five.2 rfl
  | 6, _ => exact Nat.digitChar_eq_six.2 rfl
  | 7, _ => exact Nat.digitChar_eq_seven.2 rfl
  | 8, _ => exact Nat.digitChar_eq_eight.2 rfl
  | 9, _ => exact Nat.digitChar_eq_nine.2 rfl
theorem digitOf_digitChar (d : Nat) (h : d < 10) : digitOf d.digitChar = some d := by
  have all : ∀ d : Fin 10, digitOf (hexDigit d.val) = some d.val := by decide
  rw [digitChar_hex d h]; exact all ⟨d, h⟩
theorem digitsFrom_toDigits (n : Nat) : ∀ rest, digitsFrom 0 (Nat.toDigits 10 n ++ rest) = digitsFrom n rest := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro rest
    by_cases h : n < 10
    · simp [Nat.toDigits_of_lt_base h, digitsFrom, digitOf_digitChar n h]
    · rw [Nat.toDigits_of_base_le (by decide) (by omega), List.append_assoc, ih (n / 10) (by omega)]
      simp only [List.singleton_append, digitsFrom, digitOf_digitChar (n % 10) (by omega)]
      rw [show 10 * (n / 10) + n % 10 = n by omega]
/-- The first digit is 0 only for 0. -/
theorem toDigits_first (n : Nat) : ∃ c l, Nat.toDigits 10 n = c :: l ∧ (digitOf c).isSome ∧ (c = '0' → n = 0 ∧ l = []) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 10
    · refine ⟨n.digitChar, [], Nat.toDigits_of_lt_base h, by simp [digitOf_digitChar n h], fun e => ⟨?_, rfl⟩⟩
      have := digitOf_digitChar n h
      rw [e] at this; exact (Option.some.inj this).symm
    · obtain ⟨c, l, same, digit, zero⟩ := ih (n / 10) (by omega)
      refine ⟨c, l ++ [(n % 10).digitChar], by rw [Nat.toDigits_of_base_le (by decide) (by omega), same]; rfl, digit, fun e => ?_⟩
      have := (zero e).1; omega
theorem digits_toDigits (n : Nat) (rest : List Char) : digits (Nat.toDigits 10 n ++ rest) = some (digitsFrom n rest) := by
  rw [← digitsFrom_toDigits]
  obtain ⟨c, l, same, digit, _⟩ := toDigits_first n
  obtain ⟨d, digit⟩ := Option.isSome_iff_exists.mp digit
  simp [same, digits, digitsFrom, digit]
theorem int_chars (n : Int) : (toString n).toList = if n < 0 then '-' :: Nat.toDigits 10 n.natAbs else Nat.toDigits 10 n.natAbs := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  by_cases h : n < 0
  · simp [h, show ¬ 0 ≤ n by omega, Nat.toList_repr, show (-n).toNat = n.natAbs by omega]
  · simp [h, show 0 ≤ n by omega, Nat.toList_repr, show n.toNat = n.natAbs by omega]
theorem unsigned_toDigits (sign : Int) (n : Nat) (rest : List Char) (h : rest = [] ∨ ∃ l, rest = 'e' :: l) :
    unsigned sign (Nat.toDigits 10 n ++ rest) = numberRest sign n rest := by
  have stop : digitsFrom n rest = (n, rest) := by rcases h with rfl | ⟨l, rfl⟩ <;> simp [digitsFrom, show digitOf 'e' = none by decide]
  by_cases zero : n = 0
  · subst zero
    simp [unsigned, Nat.toDigits_of_lt_base, Nat.digitChar_eq_zero.2]
  · have all := digits_toDigits n rest
    obtain ⟨c, l, same, _, first⟩ := toDigits_first n
    rw [same] at all ⊢
    have : c ≠ '0' := fun e => zero (first e).1
    rw [List.cons_append] at all ⊢
    unfold unsigned
    split
    · rename_i e; exact absurd (List.cons.inj e).1 this
    · rw [all, stop]; rfl
theorem exponentOf_int (e : Int) : exponentOf (toString e).toList = some e := by
  have whole (n : Nat) : exponentOf.whole (Nat.toDigits 10 n) = some (n : Int) := by
    have := digits_toDigits n []
    simp only [List.append_nil] at this
    simp [exponentOf.whole, this, digitsFrom]
  rw [int_chars]
  split
  · simp only [exponentOf, whole, Option.map_some]; congr 1; omega
  · obtain ⟨c, l, same, digit, _⟩ := toDigits_first e.natAbs
    have := whole e.natAbs
    rw [same] at this ⊢
    unfold exponentOf
    split
    · rename_i h; rw [(List.cons.inj h).1] at digit; exact absurd digit (by decide)
    · rename_i h; rw [(List.cons.inj h).1] at digit; exact absurd digit (by decide)
    · rw [this]; congr 1; omega
theorem word_number (n : Int) (rest : List Char) (h : rest = [] ∨ ∃ l, rest = 'e' :: l) (small : ((toString n).toList ++ rest).length ≤ longest) :
    word ((toString n).toList ++ rest) = numberRest (if n < 0 then -1 else 1) n.natAbs rest := by
  obtain ⟨c, l, same, digit, _⟩ := toDigits_first n.natAbs
  have long : ¬ ((toString n).toList ++ rest).length > longest := by omega
  have no (x : Char) (h : (digitOf x).isSome = false) : c ≠ x := fun e => by rw [e, h] at digit; contradiction
  have value := unsigned_toDigits (if n < 0 then -1 else 1) n.natAbs rest h
  rw [int_chars] at long ⊢
  unfold word
  by_cases neg : n < 0
  · simp only [neg, ite_true, List.cons_append] at long value ⊢
    simp only [List.cons.injEq, show ('-' = 'n') = False by decide, show ('-' = 't') = False by decide, show ('-' = 'f') = False by decide, false_and, ite_false, long, value]
  · simp only [neg, ite_false] at long value ⊢
    rw [same] at long value ⊢
    simp only [List.cons_append] at long value ⊢
    simp only [List.cons.injEq, no 'n' (by decide), no 't' (by decide), no 'f' (by decide), false_and, ite_false, long]
    split
    · rename_i e; exact absurd (List.cons.inj e).1 (no '-' (by decide))
    · exact value
theorem numberRest_e (sign : Int) (n : Nat) (l : List Char) : numberRest sign n ('e' :: l) = (exponentOf l).map fun x => .decimal (sign * n) x := by simp [numberRest]
theorem sign_abs (n : Int) : (if n < 0 then -1 else 1) * (n.natAbs : Int) = n := by split <;> omega

theorem units_char (c : Char) (done : List Nat) (rest : List Char) : units done (jsonChar c ++ rest) = units (c.toNat :: done) rest := by
  unfold jsonChar
  split
  · rename_i h
    have small : c.toNat < 128 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ((rfl | rfl) | rfl) | h
      · decide
      · decide
      · decide
      · omega
    have all : ∀ n : Fin 128, hexOf (hexDigit (n.val / 16 % 16)) = some (n.val / 16) ∧ hexOf (hexDigit (n.val % 16)) = some (n.val % 16) := by decide
    have := all ⟨c.toNat, small⟩
    simp only [List.cons_append, List.nil_append, units, this, show hexOf '0' = some 0 by decide]
    rw [show ((0 * 16 + 0) * 16 + c.toNat / 16) * 16 + c.toNat % 16 = c.toNat by omega]
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have : c ≠ '\\' := h.1.1.2
    simp [units, this]
theorem units_chars (l : List Char) : ∀ done, units done (l.flatMap jsonChar) = some ((l.map Char.toNat).reverse ++ done) := by
  induction l with
  | nil => intro done; simp [units]
  | cons c l ih => intro done; rw [List.flatMap_cons, units_char, ih]; simp
theorem joined_chars (l : List Char) : ∀ done, joined done (l.map Char.toNat) = some (l.reverse ++ done) := by
  induction l with
  | nil => intro done; simp [joined]
  | cons c l ih =>
    intro done
    have valid : c.toNat < 0xd800 ∨ 0xdfff < c.toNat ∧ c.toNat < 0x110000 := c.valid
    have low : ¬(0xdc00 ≤ c.toNat ∧ c.toNat < 0xe000) := by omega
    have high : ¬(0xd800 ≤ c.toNat ∧ c.toNat < 0xdc00) := by omega
    rw [List.map_cons, joined.eq_def]
    simp only [Bool.and_eq_true, decide_eq_true_eq, low, high, ite_false, ih, Char.ofNat_toNat]; simp
theorem textOf_jsonChars (s : String) : textOf (jsonChars s) = some (.text s) := by
  simp [textOf, jsonChars, units_chars, ← List.map_reverse, joined_chars]

/-- Where a word can end. -/
def ends : List Char → Prop
  | [] => True
  | c :: _ => isSign c = true
theorem sign_no_space (c : Char) (h : isSign c = true) : isSpace c = false := by
  simp only [isSign, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
theorem tokens_sign (c : Char) (h : isSign c = true) (done : List Token) (rest : List Char) : tokens done .between (c :: rest) = tokens (.sign c :: done) .between rest := by
  simp [tokens, h, sign_no_space c h]
def inWord (c : Char) : Bool := !isSpace c && !isSign c && c != '"'
theorem tokens_seen (done : List Token) (j : Json) (rest : List Char) (e : ends rest) (w : List Char) : ∀ seen, w.all inWord → word (seen.reverse ++ w) = some j →
    tokens done (.word seen) (w ++ rest) = tokens (.leaf j :: done) .between rest := by
  induction w with
  | nil =>
    intro seen _ h
    simp only [List.append_nil] at h
    cases rest with
    | nil => simp [tokens, h]
    | cons c rest => rw [tokens_sign c e]; simp [tokens, h, show isSign c = true from e]
  | cons c w ih =>
    intro seen all h
    simp only [List.all_cons, Bool.and_eq_true, inWord, Bool.not_eq_true'] at all
    simp only [List.cons_append, tokens, all.1.1, Bool.or_self, Bool.false_eq_true, ite_false]
    exact ih _ all.2 (by simpa using h)
theorem tokens_word (done : List Token) (j : Json) (w rest : List Char) (e : ends rest) (some_ : w ≠ []) (all : w.all inWord) (h : word w = some j) :
    tokens done .between (w ++ rest) = tokens (.leaf j :: done) .between rest := by
  cases w with
  | nil => contradiction
  | cons c w =>
    simp only [List.all_cons, Bool.and_eq_true, inWord, Bool.not_eq_true', bne_iff_ne] at all
    simp only [List.cons_append, tokens, all.1.1, all.1.2, beq_iff_eq, Bool.false_eq_true, ite_false]
    exact tokens_seen done j rest e w [c] all.2 (by simpa using h)
theorem int_inWord (n : Int) : (toString n).toList.all inWord ∧ (toString n).toList ≠ [] := by
  have all (d : Nat) (h : d < 10) : inWord d.digitChar = true := by
    have all : ∀ d : Fin 10, inWord (hexDigit d.val) = true := by decide
    rw [digitChar_hex d h]; exact all ⟨d, h⟩
  have nat (n : Nat) : (Nat.toDigits 10 n).all inWord := by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      by_cases h : n < 10
      · simpa [Nat.toDigits_of_lt_base h] using all n h
      · rw [Nat.toDigits_of_base_le (by decide) (by omega), List.all_append, ih _ (by omega)]
        simpa using all (n % 10) (by omega)
  obtain ⟨c, l, same, _⟩ := toDigits_first n.natAbs
  rw [int_chars]
  split
  · simp [nat, show inWord '-' = true by decide]
  · exact ⟨nat _, by simp [same]⟩

theorem tokens_char (c : Char) (done : List Token) (seen rest : List Char) : tokens done (.text seen) (jsonChar c ++ rest) = tokens done (.text ((jsonChar c).reverse ++ seen)) rest := by
  unfold jsonChar
  split
  · have hex (n : Nat) := hexDigit_plain (n % 16) (Nat.mod_lt _ (by decide))
    have back (n : Nat) : hexDigit (n % 16) ≠ '\\' := by
      have all : ∀ k : Fin 16, hexDigit k ≠ '\\' := by decide
      exact all ⟨n % 16, Nat.mod_lt _ (by decide)⟩
    simp [tokens, hex, back, Nat.not_lt.mpr (hex _).2.2]
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    simp [tokens, h]
theorem tokens_text (s : String) (done : List Token) (rest : List Char) : tokens done .between ((jsonText s).toList ++ rest) = tokens (.leaf (.text s) :: done) .between rest := by
  have go (l : List Char) : ∀ seen, tokens done (.text seen) (l.flatMap jsonChar ++ '"' :: rest) = tokens done (.text ((l.flatMap jsonChar).reverse ++ seen)) ('"' :: rest) := by
    induction l with
    | nil => intro seen; rfl
    | cons c l ih => intro seen; rw [List.flatMap_cons, List.append_assoc, tokens_char, ih]; simp
  have := go s.toList []
  have read := textOf_jsonChars s
  simp only [jsonChars] at read
  simp only [jsonText, jsonChars, String.toList_append, String.toList_ofList, show "\"".toList = ['"'] by decide, List.cons_append, List.append_assoc]
  rw [tokens]
  simp only [show isSpace '"' = false by decide, show isSign '"' = false by decide, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  rw [List.nil_append, List.nil_append, this]
  simp [tokens, read]

mutual
/-- The tokens of a value, the first one first. -/
def parts : Json → List Token
  | .list [] => [.sign '[', .sign ']']
  | .list (j :: l) => .sign '[' :: (parts j ++ (partsMore l ++ [.sign ']']))
  | .object [] => [.sign '{', .sign '}']
  | .object ((name, j) :: l) => .sign '{' :: .leaf (.text name) :: .sign ':' :: (parts j ++ (partsMembers l ++ [.sign '}']))
  | j => [.leaf j]
def partsMore : List Json → List Token
  | [] => []
  | j :: l => .sign ',' :: (parts j ++ partsMore l)
def partsMembers : List (String × Json) → List Token
  | [] => []
  | (name, j) :: l => .sign ',' :: .leaf (.text name) :: .sign ':' :: (parts j ++ partsMembers l)
end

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
theorem ends_commas (l : List String) (c : Char) (h : isSign c = true) (rest : List Char) : ends (commas l ++ c :: rest) := by
  cases l with
  | nil => exact h
  | cons s l => show isSign ',' = true; decide

mutual
theorem tokens_line : (j : Json) → (room : Nat) → fits j room = true → ∀ done rest, ends rest → tokens done .between (j.line.toList ++ rest) = tokens ((parts j).reverse ++ done) .between rest
  | .null, _, _, done, rest, e => by
    simpa [Json.line, parts] using tokens_word done .null "null".toList rest e (by decide) (by decide) (by simp [word])
  | .bool b, _, _, done, rest, e => by
    cases b
    · simpa [Json.line, parts] using tokens_word done (.bool false) "false".toList rest e (by decide) (by decide) (by simp [word])
    · simpa [Json.line, parts] using tokens_word done (.bool true) "true".toList rest e (by decide) (by decide) (by simp [word])
  | .int n, _, h, done, rest, e => by
    have small : (toString n).toList.length ≤ longest := by simpa only [fits, decide_eq_true_eq] using h
    have := word_number n [] (.inl rfl) (by simpa only [List.append_nil] using small)
    simp only [List.append_nil, numberRest, sign_abs] at this
    simpa only [Json.line, parts, List.reverse_singleton, List.singleton_append] using tokens_word done (.int n) _ rest e (int_inWord n).2 (int_inWord n).1 this
  | .decimal n x, _, h, done, rest, e => by
    have chars : (toString n ++ "e" ++ toString x).toList = (toString n).toList ++ 'e' :: (toString x).toList := by
      simp only [String.toList_append, show "e".toList = ['e'] by decide, List.append_assoc, List.singleton_append]
    have small : (toString n ++ "e" ++ toString x).toList.length ≤ longest := by simpa only [fits, decide_eq_true_eq] using h
    rw [chars] at small
    have := word_number n _ (.inr ⟨_, rfl⟩) small
    simp only [numberRest_e, exponentOf_int, Option.map_some, sign_abs] at this
    simp only [Json.line, parts, List.reverse_singleton, List.singleton_append, chars]
    exact tokens_word done (.decimal n x) _ rest e (by simp) (by
      rw [List.all_append, List.all_cons, (int_inWord n).1, (int_inWord x).1]; decide) this
  | .text s, _, _, done, rest, _ => by simpa [Json.line, parts] using tokens_text s done rest
  | .list [], _, _, done, rest, _ => by
    simp only [Json.line, Json.lines, show ("[" ++ ",".intercalate [] ++ "]").toList = ['[', ']'] by simp, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_sign _ (by decide)]; simp [parts]
  | .list (j :: l), room, h, done, rest, _ => by
    simp only [fits, fitAll, Bool.and_eq_true] at h
    simp only [Json.line, Json.lines, String.toList_append, intercalate_commas, show "[".toList = ['['] by decide, show "]".toList = [']'] by decide,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_line j _ h.2.1 _ _ (ends_commas _ _ (by decide) _), tokens_lines l _ h.2.2 _ _ (by show isSign ']' = true; decide), tokens_sign _ (by decide)]
    simp [parts]
  | .object [], _, _, done, rest, _ => by
    simp only [Json.line, Json.members, show ("{" ++ ",".intercalate [] ++ "}").toList = ['{', '}'] by simp, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_sign _ (by decide)]; simp [parts]
  | .object ((name, j) :: l), room, h, done, rest, _ => by
    simp only [fits, fitMembers, Bool.and_eq_true] at h
    simp only [Json.line, Json.members, String.toList_append, intercalate_commas, show "{".toList = ['{'] by decide, show "}".toList = ['}'] by decide, show ":".toList = [':'] by decide,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_text, tokens_sign _ (by decide), tokens_line j _ h.2.1 _ _ (ends_commas _ _ (by decide) _),
      tokens_members l _ h.2.2 _ _ (by show isSign '}' = true; decide), tokens_sign _ (by decide)]
    simp [parts]
theorem tokens_lines : (l : List Json) → (room : Nat) → fitAll l room = true → ∀ done rest, ends rest →
    tokens done .between (commas (Json.lines l) ++ rest) = tokens ((partsMore l).reverse ++ done) .between rest
  | [], _, _, done, rest, _ => by simp [Json.lines, commas, partsMore]
  | j :: l, room, h, done, rest, e => by
    simp only [fitAll, Bool.and_eq_true] at h
    have next : ends (commas (Json.lines l) ++ rest) := by
      cases l with
      | nil => exact e
      | cons k l => show isSign ',' = true; decide
    have := tokens_lines l room h.2
    simp only [Json.lines, commas, List.flatMap_cons, List.cons_append, List.append_assoc] at this next ⊢
    rw [tokens_sign _ (by decide), tokens_line j room h.1 _ _ next, this _ _ e]
    simp [partsMore]
theorem tokens_members : (l : List (String × Json)) → (room : Nat) → fitMembers l room = true → ∀ done rest, ends rest →
    tokens done .between (commas (Json.members l) ++ rest) = tokens ((partsMembers l).reverse ++ done) .between rest
  | [], _, _, done, rest, _ => by simp [Json.members, commas, partsMembers]
  | (name, j) :: l, room, h, done, rest, e => by
    simp only [fitMembers, Bool.and_eq_true] at h
    have next : ends (commas (Json.members l) ++ rest) := by
      cases l with
      | nil => exact e
      | cons k l => show isSign ',' = true; decide
    have := tokens_members l room h.2
    simp only [Json.members, commas, List.flatMap_cons, List.cons_append, List.append_assoc, String.toList_append, show ":".toList = [':'] by decide, List.nil_append] at this next ⊢
    rw [tokens_sign _ (by decide), tokens_text, tokens_sign _ (by decide), tokens_line j room h.1 _ _ next, this _ _ e]
    simp [partsMembers]
end

mutual
theorem value_parts : (j : Json) → (room : Nat) → fits j room = true → ∀ first up rest, value (.value first) up room (parts j ++ rest) = value (.after j) up room rest
  | .null, _, _, _, _, _ | .bool _, _, _, _, _, _ | .int _, _, _, _, _, _ | .decimal _ _, _, _, _, _, _ | .text _, _, _, _, _, _ => by simp [parts, value]
  | .list _, 0, h, _, _, _ | .object _, 0, h, _, _, _ => by simp [fits] at h
  | .list [], room + 1, _, _, _, _ => by simp [parts, value]
  | .object [], room + 1, _, _, _, _ => by simp [parts, value]
  | .list (j :: l), room + 1, h, first, up, rest => by
    simp only [fits, fitAll, Bool.and_eq_true, Nat.add_sub_cancel] at h
    simp only [parts, List.cons_append, List.append_assoc, value, beq_self_eq_true, ite_true]
    rw [value_parts j room h.2.1, value_more l room h.2.2]; simp
  | .object ((name, j) :: l), room + 1, h, first, up, rest => by
    simp only [fits, fitMembers, Bool.and_eq_true, Nat.add_sub_cancel] at h
    simp only [parts, List.cons_append, List.append_assoc, value, beq_self_eq_true, ite_true, show ('{' == '[') = false by decide, Bool.false_eq_true, ite_false]
    rw [value_parts j room h.2.1, value_members l room h.2.2]; simp
theorem value_more : (l : List Json) → (room : Nat) → fitAll l room = true → ∀ j seen up rest,
    value (.after j) (.list seen :: up) room (partsMore l ++ (.sign ']' :: rest)) = value (.after (.list (seen.reverse ++ j :: l))) up (room + 1) rest
  | [], _, _, _, _, _, _ => by simp [partsMore, value]
  | k :: l, room, h, j, seen, up, rest => by
    simp only [fitAll, Bool.and_eq_true] at h
    simp only [partsMore, List.cons_append, List.append_assoc, value, beq_self_eq_true, ite_true]
    rw [value_parts k room h.1, value_more l room h.2]; simp
theorem value_members : (l : List (String × Json)) → (room : Nat) → fitMembers l room = true → ∀ j name seen up rest,
    value (.after j) (.object seen name :: up) room (partsMembers l ++ (.sign '}' :: rest)) = value (.after (.object (seen.reverse ++ (name, j) :: l))) up (room + 1) rest
  | [], _, _, _, _, _, _, _ => by simp [partsMembers, value]
  | (other, k) :: l, room, h, j, name, seen, up, rest => by
    simp only [fitMembers, Bool.and_eq_true] at h
    simp only [partsMembers, List.cons_append, List.append_assoc, value, beq_self_eq_true, ite_true]
    rw [value_parts k room h.1, value_members l room h.2]; simp
end

/-- **Whatever is written with `line` is read as the same again,** if it is not too deep and has no number that is too long. -/
theorem read_line (j : Json) (h : j.fits deepest = true) : read j.line = some j := by
  have one := tokens_line j deepest h [] [] trivial
  have two := value_parts j deepest h false [] []
  simp only [List.append_nil] at one two
  simp [read, one, tokens, two, value]
end Json

/-- The JSON that came as a body. `none`: see `Json.read`, or it is no UTF-8. -/
def jsonOf (body : ByteArray) : Option Json := (String.fromUTF8? body).bind Json.read

end Tsunagi.http
