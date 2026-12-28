module
public import Tsunagi.Data.Json
/-! Reads JSON (RFC 8259): first the characters as tokens, then the tokens as a value. Both go once over what came and keep what is open in a list, not on the stack, so that nobody can end the program with a long or deep text. -/

@[expose] public section
namespace Tsunagi.json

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
def numberRest (sign : Int) (n : Nat) : List Char → Option Value
  | [] => some (.int (sign * n))
  | '.' :: l => do
    let (_, after) ← digits l
    let (all, _) := digitsFrom n l
    let places : Int := l.length - after.length
    match after with
    | [] => some (.decimal (sign * all) (-places))
    | e :: l => if e == 'e' || e == 'E' then (exponentOf l).map fun x => .decimal (sign * all) (x - places) else none
  | e :: l => if e == 'e' || e == 'E' then (exponentOf l).map fun x => .decimal (sign * n) x else none
def unsigned (sign : Int) : List Char → Option Value
  -- No digit can follow a 0, and `numberRest` takes none.
  | '0' :: l => numberRest sign 0 l
  | l => (digits l).bind fun (n, rest) => numberRest sign n rest
/-- The most characters of a number. The time for a long one grows with the square of its length. -/
def longest : Nat := 1000
def word (l : List Char) : Option Value :=
  if l = ['n', 'u', 'l', 'l'] then some .null else if l = ['t', 'r', 'u', 'e'] then some (.bool true) else if l = ['f', 'a', 'l', 's', 'e'] then some (.bool false)
  else if l.length > longest then none
  else match l with
    | '-' :: l => unsigned (-1) l
    | l => unsigned 1 l

/-! ## Texts -/

def short : Char → Option Nat
  | '"' => some 34 | '\\' => some 92 | '/' => some 47 | 'b' => some 8 | 'f' => some 12 | 'n' => some 10 | 'r' => some 13 | 't' => some 9 | _ => none
/-- The numbers of the characters, the last one first. A character that was sent as two `\u` is still two numbers. -/
def units (done : List Nat) : List Char → Option (List Nat)
  | [] => some done
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    match hex.ofChar a, hex.ofChar b, hex.ofChar c, hex.ofChar d with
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
def textOf (l : List Char) : Option Value := ((units [] l).bind (joined [])).map fun l => .text (String.ofList l)

/-! ## Tokens -/

inductive Token
  /-- One of `[]{},:`. -/
  | sign (c : Char)
  /-- A value that has no others in it. -/
  | leaf (j : Value)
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
  | list (l : List Value)
  | object (l : List (String × Value)) (name : String)
/-- What must come next. `first`: it may also end here, since nothing came yet. -/
inductive Next
  | value (first : Bool)
  | name (first : Bool) (l : List (String × Value))
  | colon (l : List (String × Value)) (name : String)
  | after (j : Value)
/-- `room`: how many more can begin within each other. -/
def value : Next → List Begun → (room : Nat) → List Token → Option Value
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
def read (s : String) : Option Value := (tokens [] .between s.toList).bind fun l => value (.value false) [] deepest l.reverse

/-! ## To take it apart -/

/-- A member of an object, the first one if there are several of that name. -/
def Value.field (j : Value) (name : String) : Option Value := match j with | .object l => l.lookup name | _ => none
def Value.asText : Value → Option String | .text s => some s | _ => none
/-- Only what was written as a whole number, so neither `1.0` nor `1e3`. -/
def Value.asInt : Value → Option Int | .int n => some n | _ => none
def Value.asBool : Value → Option Bool | .bool b => some b | _ => none
def Value.asList : Value → Option (List Value) | .list l => some l | _ => none

/-! ## What was written is read as the same -/

mutual
/-- What `read` takes at this place: not deeper than `room`, and no number longer than `longest`. -/
def Value.fits : Value → (room : Nat) → Bool
  | .int n, _ => (toString n).toList.length ≤ longest
  | .decimal n e, _ => (toString n ++ "e" ++ toString e).toList.length ≤ longest
  | .list l, room => 0 < room && fitAll l (room - 1)
  | .object l, room => 0 < room && fitMembers l (room - 1)
  | _, _ => true
def Value.fitAll : List Value → Nat → Bool
  | [], _ => true
  | j :: l, room => fits j room && fitAll l room
def Value.fitMembers : List (String × Value) → Nat → Bool
  | [], _ => true
  | (_, j) :: l, room => fits j room && fitMembers l room
end
open Value (fits fitAll fitMembers)

theorem digitChar_hex (d : Nat) (h : d < 10) : d.digitChar = hex.char d := by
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
  have all : ∀ d : Fin 10, digitOf (hex.char d.val) = some d.val := by decide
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

theorem units_char (c : Char) (done : List Nat) (rest : List Char) : units done (quotedChar c ++ rest) = units (c.toNat :: done) rest := by
  unfold quotedChar
  split
  · rename_i h
    have small : c.toNat < 128 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ((rfl | rfl) | rfl) | h
      · decide
      · decide
      · decide
      · omega
    have all : ∀ n : Fin 128, hex.ofChar (hex.char (n.val / 16 % 16)) = some (n.val / 16) ∧ hex.ofChar (hex.char (n.val % 16)) = some (n.val % 16) := by decide
    have := all ⟨c.toNat, small⟩
    simp only [List.cons_append, List.nil_append, units, this, show hex.ofChar '0' = some 0 by decide]
    rw [show ((0 * 16 + 0) * 16 + c.toNat / 16) * 16 + c.toNat % 16 = c.toNat by omega]
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have : c ≠ '\\' := h.1.1.2
    simp [units, this]
theorem units_chars (l : List Char) : ∀ done, units done (l.flatMap quotedChar) = some ((l.map Char.toNat).reverse ++ done) := by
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
theorem textOf_quotedChars (s : String) : textOf (quotedChars s) = some (.text s) := by
  simp [textOf, quotedChars, units_chars, ← List.map_reverse, joined_chars]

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
theorem tokens_seen (done : List Token) (j : Value) (rest : List Char) (e : ends rest) (w : List Char) : ∀ seen, w.all inWord → word (seen.reverse ++ w) = some j →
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
theorem tokens_word (done : List Token) (j : Value) (w rest : List Char) (e : ends rest) (some_ : w ≠ []) (all : w.all inWord) (h : word w = some j) :
    tokens done .between (w ++ rest) = tokens (.leaf j :: done) .between rest := by
  cases w with
  | nil => contradiction
  | cons c w =>
    simp only [List.all_cons, Bool.and_eq_true, inWord, Bool.not_eq_true', bne_iff_ne] at all
    simp only [List.cons_append, tokens, all.1.1, all.1.2, beq_iff_eq, Bool.false_eq_true, ite_false]
    exact tokens_seen done j rest e w [c] all.2 (by simpa using h)
theorem int_inWord (n : Int) : (toString n).toList.all inWord ∧ (toString n).toList ≠ [] := by
  have all (d : Nat) (h : d < 10) : inWord d.digitChar = true := by
    have all : ∀ d : Fin 10, inWord (hex.char d.val) = true := by decide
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

theorem tokens_char (c : Char) (done : List Token) (seen rest : List Char) : tokens done (.text seen) (quotedChar c ++ rest) = tokens done (.text ((quotedChar c).reverse ++ seen)) rest := by
  unfold quotedChar
  split
  · have safe (n : Nat) := char_plain (n % 16) (Nat.mod_lt _ (by decide))
    have back (n : Nat) : hex.char (n % 16) ≠ '\\' := by
      have all : ∀ k : Fin 16, hex.char k ≠ '\\' := by decide
      exact all ⟨n % 16, Nat.mod_lt _ (by decide)⟩
    simp [tokens, safe, back, Nat.not_lt.mpr (safe _).2.2]
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    simp [tokens, h]
theorem tokens_text (s : String) (done : List Token) (rest : List Char) : tokens done .between ((quoted s).toList ++ rest) = tokens (.leaf (.text s) :: done) .between rest := by
  have go (l : List Char) : ∀ seen, tokens done (.text seen) (l.flatMap quotedChar ++ '"' :: rest) = tokens done (.text ((l.flatMap quotedChar).reverse ++ seen)) ('"' :: rest) := by
    induction l with
    | nil => intro seen; rfl
    | cons c l ih => intro seen; rw [List.flatMap_cons, List.append_assoc, tokens_char, ih]; simp
  have := go s.toList []
  have read := textOf_quotedChars s
  simp only [quotedChars] at read
  simp only [quoted, quotedChars, String.toList_append, String.toList_ofList, show "\"".toList = ['"'] by decide, List.cons_append, List.append_assoc]
  rw [tokens]
  simp only [show isSpace '"' = false by decide, show isSign '"' = false by decide, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  rw [List.nil_append, List.nil_append, this]
  simp [tokens, read]

mutual
/-- The tokens of a value, the first one first. -/
def parts : Value → List Token
  | .list [] => [.sign '[', .sign ']']
  | .list (j :: l) => .sign '[' :: (parts j ++ (partsMore l ++ [.sign ']']))
  | .object [] => [.sign '{', .sign '}']
  | .object ((name, j) :: l) => .sign '{' :: .leaf (.text name) :: .sign ':' :: (parts j ++ (partsMembers l ++ [.sign '}']))
  | j => [.leaf j]
def partsMore : List Value → List Token
  | [] => []
  | j :: l => .sign ',' :: (parts j ++ partsMore l)
def partsMembers : List (String × Value) → List Token
  | [] => []
  | (name, j) :: l => .sign ',' :: .leaf (.text name) :: .sign ':' :: (parts j ++ partsMembers l)
end

theorem ends_commas (l : List String) (c : Char) (h : isSign c = true) (rest : List Char) : ends (commas l ++ c :: rest) := by
  cases l with
  | nil => exact h
  | cons s l => show isSign ',' = true; decide

mutual
theorem tokens_line : (j : Value) → (room : Nat) → fits j room = true → ∀ done rest, ends rest → tokens done .between (j.line.toList ++ rest) = tokens ((parts j).reverse ++ done) .between rest
  | .null, _, _, done, rest, e => by
    simpa [Value.line, parts] using tokens_word done .null "null".toList rest e (by decide) (by decide) (by simp [word])
  | .bool b, _, _, done, rest, e => by
    cases b
    · simpa [Value.line, parts] using tokens_word done (.bool false) "false".toList rest e (by decide) (by decide) (by simp [word])
    · simpa [Value.line, parts] using tokens_word done (.bool true) "true".toList rest e (by decide) (by decide) (by simp [word])
  | .int n, _, h, done, rest, e => by
    have small : (toString n).toList.length ≤ longest := by simpa only [fits, decide_eq_true_eq] using h
    have := word_number n [] (.inl rfl) (by simpa only [List.append_nil] using small)
    simp only [List.append_nil, numberRest, sign_abs] at this
    simpa only [Value.line, parts, List.reverse_singleton, List.singleton_append] using tokens_word done (.int n) _ rest e (int_inWord n).2 (int_inWord n).1 this
  | .decimal n x, _, h, done, rest, e => by
    have chars : (toString n ++ "e" ++ toString x).toList = (toString n).toList ++ 'e' :: (toString x).toList := by
      simp only [String.toList_append, show "e".toList = ['e'] by decide, List.append_assoc, List.singleton_append]
    have small : (toString n ++ "e" ++ toString x).toList.length ≤ longest := by simpa only [fits, decide_eq_true_eq] using h
    rw [chars] at small
    have := word_number n _ (.inr ⟨_, rfl⟩) small
    simp only [numberRest_e, exponentOf_int, Option.map_some, sign_abs] at this
    simp only [Value.line, parts, List.reverse_singleton, List.singleton_append, chars]
    exact tokens_word done (.decimal n x) _ rest e (by simp) (by
      rw [List.all_append, List.all_cons, (int_inWord n).1, (int_inWord x).1]; decide) this
  | .text s, _, _, done, rest, _ => by simpa [Value.line, parts] using tokens_text s done rest
  | .list [], _, _, done, rest, _ => by
    simp only [Value.line, Value.lines, show ("[" ++ ",".intercalate [] ++ "]").toList = ['[', ']'] by simp, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_sign _ (by decide)]; simp [parts]
  | .list (j :: l), room, h, done, rest, _ => by
    simp only [fits, fitAll, Bool.and_eq_true] at h
    simp only [Value.line, Value.lines, String.toList_append, intercalate_commas, show "[".toList = ['['] by decide, show "]".toList = [']'] by decide,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_line j _ h.2.1 _ _ (ends_commas _ _ (by decide) _), tokens_lines l _ h.2.2 _ _ (by show isSign ']' = true; decide), tokens_sign _ (by decide)]
    simp [parts]
  | .object [], _, _, done, rest, _ => by
    simp only [Value.line, Value.members, show ("{" ++ ",".intercalate [] ++ "}").toList = ['{', '}'] by simp, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_sign _ (by decide)]; simp [parts]
  | .object ((name, j) :: l), room, h, done, rest, _ => by
    simp only [fits, fitMembers, Bool.and_eq_true] at h
    simp only [Value.line, Value.members, String.toList_append, intercalate_commas, show "{".toList = ['{'] by decide, show "}".toList = ['}'] by decide, show ":".toList = [':'] by decide,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [tokens_sign _ (by decide), tokens_text, tokens_sign _ (by decide), tokens_line j _ h.2.1 _ _ (ends_commas _ _ (by decide) _),
      tokens_members l _ h.2.2 _ _ (by show isSign '}' = true; decide), tokens_sign _ (by decide)]
    simp [parts]
theorem tokens_lines : (l : List Value) → (room : Nat) → fitAll l room = true → ∀ done rest, ends rest →
    tokens done .between (commas (Value.lines l) ++ rest) = tokens ((partsMore l).reverse ++ done) .between rest
  | [], _, _, done, rest, _ => by simp [Value.lines, commas, partsMore]
  | j :: l, room, h, done, rest, e => by
    simp only [fitAll, Bool.and_eq_true] at h
    have next : ends (commas (Value.lines l) ++ rest) := by
      cases l with
      | nil => exact e
      | cons k l => show isSign ',' = true; decide
    have := tokens_lines l room h.2
    simp only [Value.lines, commas, List.flatMap_cons, List.cons_append, List.append_assoc] at this next ⊢
    rw [tokens_sign _ (by decide), tokens_line j room h.1 _ _ next, this _ _ e]
    simp [partsMore]
theorem tokens_members : (l : List (String × Value)) → (room : Nat) → fitMembers l room = true → ∀ done rest, ends rest →
    tokens done .between (commas (Value.members l) ++ rest) = tokens ((partsMembers l).reverse ++ done) .between rest
  | [], _, _, done, rest, _ => by simp [Value.members, commas, partsMembers]
  | (name, j) :: l, room, h, done, rest, e => by
    simp only [fitMembers, Bool.and_eq_true] at h
    have next : ends (commas (Value.members l) ++ rest) := by
      cases l with
      | nil => exact e
      | cons k l => show isSign ',' = true; decide
    have := tokens_members l room h.2
    simp only [Value.members, commas, List.flatMap_cons, List.cons_append, List.append_assoc, String.toList_append, show ":".toList = [':'] by decide, List.nil_append] at this next ⊢
    rw [tokens_sign _ (by decide), tokens_text, tokens_sign _ (by decide), tokens_line j room h.1 _ _ next, this _ _ e]
    simp [partsMembers]
end

mutual
theorem value_parts : (j : Value) → (room : Nat) → fits j room = true → ∀ first up rest, value (.value first) up room (parts j ++ rest) = value (.after j) up room rest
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
theorem value_more : (l : List Value) → (room : Nat) → fitAll l room = true → ∀ j seen up rest,
    value (.after j) (.list seen :: up) room (partsMore l ++ (.sign ']' :: rest)) = value (.after (.list (seen.reverse ++ j :: l))) up (room + 1) rest
  | [], _, _, _, _, _, _ => by simp [partsMore, value]
  | k :: l, room, h, j, seen, up, rest => by
    simp only [fitAll, Bool.and_eq_true] at h
    simp only [partsMore, List.cons_append, List.append_assoc, value, beq_self_eq_true, ite_true]
    rw [value_parts k room h.1, value_more l room h.2]; simp
theorem value_members : (l : List (String × Value)) → (room : Nat) → fitMembers l room = true → ∀ j name seen up rest,
    value (.after j) (.object seen name :: up) room (partsMembers l ++ (.sign '}' :: rest)) = value (.after (.object (seen.reverse ++ (name, j) :: l))) up (room + 1) rest
  | [], _, _, _, _, _, _, _ => by simp [partsMembers, value]
  | (other, k) :: l, room, h, j, name, seen, up, rest => by
    simp only [fitMembers, Bool.and_eq_true] at h
    simp only [partsMembers, List.cons_append, List.append_assoc, value, beq_self_eq_true, ite_true]
    rw [value_parts k room h.1, value_members l room h.2]; simp
end

/-- **Whatever is written with `line` is read as the same again,** if it is not too deep and has no number that is too long. -/
theorem read_line (j : Value) (h : j.fits deepest = true) : read j.line = some j := by
  have one := tokens_line j deepest h [] [] trivial
  have two := value_parts j deepest h false [] []
  simp only [List.append_nil] at one two
  simp [read, one, tokens, two, value]

/-! ## The same, read faster

`read` says what is read, and all theorems are about it. It takes the text apart into a list of its characters. What runs goes over the bytes as they are and cuts out what it needs. `read_fast` shows that it is the same, and only for that reason the compiler takes it. -/

@[inline] def byteAt (s : String) (i : Nat) : UInt8 := if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0
/-- From `i` to `j`. Both always begin a character, which `cut_at` shows. -/
def cut (s : String) (i j : Nat) : String := if h : String.Pos.Raw.IsValid s ⟨i⟩ ∧ String.Pos.Raw.IsValid s ⟨j⟩ then s.extract ⟨⟨i⟩, h.1⟩ ⟨⟨j⟩, h.2⟩ else ""
/-- Where the `"` is that ends the text, and whether there is a `\` before it. -/
def endOfText (s : String) (i : Nat) (marked : Bool) : Option (Nat × Bool) :=
  if i < s.utf8ByteSize then
    let b := byteAt s i
    if b == 34 then some (i, marked) else if b == 92 then (if i + 1 < s.utf8ByteSize then endOfText s (i + 2) true else none)
    else if b < 32 then none else endOfText s (i + 1) marked
  else none
termination_by s.utf8ByteSize - i
def isSpaceByte (b : UInt8) : Bool := b == 32 || b == 10 || b == 13 || b == 9
def isSignByte (b : UInt8) : Bool := b == 91 || b == 93 || b == 123 || b == 125 || b == 44 || b == 58
def endOfWord (s : String) (i : Nat) : Nat :=
  if i < s.utf8ByteSize then if isSpaceByte (byteAt s i) || isSignByte (byteAt s i) then i else endOfWord s (i + 1) else i
termination_by s.utf8ByteSize - i

/-- 65536 if it is no hexadecimal digit, so that the sum shows it. -/
def nibble (b : UInt8) : Nat := if 48 ≤ b && b ≤ 57 then b.toNat - 48 else if 97 ≤ b && b ≤ 102 then b.toNat - 87 else if 65 ≤ b && b ≤ 70 then b.toNat - 55 else 65536
def hexAt (s : String) (i : Nat) : Nat := ((nibble (byteAt s i) * 16 + nibble (byteAt s (i + 1))) * 16 + nibble (byteAt s (i + 2))) * 16 + nibble (byteAt s (i + 3))
/-- As `short`, with 0 for none. -/
def shortByte (b : UInt8) : Nat := if b == 34 then 34 else if b == 92 then 92 else if b == 47 then 47 else if b == 98 then 8 else if b == 102 then 12 else if b == 110 then 10 else if b == 114 then 13 else if b == 116 then 9 else 0
/-- Where the next `\` is, or `j`. -/
def nextMark (s : String) (i j : Nat) : Nat := if i < j then if byteAt s i == 92 then i else nextMark s (i + 1) j else i
termination_by j - i
/-- The text from `i` to `j` after `out`, with its marks taken out. `high`: the first half of a pair that was just before, or 0. -/
def unmark (s : String) (i j : Nat) (out : String) (high : Nat) : Option String :=
  if i < j then
    if byteAt s i != 92 then
      if high = 0 then
        let k := nextMark s i j
        if i < k then unmark s k j (out ++ cut s i k) 0 else none
      else none
    else if i + 5 < j && byteAt s (i + 1) == 117 then
      let n := hexAt s (i + 2)
      if 65536 ≤ n then none
      else if high = 0 then
        if 0xdc00 ≤ n && n < 0xe000 then none else if 0xd800 ≤ n && n < 0xdc00 then unmark s (i + 6) j out n else unmark s (i + 6) j (out.push (Char.ofNat n)) 0
      else if 0xdc00 ≤ n && n < 0xe000 then unmark s (i + 6) j (out.push (Char.ofNat (0x10000 + (high - 0xd800) * 0x400 + (n - 0xdc00)))) 0 else none
    else if i + 1 < j then
      let n := shortByte (byteAt s (i + 1))
      if n = 0 then none else if high = 0 then unmark s (i + 2) j (out.push (Char.ofNat n)) 0 else none
    else none
  else if high = 0 then some out else none
termination_by j - i

def isDigitByte (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def endOfDigits (s : String) (i j : Nat) : Nat := if i < j then if isDigitByte (byteAt s i) then endOfDigits s (i + 1) j else i else i
termination_by j - i
/-- The number that the digits from `i` to `j` make after those of `n`. -/
def digitsAt (s : String) (i j n : Nat) : Nat := if i < j then digitsAt s (i + 1) j (10 * n + ((byteAt s i).toNat - 48)) else n
termination_by j - i
/-- Such as `12` and `0.50`, without the sign. All others are left to `word`. -/
def numberAt (s : String) (sign : Int) (i j : Nat) : Option Value :=
  let k := endOfDigits s i j
  if k = i || (byteAt s i == 48 && k != i + 1) then none
  else if k = j then some (.int (sign * digitsAt s i k 0))
  else if byteAt s k == 46 && k + 1 < j && endOfDigits s (k + 1) j = j then some (.decimal (sign * digitsAt s (k + 1) j (digitsAt s i k 0)) (-(j - (k + 1) : Nat)))
  else none
def wordAt (s : String) (i j : Nat) : Option Value :=
  match if j - i ≤ longest then (if byteAt s i == 45 then numberAt s (-1) (i + 1) j else numberAt s 1 i j) else none with
  | some v => some v
  | none => word (cut s i j).toList

def tokensAt (s : String) (i : Nat) (done : List Token) : Option (List Token) :=
  if i < s.utf8ByteSize then
    let b := byteAt s i
    if isSpaceByte b then tokensAt s (i + 1) done
    else if isSignByte b then tokensAt s (i + 1) (.sign (Char.ofNat b.toNat) :: done)
    else if b == 34 then match endOfText s (i + 1) false with
      | none => none
      | some (j, marked) =>
        if i < j then match if marked then unmark s (i + 1) j "" 0 else some (cut s (i + 1) j) with
          | some t => tokensAt s (j + 1) (.leaf (.text t) :: done)
          | none => none
        else none
    else
      let j := endOfWord s i
      if i < j then match wordAt s i j with
        | some v => tokensAt s j (.leaf v :: done)
        | none => none
      else none
  else some done
termination_by s.utf8ByteSize - i
def readFast (s : String) : Option Value := (tokensAt s 0 []).bind fun l => value (.value false) [] deepest l.reverse

/-! ### Bytes and characters -/

/-- From `i` on there are these bytes. -/
def At (s : String) (i : Nat) (l : List UInt8) : Prop := i ≤ s.utf8ByteSize ∧ s.toByteArray.data.toList.drop i = l
def bytesOf (l : List Char) : List UInt8 := l.flatMap String.utf8EncodeChar
theorem bytes_cons (c : Char) (l : List Char) : bytesOf (c :: l) = String.utf8EncodeChar c ++ bytesOf l := by simp [bytesOf]
theorem bytes_append (a b : List Char) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by simp [bytesOf]
theorem bytes_length (l : List Char) : l.length ≤ (bytesOf l).length := by
  induction l with
  | nil => simp
  | cons c l ih => rw [bytes_cons]; have := c.utf8Size_pos; simp only [List.length_append, List.length_cons, String.length_utf8EncodeChar]; omega
theorem At.size {s : String} {i : Nat} {l : List UInt8} (h : At s i l) : i + l.length = s.utf8ByteSize := by
  have := congrArg List.length h.2
  simp only [List.length_drop, Array.length_toList] at this
  have same : s.toByteArray.data.size = s.utf8ByteSize := rfl
  have := h.1; omega
theorem At.append {s : String} {i : Nat} {a b : List UInt8} (h : At s i (a ++ b)) : At s (i + a.length) b := by
  refine ⟨by have := h.size; simp only [List.length_append] at this; omega, ?_⟩
  rw [← List.drop_drop, h.2]; simp
theorem At.next {s : String} {i : Nat} {b : UInt8} {l : List UInt8} (h : At s i (b :: l)) : i < s.utf8ByteSize ∧ byteAt s i = b ∧ At s (i + 1) l := by
  have small : i < s.utf8ByteSize := by have := h.size; simp only [List.length_cons] at this; omega
  refine ⟨small, ?_, At.append (a := [b]) h⟩
  have := congrArg (·[0]?) h.2
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
  have there : i < s.toByteArray.data.toList.length := by simpa using small
  rw [List.getElem?_eq_getElem there] at this
  simp only [byteAt, small, dite_true]
  exact Option.some.inj this
theorem At.stop {s : String} {i : Nat} (h : At s i []) : ¬ i < s.utf8ByteSize := by have := h.size; simp at this; omega
theorem At.same {s : String} {i j : Nat} {a b : List UInt8} (h : At s i (a ++ b)) (g : At s j b) : j = i + a.length := by
  have := h.size; have := g.size; simp only [List.length_append] at *; omega

/-- A character is one byte, or all its bytes are 128 or more. -/
theorem narrow (c : Char) (h : c.toNat < 128) : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  have : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (by rw [UInt32.le_iff_toNat_le]; exact Nat.le_of_lt_succ h)
  rw [String.utf8EncodeChar_eq_singleton this]; congr 1
theorem wide (c : Char) (h : 128 ≤ c.toNat) : ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b := by
  have h : ¬ c.val.toNat ≤ 127 := by have : c.val.toNat = c.toNat := rfl; omega
  intro b m
  unfold String.utf8EncodeChar at m
  simp only [h, ite_false] at m
  rw [UInt8.le_iff_toNat_le]
  split at m
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp <;> omega
  · split at m <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    · rcases m with rfl | rfl | rfl <;> simp <;> omega
    · rcases m with rfl | rfl | rfl | rfl <;> simp <;> omega
/-- What is first, where a character stands: itself, or a byte of 128 or more with others of that kind. -/
theorem At.char {s : String} {i : Nat} {c : Char} {l : List UInt8} (h : At s i (String.utf8EncodeChar c ++ l)) : i < s.utf8ByteSize ∧
    (c.toNat < 128 ∧ byteAt s i = UInt8.ofNat c.toNat ∧ At s (i + 1) l ∨
     128 ≤ c.toNat ∧ 128 ≤ byteAt s i ∧ ∃ w, (∀ b ∈ w, 128 ≤ b) ∧ At s (i + 1) (w ++ l)) := by
  by_cases small : c.toNat < 128
  · rw [narrow c small] at h
    exact ⟨h.next.1, .inl ⟨small, h.next.2⟩⟩
  · have all := wide c (by omega)
    cases e : String.utf8EncodeChar c with
    | nil => have := String.length_utf8EncodeChar c; have := c.utf8Size_pos; simp [e] at *; omega
    | cons b w =>
      rw [e] at h all
      have := h.next
      exact ⟨this.1, .inr ⟨by omega, by rw [this.2.1]; exact all b (by simp), w, fun x m => all x (by simp [m]), this.2.2⟩⟩
theorem At.valid {s : String} {i : Nat} {l : List Char} (h : At s i (bytesOf l)) : String.Pos.Raw.IsValid s ⟨i⟩ := by
  rw [String.Pos.Raw.isValid_iff_isValidUTF8_extract_utf8ByteSize]
  refine ⟨h.1, ⟨l, ?_⟩⟩
  apply ByteArray.ext; apply Array.toList_inj.mp
  have := h.2
  have size : s.toByteArray.data.size = s.utf8ByteSize := rfl
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, this, List.utf8Encode]
  rw [List.take_of_length_le (by have := h.size; omega)]; rfl
theorem cut_at {s : String} {i j : Nat} {a b : List Char} (h : At s i (bytesOf (a ++ b))) (g : At s j (bytesOf b)) : cut s i j = String.ofList a := by
  have valid := And.intro h.valid g.valid
  rw [bytes_append] at h
  have len := h.same g
  unfold cut
  rw [dite_eq_left valid]
  apply String.toByteArray_inj.mp
  rw [String.toByteArray_extract, String.toByteArray_ofList]
  apply ByteArray.ext; apply Array.toList_inj.mp
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, h.2, List.utf8Encode]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; rfl

/-! ### Halves of pairs -/

theorem joined_append (t : List Nat) (h : ∀ n r, t = n :: r → ¬(0xd800 ≤ n ∧ n < 0xdc00)) (l : List Nat) : ∀ done, joined done (l ++ t) = (joined done l).bind fun r => joined r t := by
  intro done
  fun_induction joined done l with
  | case1 => simp
  | case2 done n low high rest pair ih => simp only [List.cons_append]; rw [joined.eq_def]; simp only [low, pair, ite_true]; exact ih
  | case3 done n low high rest pair => simp only [List.cons_append]; rw [joined.eq_def]; simp only [low, pair, ite_true]; simp
  | case4 done n low =>
    simp only [List.cons_append, List.nil_append]; rw [joined.eq_def]; simp only [low, ite_true]
    cases t with
    | nil => simp
    | cons m r => have := h m r rfl; simp [this]
  | case5 done n rest low high => simp only [List.cons_append]; rw [joined.eq_def]; simp [low, high]
  | case6 done n rest low high ih => simp only [List.cons_append]; rw [joined.eq_def]; simp only [low, high]; exact ih
/-- The first half with something else after it. -/
theorem joined_high (high n : Nat) (h : 0xd800 ≤ high ∧ high < 0xdc00) (other : ¬(0xdc00 ≤ n ∧ n < 0xe000)) (l : List Nat) : ∀ done, joined done (l ++ [n, high]) = none := by
  intro done
  have alone (done) : joined done [high] = none := by rw [joined.eq_def]; simp [h, show ¬ 0xdc00 ≤ high by omega]
  have two (done) : joined done [n, high] = none := by rw [joined.eq_def]; simp only [Bool.and_eq_true, decide_eq_true_eq, other, ite_false, alone]; simp
  fun_induction joined done l with
  | case1 => exact two _
  | case2 done n low high rest pair ih => simp only [List.cons_append]; rw [joined.eq_def]; simp only [low, pair, ite_true]; exact ih
  | case3 done n low high rest pair => simp only [List.cons_append]; rw [joined.eq_def]; simp only [low, pair, ite_true]; simp
  | case4 done m low =>
    simp only [List.cons_append, List.nil_append]; rw [joined.eq_def]; simp only [low, ite_true, alone]; simp
  | case5 done n rest low high => simp only [List.cons_append]; rw [joined.eq_def]; simp [low, high]
  | case6 done n rest low high ih => simp only [List.cons_append]; rw [joined.eq_def]; simp only [low, high]; exact ih
theorem units_done (l : List Char) (done : List Nat) : units done l = (units [] l).map (· ++ done) := by
  have go (l : List Char) (a : List Nat) : ∀ b, units (a ++ b) l = (units a l).map (· ++ b) := by
    fun_induction units a l <;> intro b <;> simp_all [units]
  simpa using go l [] done
/-- What `unmark` gives, said with `joined`. `l`: the numbers of what follows, the last one first. -/
def unmarked (out : String) (high : Nat) (l : List Nat) : Option String := (joined [] (l ++ if high = 0 then [] else [high])).map fun l => out ++ String.ofList l
theorem unmarked_step (out : String) (high n : Nat) (h : high = 0 ∨ 0xd800 ≤ high ∧ high < 0xdc00) (l : List Nat) : unmarked out high (l ++ [n]) =
    if high = 0 then
      if 0xdc00 ≤ n && n < 0xe000 then none else if 0xd800 ≤ n && n < 0xdc00 then unmarked out n l else unmarked (out.push (Char.ofNat n)) 0 l
    else if 0xdc00 ≤ n && n < 0xe000 then unmarked (out.push (Char.ofNat (0x10000 + (high - 0xd800) * 0x400 + (n - 0xdc00)))) 0 l else none := by
  unfold unmarked
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases zero : high = 0
  · subst zero
    simp only [ite_true, List.append_nil]
    split
    · rename_i low
      rw [joined_append [n] (by rintro _ _ ⟨⟩; omega)]
      have : ∀ r, joined r [n] = none := by intro r; rw [joined.eq_def]; simp [low]
      simp [this]
    · rename_i low
      split
      · rename_i first; simp [show n ≠ 0 by omega]
      · rename_i first
        rw [joined_append [n] (by rintro _ _ ⟨⟩; exact first)]
        have : ∀ r, joined r [n] = some (Char.ofNat n :: r) := by intro r; rw [joined.eq_def]; simp [low, first, joined]
        cases joined [] l <;> simp [this] <;> (apply String.toList_inj.mp; simp)
  · have h := h.resolve_left zero
    simp only [zero, ite_false, List.append_assoc, List.singleton_append]
    split
    · rename_i low
      rw [joined_append [n, high] (by rintro _ _ ⟨⟩; omega)]
      have : ∀ r, joined r [n, high] = some (Char.ofNat (0x10000 + (high - 0xd800) * 0x400 + (n - 0xdc00)) :: r) := by intro r; rw [joined.eq_def]; simp [low, h, joined]
      simp only [ite_true, List.append_nil]
      cases joined [] l <;> simp [this] <;> (apply String.toList_inj.mp; simp)
    · rename_i low; rw [joined_high high n h low]; rfl
theorem of_ascii {P : Char → UInt8 → Prop} (all : ∀ n : Fin 128, P (Char.ofNat n.val) (UInt8.ofNat n.val)) (c : Char) (h : c.toNat < 128) : P c (UInt8.ofNat c.toNat) := by
  simpa using all ⟨c.toNat, h⟩
theorem of_wide {P : UInt8 → Prop} (all : ∀ n : Fin 128, P (UInt8.ofNat (128 + n.val))) (b : UInt8) (h : 128 ≤ b) : P b := by
  rw [UInt8.le_iff_toNat_le] at h
  have h : 128 ≤ b.toNat := h
  have := all ⟨b.toNat - 128, by have := b.toNat_lt; omega⟩
  simpa [show 128 + (b.toNat - 128) = b.toNat by omega] using this
theorem wide_ne (c : Char) (h : 128 ≤ c.toNat) (d : Char) (small : d.toNat < 128) : c ≠ d := by rintro rfl; omega

theorem At.ascii {s : String} {i : Nat} {c : Char} {l : List Char} (h : At s i (bytesOf (c :: l))) (small : c.toNat < 128) : i < s.utf8ByteSize ∧ byteAt s i = UInt8.ofNat c.toNat ∧ At s (i + 1) (bytesOf l) := by
  rw [bytes_cons, narrow c small] at h; exact h.next

/-! ### Texts -/

theorem nibble_char (c : Char) (h : c.toNat < 128) : hex.ofChar c = some (nibble (UInt8.ofNat c.toNat)) ∧ nibble (UInt8.ofNat c.toNat) < 16 ∨ hex.ofChar c = none ∧ nibble (UInt8.ofNat c.toNat) = 65536 :=
  of_ascii (P := fun c b => hex.ofChar c = some (nibble b) ∧ nibble b < 16 ∨ hex.ofChar c = none ∧ nibble b = 65536) (by decide) c h
theorem nibble_wide (c : Char) (h : 128 ≤ c.toNat) : hex.ofChar c = none := by
  unfold hex.ofChar; simp [show ¬ c.toNat ≤ 57 by omega, show ¬ c.toNat ≤ 102 by omega, show ¬ c.toNat ≤ 70 by omega]
/-- One digit of four, or none. -/
theorem At.nibble {s : String} {i : Nat} {c : Char} {l : List UInt8} (h : At s i (String.utf8EncodeChar c ++ l)) :
    hex.ofChar c = some (nibble (byteAt s i)) ∧ nibble (byteAt s i) < 16 ∧ At s (i + 1) l ∨ hex.ofChar c = none ∧ nibble (byteAt s i) = 65536 := by
  rcases h.char.2 with ⟨small, same, next⟩ | ⟨large, b, _⟩
  · rw [same]; rcases nibble_char c small with h | h
    · exact .inl ⟨h.1, h.2, next⟩
    · exact .inr h
  · exact .inr ⟨nibble_wide c large, of_wide (P := fun b => json.nibble b = 65536) (by decide) _ b⟩
theorem units_u (done : List Nat) (l : List Char) (h : ∀ a b c d rest, l = a :: b :: c :: d :: rest → hex.ofChar a = none ∨ hex.ofChar b = none ∨ hex.ofChar c = none ∨ hex.ofChar d = none) :
    units done ('\\' :: 'u' :: l) = none := by
  match l with
  | a :: b :: c :: d :: rest =>
    rcases h a b c d rest rfl with h | h | h | h <;> simp only [units, h]
    · cases hex.ofChar a <;> rfl
    · cases hex.ofChar a <;> cases hex.ofChar b <;> rfl
    · cases hex.ofChar a <;> cases hex.ofChar b <;> cases hex.ofChar c <;> rfl
  | [] | [_] | [_, _] | [_, _, _] => simp [units, show short 'u' = none by decide]
theorem hex_at {s : String} {i : Nat} {l more : List Char} (h : At s i (bytesOf (l ++ more))) (long : i + 4 + (bytesOf more).length ≤ s.utf8ByteSize) :
    (∃ a b c d rest, l = a :: b :: c :: d :: rest ∧ At s (i + 4) (bytesOf (rest ++ more)) ∧ hexAt s i < 65536 ∧
      ∀ done, units done ('\\' :: 'u' :: l) = units (hexAt s i :: done) rest) ∨ 65536 ≤ hexAt s i ∧ ∀ done, units done ('\\' :: 'u' :: l) = none := by
  have enough {i : Nat} (h : At s i (bytesOf ([] ++ more))) (le : i + 1 + (bytesOf more).length ≤ s.utf8ByteSize) : False := by have := h.size; simp only [List.nil_append] at this; omega
  match l with
  | [] => exact (enough h (by omega)).elim
  | a :: l =>
    rw [List.cons_append, bytes_cons] at h
    rcases h.nibble with ⟨a1, a2, h⟩ | ⟨a1, a2⟩
    case inr => exact .inr ⟨by unfold hexAt; omega, fun _ => units_u _ _ (by rintro _ _ _ _ _ ⟨⟩; simp [a1])⟩
    match l with
    | [] => exact (enough h (by omega)).elim
    | b :: l =>
      rw [List.cons_append, bytes_cons] at h
      rcases h.nibble with ⟨b1, b2, h⟩ | ⟨b1, b2⟩
      case inr => exact .inr ⟨by unfold hexAt; omega, fun _ => units_u _ _ (by rintro _ _ _ _ _ ⟨⟩; simp [b1])⟩
      have h : At s (i + 2) (bytesOf (l ++ more)) := h
      match l with
      | [] => exact (enough h (by omega)).elim
      | c :: l =>
        rw [List.cons_append, bytes_cons] at h
        rcases h.nibble with ⟨c1, c2, h⟩ | ⟨c1, c2⟩
        case inr => exact .inr ⟨by unfold hexAt; omega, fun _ => units_u _ _ (by rintro _ _ _ _ _ ⟨⟩; simp [c1])⟩
        have h : At s (i + 3) (bytesOf (l ++ more)) := h
        match l with
        | [] => exact (enough h (by omega)).elim
        | d :: l =>
          rw [List.cons_append, bytes_cons] at h
          rcases h.nibble with ⟨d1, d2, h⟩ | ⟨d1, d2⟩
          case inr => exact .inr ⟨by unfold hexAt; omega, fun _ => units_u _ _ (by rintro _ _ _ _ _ ⟨⟩; simp [d1])⟩
          exact .inl ⟨a, b, c, d, l, rfl, h, by unfold hexAt; omega, fun _ => by simp only [units, a1, b1, c1, d1]; rfl⟩
theorem short_char (c : Char) (h : c.toNat < 128) : short c = if shortByte (UInt8.ofNat c.toNat) = 0 then none else some (shortByte (UInt8.ofNat c.toNat)) :=
  of_ascii (P := fun c b => short c = if shortByte b = 0 then none else some (shortByte b)) (by decide) c h
theorem short_wide (c : Char) (h : 128 ≤ c.toNat) : short c = none := by
  unfold short; split <;> first | rfl | exact absurd h (by decide)
theorem units_plain (c : Char) (h : c ≠ '\\') (done : List Nat) (l : List Char) : units done (c :: l) = units (c.toNat :: done) l := by simp [units, h]
theorem units_short (c : Char) (h : c ≠ 'u') (done : List Nat) (l : List Char) : units done ('\\' :: c :: l) = (short c).bind fun n => units (n :: done) l := by
  simp only [units, h, false_implies, implies_true]; cases short c <;> rfl

theorem next_mark (s : String) (j : Nat) (more : List Char) (g : At s j (bytesOf more)) (l : List Char) : ∀ i, At s i (bytesOf (l ++ more)) →
    ∃ a b, l = a ++ b ∧ At s (nextMark s i j) (bytesOf (b ++ more)) ∧ '\\' ∉ a ∧ (∀ c r, l = c :: r → c ≠ '\\' → a ≠ []) := by
  induction l with
  | nil =>
    intro i h
    have : i = j := by have := h.size; have := g.size; simp only [List.nil_append] at *; omega
    subst this
    rw [nextMark.eq_def]; exact ⟨[], [], rfl, by simpa using h, by simp, by simp⟩
  | cons c l ih =>
    intro i h
    have lt : i < j := by
      have := h.size; have := g.size; have := bytes_length (c :: l)
      rw [bytes_append, List.length_append] at *; simp only [List.length_cons] at *; omega
    have whole := h
    rw [List.cons_append, bytes_cons] at h
    rcases h.char.2 with ⟨small, same, next⟩ | ⟨large, b, w, all, next⟩
    · by_cases mark : c = '\\'
      · subst mark
        rw [nextMark.eq_def]; simp only [lt, ite_true, same]
        exact ⟨[], '\\' :: l, rfl, by simpa using whole, by simp, by rintro _ _ ⟨⟩ h; exact absurd rfl h⟩
      · have : (byteAt s i == 92) = false := by
          rw [same]; exact of_ascii (P := fun c b => c ≠ '\\' → (b == 92) = false) (by decide) c small mark
        rw [nextMark.eq_def]; simp only [lt, ite_true, this, Bool.false_eq_true, ite_false]
        obtain ⟨a, b, same, there, no, _⟩ := ih _ next
        exact ⟨c :: a, b, by rw [same]; rfl, there, by simp [no, Ne.symm mark], by simp⟩
    · have pass (w : List UInt8) : ∀ i, (∀ b ∈ w, 128 ≤ b) → At s i (w ++ bytesOf (l ++ more)) → nextMark s i j = nextMark s (i + w.length) j := by
        induction w with
        | nil => intro i _ _; rfl
        | cons x w ih =>
          intro i all h
          have n := h.next
          have : (byteAt s i == 92) = false := by rw [n.2.1]; exact of_wide (P := fun b => (b == 92) = false) (by decide) x (all x (by simp))
          have lt : i < j := by have := h.size; have := g.size; rw [bytes_append] at *; simp only [List.length_append, List.length_cons] at *; omega
          rw [nextMark.eq_def]; simp only [lt, ite_true, this, Bool.false_eq_true, ite_false]
          rw [ih _ (fun b m => all b (by simp [m])) n.2.2]; congr 1; simp only [List.length_cons]; omega
      have : (byteAt s i == 92) = false := of_wide (P := fun b => (b == 92) = false) (by decide) _ b
      rw [nextMark.eq_def]; simp only [lt, ite_true, this, Bool.false_eq_true, ite_false]
      rw [pass w _ all next]
      obtain ⟨a, b, same, there, no, _⟩ := ih _ next.append
      exact ⟨c :: a, b, by rw [same]; rfl, there, by simp [no, Ne.symm (wide_ne c large '\\' (by decide))], by simp⟩

theorem units_step (out : String) (high n : Nat) (l : List Char) : (units [n] l).bind (unmarked out high) = (units [] l).bind fun u => unmarked out high (u ++ [n]) := by
  rw [units_done]; cases units [] l <;> rfl
theorem bind_none' {α β : Type} (o : Option α) : (o.bind fun _ => (none : Option β)) = none := by cases o <;> rfl
theorem char_whole (c : Char) : ¬(0xdc00 ≤ c.toNat ∧ c.toNat < 0xe000) ∧ ¬(0xd800 ≤ c.toNat ∧ c.toNat < 0xdc00) := by
  have valid : c.toNat < 0xd800 ∨ 0xdfff < c.toNat ∧ c.toNat < 0x110000 := c.valid
  omega
theorem unmarked_plain (a : List Char) : ∀ (out : String) (l : List Char), '\\' ∉ a → (units [] (a ++ l)).bind (unmarked out 0) = (units [] l).bind (unmarked (out ++ String.ofList a) 0) := by
  induction a with
  | nil => intro out l _; simp
  | cons c a ih =>
    intro out l no
    simp only [List.mem_cons, not_or] at no
    rw [List.cons_append, units_plain c (Ne.symm no.1), units_step]
    simp only [unmarked_step out 0 c.toNat (.inl rfl), Bool.and_eq_true, decide_eq_true_eq, char_whole, ite_true, ite_false, Char.ofNat_toNat]
    rw [ih _ _ no.2, show out.push c ++ String.ofList a = out ++ String.ofList (c :: a) by apply String.toList_inj.mp; simp]
theorem unmark_eq (s : String) (j : Nat) (more : List Char) (g : At s j (bytesOf more)) (n : Nat) : ∀ (l : List Char), l.length ≤ n → ∀ i out high, high = 0 ∨ 0xd800 ≤ high ∧ high < 0xdc00 →
    At s i (bytesOf (l ++ more)) → unmark s i j out high = (units [] l).bind (unmarked out high) := by
  induction n with
  | zero =>
    intro l small i out high range h
    cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp small)
    exact nil i out high range h
  | succ n ih =>
    intro l small i out high range h
    match l with
    | [] => exact nil i out high range h
    | c :: l =>
      have total := h.size
      have ends := g.size
      have lt : i < j := by
        have := bytes_length (c :: l)
        rw [bytes_append, List.length_append] at total; simp only [List.length_cons] at *; omega
      rw [unmark.eq_def]; simp only [lt, ite_true]
      by_cases mark : c = '\\'
      · subst mark
        have ⟨_, same, next⟩ := At.ascii (l := l ++ more) h (by decide)
        rw [show byteAt s i = 92 from same]
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        match l with
        | [] =>
          have : j = i + 1 := by have := next.size; simp only [List.nil_append] at this; omega
          subst this
          simp [units]
        | c :: l =>
          have second := next
          rw [List.cons_append, bytes_cons] at second
          have inside : i + 1 < j := by
            have all := next.size; have := bytes_length (c :: l)
            rw [bytes_append, List.length_append] at all; simp only [List.length_cons] at *; omega
          by_cases u : c = 'u'
          · subst u
            have ⟨_, same, digits⟩ := At.ascii (l := l ++ more) next (by decide)
            have digits : At s (i + 2) (bytesOf (l ++ more)) := digits
            rw [show byteAt s (i + 1) = 117 from same]
            by_cases room : i + 5 < j
            · simp only [room, decide_true, beq_self_eq_true, Bool.and_self, ite_true]
              rcases hex_at digits (by omega) with ⟨_, _, _, _, rest, rfl, there, fits, value⟩ | ⟨bad, value⟩
              · have less : rest.length ≤ n := by simp only [List.length_cons] at small; omega
                have IH := fun out high range => ih rest less (i + 6) out high range there
                rw [value, units_step]
                simp only [unmarked_step out high _ range, show ¬ 65536 ≤ hexAt s (i + 2) by omega, ite_false]
                generalize hexAt s (i + 2) = x at *
                split
                · split
                  · exact (bind_none' _).symm
                  · split
                    · rename_i first; exact IH _ _ (.inr (by simpa using first))
                    · exact IH _ _ (.inl rfl)
                · split
                  · exact IH _ _ (.inl rfl)
                  · exact (bind_none' _).symm
              · simp only [bad, ite_true, value, Option.bind_none]
            · simp only [room, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, inside, ite_true, show shortByte 117 = 0 by decide]
              rw [units_u _ _ (by
                rintro a b c d rest rfl
                have all := digits.size; have := bytes_length (a :: b :: c :: d :: rest)
                rw [bytes_append, List.length_append] at all; simp only [List.length_cons] at *; omega)]
              rfl
          · have no : (byteAt s (i + 1) == 117) = false := by
              rcases second.char.2 with ⟨small, same, _⟩ | ⟨_, b, _⟩
              · rw [same]; exact of_ascii (P := fun c b => c ≠ 'u' → (b == 117) = false) (by decide) c small u
              · exact of_wide (P := fun b => (b == 117) = false) (by decide) _ b
            simp only [no, Bool.and_false, Bool.false_eq_true, ite_false, inside, ite_true, units_short c u]
            rcases second.char.2 with ⟨ascii, same, there⟩ | ⟨large, b, _⟩
            · rw [same, short_char c ascii]
              have below : shortByte (UInt8.ofNat c.toNat) < 128 := of_ascii (P := fun _ b => shortByte b < 128) (by decide) c ascii
              generalize shortByte (UInt8.ofNat c.toNat) = x at *
              split
              · rfl
              · simp only [Option.bind_some, units_step, unmarked_step out high x range, Bool.and_eq_true, decide_eq_true_eq, show ¬ 0xdc00 ≤ x by omega, show ¬ 0xd800 ≤ x by omega, false_and, ite_false]
                split
                · exact ih l (by simp only [List.length_cons] at small; omega) _ _ _ (.inl rfl) there
                · exact (bind_none' _).symm
            · rw [short_wide c large, of_wide (P := fun b => shortByte b = 0) (by decide) _ b]; rfl
      · have no : (byteAt s i != 92) = true := by
          rw [List.cons_append, bytes_cons] at h
          rcases h.char.2 with ⟨small, same, _⟩ | ⟨_, b, _⟩
          · rw [same]; exact of_ascii (P := fun c b => c ≠ '\\' → (b != 92) = true) (by decide) c small mark
          · exact of_wide (P := fun b => (b != 92) = true) (by decide) _ b
        simp only [no, ite_true]
        split
        · rename_i zero; subst zero
          obtain ⟨a, b, same, there, plain, some_⟩ := next_mark s j more g (c :: l) i h
          have some_ := some_ c l rfl mark
          rw [same] at h ⊢
          have pos : 0 < a.length := List.length_pos_iff.mpr some_
          have far : i < nextMark s i j := by
            have all := h.size; have := there.size; have := bytes_length a
            rw [List.append_assoc, bytes_append, List.length_append] at all; omega
          simp only [far, ite_true]
          rw [List.append_assoc] at h
          rw [cut_at h there, ih b (by have := congrArg List.length same; simp only [List.length_append, List.length_cons] at *; omega) _ _ _ (.inl rfl) there, unmarked_plain a out b plain]
        · rename_i zero
          rw [units_plain c mark, units_step]
          simp only [unmarked_step out high c.toNat range, zero, Bool.and_eq_true, decide_eq_true_eq, char_whole, ite_false]
          exact (bind_none' _).symm
where
  nil (i : Nat) (out : String) (high : Nat) (range : high = 0 ∨ 0xd800 ≤ high ∧ high < 0xdc00) (h : At s i (bytesOf ([] ++ more))) : unmark s i j out high = (units [] []).bind (unmarked out high) := by
    have : i = j := by have := h.size; have := g.size; simp only [List.nil_append] at *; omega
    subst this
    rw [unmark.eq_def]; simp only [Nat.lt_irrefl, ite_false, units, Option.bind_some, unmarked, List.nil_append]
    by_cases zero : high = 0
    · simp [zero, joined]
    · have := range.resolve_left zero
      simp only [zero, ite_false]; rw [joined.eq_def]; simp [this, show ¬ 0xdc00 ≤ high by omega]

/-- What `tokens` does where a text ends. -/
def closed (done : List Token) (l more : List Char) : Option (List Token) := match textOf l with | some j => tokens (.leaf j :: done) .between more | none => none
/-- What `endOfText` gives, said with `tokens`. -/
def TextEnd (s : String) (l seen : List Char) (marked : Bool) : Option (Nat × Bool) → Prop
  | none => ∀ done, tokens done (.text seen) l = none
  | some (j, m) => ∃ run more, l = run ++ '"' :: more ∧ At s j (bytesOf ('"' :: more)) ∧ (m = false → marked = false ∧ '\\' ∉ run) ∧ ∀ done, tokens done (.text seen) l = closed done (seen.reverse ++ run) more
theorem TextEnd.after {s : String} {l seen : List Char} {marked next : Bool} {r : Option (Nat × Bool)} (first : List Char) (go : ∀ done, tokens done (.text seen) (first ++ l) = tokens done (.text (first.reverse ++ seen)) l)
    (flag : next = false → marked = false ∧ '\\' ∉ first) (h : TextEnd s l (first.reverse ++ seen) next r) : TextEnd s (first ++ l) seen marked r := by
  match r with
  | none => intro done; rw [go]; exact h done
  | some (j, m) =>
    obtain ⟨run, more, rfl, there, plain, same⟩ := h
    refine ⟨first ++ run, more, by simp, there, fun e => ?_, fun done => by rw [go, same]; simp⟩
    have := plain e; have := flag this.1; simp_all
theorem text_pass (s : String) (m : Bool) (l : List UInt8) (w : List UInt8) : ∀ i, (∀ b ∈ w, 128 ≤ b) → At s i (w ++ l) → endOfText s i m = endOfText s (i + w.length) m := by
  induction w with
  | nil => intro i _ _; rfl
  | cons x w ih =>
    intro i all h
    have n := h.next
    have b := all x (by simp)
    rw [← n.2.1] at b
    have b := of_wide (P := fun b => (b == 34) = false ∧ (b == 92) = false ∧ ¬ b < 32) (by decide) _ b
    rw [endOfText.eq_def]; simp only [n.1, ite_true, b, Bool.false_eq_true, ite_false]
    rw [ih _ (fun b m => all b (by simp [m])) n.2.2]; congr 1; simp only [List.length_cons]; omega
theorem text_end (s : String) (n : Nat) : ∀ (l : List Char), l.length ≤ n → ∀ i seen m, At s i (bytesOf l) → TextEnd s l seen m (endOfText s i m) := by
  induction n with
  | zero =>
    intro l small i seen m h
    cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp small)
    rw [endOfText.eq_def]; simp only [h.stop, ite_false]; intro done; rfl
  | succ n ih =>
    intro l small i seen m h
    match l with
    | [] => rw [endOfText.eq_def]; simp only [h.stop, ite_false]; intro done; rfl
    | c :: l =>
      have less : l.length ≤ n := by simp only [List.length_cons] at small; omega
      have whole := h
      rw [bytes_cons] at h
      have ⟨inside, kind⟩ := h.char
      rw [endOfText.eq_def]; simp only [inside, ite_true]
      by_cases quote : c = '"'
      · subst quote
        rw [(whole.ascii (by decide)).2.1]
        exact ⟨[], l, rfl, whole, fun e => ⟨e, by simp⟩, fun done => by simp [tokens, closed]⟩
      by_cases mark : c = '\\'
      · subst mark
        have ⟨_, same, next⟩ := whole.ascii (by decide)
        rw [same]
        simp only [show (UInt8.ofNat '\\'.toNat == 34) = false by decide, show (UInt8.ofNat '\\'.toNat == 92) = true by decide, Bool.false_eq_true, ite_false, ite_true]
        match l with
        | [] => simp only [next.stop, ite_false]; intro done; simp [tokens]
        | d :: l =>
          have less : l.length ≤ n := by simp only [List.length_cons] at less; omega
          rw [bytes_cons] at next
          have ⟨inside, kind⟩ := next.char
          simp only [inside, ite_true]
          refine TextEnd.after (next := true) ['\\', d] (fun done => by simp [tokens]) (by simp) ?_
          rcases kind with ⟨_, _, there⟩ | ⟨_, _, w, all, there⟩
          · exact ih l less _ _ _ there
          · rw [show i + 2 = i + 1 + 1 from rfl, text_pass s true _ w _ all there]; exact ih l less _ _ _ there.append
      by_cases low : c.toNat < 32
      · have ⟨_, same, _⟩ := whole.ascii (by omega)
        have := of_ascii (P := fun c b => c.toNat < 32 → (b == 34) = false ∧ (b == 92) = false ∧ b < 32) (by decide) c (by omega) low
        rw [same]; simp only [this, Bool.false_eq_true, ite_false, ite_true]
        intro done; simp [tokens, quote, mark, low]
      refine TextEnd.after (next := m) [c] (fun done => by simp [tokens, quote, mark, low]) (fun e => ⟨e, by simp [Ne.symm mark]⟩) ?_
      rcases kind with ⟨ascii, same, there⟩ | ⟨_, b, w, all, there⟩
      · have := of_ascii (P := fun c b => c ≠ '"' → c ≠ '\\' → ¬ c.toNat < 32 → (b == 34) = false ∧ (b == 92) = false ∧ ¬ b < 32) (by decide) c ascii quote mark low
        rw [same]; simp only [this, Bool.false_eq_true, ite_false]
        exact ih l less _ _ _ there
      · have := of_wide (P := fun b => (b == 34) = false ∧ (b == 92) = false ∧ ¬ b < 32) (by decide) _ b
        simp only [this, Bool.false_eq_true, ite_false]
        rw [text_pass s m _ w _ all there]; exact ih l less _ _ _ there.append
theorem textOf_run (a : List Char) : textOf a = ((units [] a).bind (unmarked "" 0)).map .text := by
  unfold textOf unmarked
  cases units [] a with
  | none => rfl
  | some l => simp only [ite_true, List.append_nil, Option.bind_some]; cases joined [] l <;> simp
theorem textOf_plain (a : List Char) (h : '\\' ∉ a) : textOf a = some (.text (String.ofList a)) := by
  have := unmarked_plain a "" [] h
  rw [List.append_nil] at this
  rw [textOf_run, this]; simp [units, unmarked, joined]

/-! ### Words -/

theorem space_char (c : Char) (h : c.toNat < 128) : isSpaceByte (UInt8.ofNat c.toNat) = isSpace c ∧ isSignByte (UInt8.ofNat c.toNat) = isSign c :=
  of_ascii (P := fun c b => isSpaceByte b = isSpace c ∧ isSignByte b = isSign c) (by decide) c h
theorem space_wide (c : Char) (h : 128 ≤ c.toNat) : isSpace c = false ∧ isSign c = false := by
  have ne := wide_ne c h
  simp [isSpace, isSign, ne ' ' (by decide), ne '\n' (by decide), ne '\r' (by decide), ne '\t' (by decide), ne '[' (by decide), ne ']' (by decide), ne '{' (by decide), ne '}' (by decide), ne ',' (by decide), ne ':' (by decide)]
theorem space_byte (b : UInt8) (h : 128 ≤ b) : isSpaceByte b = false ∧ isSignByte b = false := of_wide (P := fun b => isSpaceByte b = false ∧ isSignByte b = false) (by decide) b h
theorem word_pass (s : String) (l : List UInt8) (w : List UInt8) : ∀ i, (∀ b ∈ w, 128 ≤ b) → At s i (w ++ l) → endOfWord s i = endOfWord s (i + w.length) := by
  induction w with
  | nil => intro i _ _; rfl
  | cons x w ih =>
    intro i all h
    have n := h.next
    have b := all x (by simp)
    rw [← n.2.1] at b
    rw [endOfWord.eq_def]; simp only [n.1, ite_true, space_byte _ b, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [ih _ (fun b m => all b (by simp [m])) n.2.2]; congr 1; simp only [List.length_cons]; omega
/-- What `tokens` does where a word ends. -/
def closedWord (done : List Token) (l more : List Char) : Option (List Token) := match word l with | some j => tokens (.leaf j :: done) .between more | none => none
theorem word_end (s : String) (l : List Char) : ∀ i, At s i (bytesOf l) →
    ∃ run more, l = run ++ more ∧ At s (endOfWord s i) (bytesOf more) ∧ (∀ c r, l = c :: r → isSpace c = false → isSign c = false → ∃ r, run = c :: r) ∧
      ∀ done seen, tokens done (.word seen) l = closedWord done (seen.reverse ++ run) more := by
  induction l with
  | nil =>
    intro i h
    rw [endOfWord.eq_def]; simp only [h.stop, ite_false]
    exact ⟨[], [], rfl, h, by simp, fun done seen => by simp only [tokens, closedWord, List.append_nil]; cases word seen.reverse <;> simp⟩
  | cons c l ih =>
    intro i h
    have whole := h
    rw [bytes_cons] at h
    have ⟨inside, kind⟩ := h.char
    by_cases stop : isSpace c = true ∨ isSign c = true
    · have small : c.toNat < 128 := by
        refine Nat.lt_of_not_le fun large => ?_
        have := space_wide c large; simp [this] at stop
      have ⟨_, same, _⟩ := whole.ascii small
      have b := space_char c small
      rw [endOfWord.eq_def]
      simp only [inside, ite_true, same, b, Bool.or_eq_true, stop]
      refine ⟨[], c :: l, rfl, whole, fun _ _ e x y => by cases e; simp [x, y] at stop, fun done seen => ?_⟩
      simp only [tokens, closedWord, List.append_nil, Bool.or_eq_true, stop, ite_true]
      cases word seen.reverse with
      | none => rfl
      | some j =>
        by_cases sign : isSign c = true
        · simp [sign, sign_no_space c sign]
        · simp [sign, stop.resolve_right sign]
    · simp only [not_or, Bool.not_eq_true] at stop
      have next : ∃ k, At s k (bytesOf l) ∧ endOfWord s i = endOfWord s k := by
        rcases kind with ⟨small, same, there⟩ | ⟨_, b, w, all, there⟩
        · refine ⟨_, there, ?_⟩
          rw [endOfWord.eq_def]; simp only [inside, ite_true, same, space_char c small, stop, Bool.or_self, Bool.false_eq_true, ite_false]
        · refine ⟨_, there.append, ?_⟩
          rw [endOfWord.eq_def]; simp only [inside, ite_true, space_byte _ b, Bool.or_self, Bool.false_eq_true, ite_false]
          exact word_pass s _ w _ all there
      obtain ⟨k, there, same⟩ := next
      obtain ⟨run, more, split, last, _, go⟩ := ih k there
      refine ⟨c :: run, more, by rw [split]; rfl, by rw [same]; exact last, fun _ _ e _ _ => by cases e; exact ⟨run, rfl⟩, fun done seen => ?_⟩
      simp only [tokens, stop, Bool.or_self, Bool.false_eq_true, ite_false, go]; simp

theorem digit_char (c : Char) (h : c.toNat < 128) : digitOf c = if isDigitByte (UInt8.ofNat c.toNat) then some ((UInt8.ofNat c.toNat).toNat - 48) else none :=
  of_ascii (P := fun c b => digitOf c = if isDigitByte b then some (b.toNat - 48) else none) (by decide) c h
theorem end_of_digits (s : String) (j : Nat) (more : List Char) (g : At s j (bytesOf more)) (l : List Char) : ∀ i, At s i (bytesOf (l ++ more)) →
    ∃ a b, l = a ++ b ∧ endOfDigits s i j = i + a.length ∧ At s (i + a.length) (bytesOf (b ++ more)) ∧ (∀ c ∈ a, (digitOf c).isSome) ∧
      ∀ n t, digitsFrom n (a ++ t) = digitsFrom (digitsAt s i (i + a.length) n) t := by
  induction l with
  | nil =>
    intro i h
    have : i = j := by have := h.size; have := g.size; simp only [List.nil_append] at *; omega
    subst this
    refine ⟨[], [], rfl, ?_, h, by simp, fun n t => ?_⟩
    · rw [endOfDigits.eq_def]; simp
    · rw [digitsAt.eq_def]; simp
  | cons c l ih =>
    intro i h
    have lt : i < j := by
      have all := h.size; have := g.size; have := bytes_length (c :: l)
      rw [bytes_append, List.length_append] at all; simp only [List.length_cons] at *; omega
    have whole : At s i (bytesOf (c :: (l ++ more))) := h
    have split := h
    rw [List.cons_append, bytes_cons] at split
    by_cases digit : isDigitByte (byteAt s i) = true
    · rcases split.char.2 with ⟨small, same, there⟩ | ⟨_, b, _⟩
      · obtain ⟨a, b, split, last, at_, all, go⟩ := ih _ there
        have value := digit_char c small
        rw [← same] at value; simp only [digit, ite_true] at value
        refine ⟨c :: a, b, by rw [split]; rfl, ?_, ?_, ?_, fun n t => ?_⟩
        · rw [endOfDigits.eq_def]; simp only [lt, digit, ite_true, last, List.length_cons]; omega
        · rw [show i + (c :: a).length = i + 1 + a.length by simp only [List.length_cons]; omega]; exact at_
        · intro d m; rcases List.mem_cons.mp m with rfl | m
          · simp [value]
          · exact all d m
        · rw [digitsAt.eq_def]; simp only [List.cons_append, digitsFrom, value, go, List.length_cons, show i < i + (a.length + 1) by omega, ite_true]
          rw [show i + (a.length + 1) = i + 1 + a.length by omega]
      · have := of_wide (P := fun b => isDigitByte b = false) (by decide) _ b
        rw [this] at digit; contradiction
    · refine ⟨[], c :: l, rfl, ?_, h, by simp, fun n t => ?_⟩
      · rw [endOfDigits.eq_def]; simp [lt, digit]
      · rw [digitsAt.eq_def]; simp
theorem number_at {s : String} {i j : Nat} {l more : List Char} (h : At s i (bytesOf (l ++ more))) (g : At s j (bytesOf more)) (sign : Int) (v : Value) (r : numberAt s sign i j = some v) :
    unsigned sign l = some v ∧ ∃ c t, l = c :: t ∧ (digitOf c).isSome := by
  obtain ⟨a, b, rfl, last, there, all, go⟩ := end_of_digits s j more g l i h
  simp only [numberAt, last] at r
  match a with
  | [] => simp at r
  | c :: a =>
    refine ⟨?_, c, a ++ b, rfl, all c (by simp)⟩
    obtain ⟨d, digit⟩ := Option.isSome_iff_exists.mp (all c (by simp))
    have small : c.toNat < 128 := by unfold digitOf at digit; split at digit <;> simp_all; omega
    have same := (At.ascii (l := a ++ b ++ more) h small).2.1
    split at r
    · contradiction
    rename_i first
    have begin_ (stop : ∀ n, digitsFrom n b = (n, b)) : unsigned sign (c :: a ++ b) = numberRest sign (digitsAt s i (i + (c :: a).length) 0) b := by
      have go := go 0 b
      rw [stop] at go
      by_cases zero : c = '0'
      · subst zero
        have : a = [] := by
          rw [same] at first
          simp only [show (UInt8.ofNat '0'.toNat == 48) = true by decide, Bool.true_and, List.length_cons, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at first
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst this
        simp only [List.cons_append, List.nil_append, digitsFrom, show digitOf '0' = some 0 by decide, stop, Prod.mk.injEq, and_true] at go
        rw [← go]; rfl
      · have : unsigned sign (c :: a ++ b) = (digits (c :: a ++ b)).bind fun (n, rest) => numberRest sign n rest := by
          unfold unsigned; split
          · rename_i e; exact absurd (List.cons.inj e).1 zero
          · rfl
        simp only [List.cons_append, digitsFrom, digit, Nat.mul_zero, Nat.zero_add] at go
        rw [this]; simp [digits, digit, go]
    have size := there.size
    have ends := g.size
    have len := bytes_length b
    split at r
    · rename_i whole
      have : b = [] := by
        rw [bytes_append, List.length_append] at size
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rw [begin_ (fun _ => rfl), ← r]; rfl
    rename_i whole
    split at r
    case isFalse => contradiction
    rename_i point
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at point
    match b with
    | [] => simp only [List.nil_append] at size; omega
    | e :: t =>
      have point_ : e = '.' := by
        have split := there
        rw [List.cons_append, bytes_cons] at split
        rcases split.char.2 with ⟨small, same, _⟩ | ⟨_, b, _⟩
        · rw [point.1.1] at same
          exact of_ascii (P := fun c b => 46 = b → c = '.') (by decide) e small same
        · rw [point.1.1] at b; exact absurd b (by decide)
      subst point_
      have after := (At.ascii (l := t ++ more) there (by decide)).2.2
      obtain ⟨x, y, rfl, last, there, all, go⟩ := end_of_digits s j more g t _ after
      have : y = [] := by
        have size := there.size; have := bytes_length y
        rw [bytes_append, List.length_append] at size
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rw [begin_ (fun n => by simp [digitsFrom, show digitOf '.' = none by decide]), ← r]
      match x with
      | [] => simp only [List.length_nil] at last; omega
      | d :: x =>
        obtain ⟨m, digit⟩ := Option.isSome_iff_exists.mp (all d (by simp))
        have whole := go (digitsAt s i (i + (c :: a).length) 0) []
        have rest : ∃ y, digitsFrom m x = (y, []) := by
          have := go 0 []
          simp only [List.append_nil, digitsFrom, digit, Nat.mul_zero, Nat.zero_add] at this
          exact ⟨_, this⟩
        obtain ⟨y, rest⟩ := rest
        have places : j - (i + (c :: a).length + 1) = (d :: x).length := by omega
        rw [show i + (c :: a).length + 1 + (d :: x).length = j by omega, List.append_nil, digitsFrom.eq_1] at whole
        simp only [List.append_nil, numberRest, digits, digit, Option.map_some, rest, whole, Option.bind_eq_bind, Option.bind_some, places, List.length_nil]
        simp
theorem word_at {s : String} {i j : Nat} {l more : List Char} (h : At s i (bytesOf (l ++ more))) (g : At s j (bytesOf more)) (some_ : l ≠ []) : wordAt s i j = word l := by
  have slow : word (cut s i j).toList = word l := by rw [cut_at h g, String.toList_ofList]
  unfold wordAt
  split
  case h_2 => exact slow
  rename_i v found
  split at found
  case isFalse => contradiction
  rename_i short
  have length : ¬ l.length > longest := by
    have := h.size; have := g.size; have len := bytes_length l
    rw [bytes_append, List.length_append] at *; omega
  have no (c d : Char) (t u : List Char) (digit : (digitOf c).isSome) (e : digitOf d = none) : c :: t ≠ d :: u := by rintro ⟨⟩; simp [e] at digit
  have n : digitOf 'n' = none := by decide
  have t : digitOf 't' = none := by decide
  have f : digitOf 'f' = none := by decide
  have m : digitOf '-' = none := by decide
  match l with
  | [] => contradiction
  | c :: l =>
    by_cases minus : c = '-'
    · subst minus
      have ⟨_, same, next⟩ := At.ascii (l := l ++ more) h (by decide)
      rw [same] at found
      simp only [show (UInt8.ofNat '-'.toNat == 45) = true by decide, ite_true] at found
      have := (number_at next g _ v found).1
      simp only [word, length, ite_false, List.cons.injEq, show ('-' = 'n') = False by decide, show ('-' = 't') = False by decide, show ('-' = 'f') = False by decide, false_and, this]
    · have : (byteAt s i == 45) = false := by
        have split := h
        rw [List.cons_append, bytes_cons] at split
        rcases split.char.2 with ⟨small, same, _⟩ | ⟨_, b, _⟩
        · rw [same]; exact of_ascii (P := fun c b => c ≠ '-' → (b == 45) = false) (by decide) c small minus
        · exact of_wide (P := fun b => (b == 45) = false) (by decide) _ b
      simp only [this, Bool.false_eq_true, ite_false] at found
      obtain ⟨value, _, _, e, digit⟩ := number_at h g _ v found
      cases e
      simp only [word, length, ite_false, no _ _ _ _ digit n, no _ _ _ _ digit t, no _ _ _ _ digit f]
      split
      · rename_i e; exact absurd (List.cons.inj e).1 minus
      · exact value.symm

/-! ### All of it -/

theorem tokens_at (s : String) (n : Nat) : ∀ (l : List Char), l.length ≤ n → ∀ i done, At s i (bytesOf l) → tokensAt s i done = tokens done .between l := by
  induction n with
  | zero =>
    intro l small i done h
    cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp small)
    rw [tokensAt.eq_def]; simp [h.stop, tokens]
  | succ n ih =>
    intro l small i done h
    match l with
    | [] => rw [tokensAt.eq_def]; simp [h.stop, tokens]
    | c :: l =>
      have less : l.length ≤ n := by simp only [List.length_cons] at small; omega
      have split := h
      rw [bytes_cons] at split
      have ⟨inside, kind⟩ := split.char
      have b : isSpaceByte (byteAt s i) = isSpace c ∧ isSignByte (byteAt s i) = isSign c ∧ (byteAt s i == 34) = (c == '"') := by
        rcases kind with ⟨small, same, _⟩ | ⟨large, b, _⟩
        · rw [same]; exact ⟨(space_char c small).1, (space_char c small).2, of_ascii (P := fun c b => (b == 34) = (c == '"')) (by decide) c small⟩
        · rw [(space_wide c large).1, (space_wide c large).2, beq_eq_false_iff_ne.mpr (wide_ne c large '"' (by decide))]
          exact ⟨(space_byte _ b).1, (space_byte _ b).2, of_wide (P := fun b => (b == 34) = false) (by decide) _ b⟩
      have ascii (x : isSpace c = true ∨ isSign c = true) : c.toNat < 128 := by
        refine Nat.lt_of_not_le fun large => ?_
        have := space_wide c large; simp [this] at x
      rw [tokensAt.eq_def]; simp only [inside, ite_true, b]
      by_cases space : isSpace c = true
      · simp only [space, ite_true, tokens]
        exact ih l less _ _ (h.ascii (ascii (.inl space))).2.2
      by_cases sign : isSign c = true
      · have ⟨_, same, next⟩ := h.ascii (ascii (.inr sign))
        have back : Char.ofNat (byteAt s i).toNat = c := by
          rw [same]; exact of_ascii (P := fun c b => Char.ofNat b.toNat = c) (by decide) c (ascii (.inr sign))
        simp only [space, sign, ite_true, tokens, back, Bool.false_eq_true, ite_false]
        exact ih l less _ _ next
      by_cases quote : c = '"'
      · subst quote
        have next := (h.ascii (by decide)).2.2
        have found := text_end s _ l (Nat.le_refl _) _ [] false next
        simp only [show isSpace '"' = false by decide, show isSign '"' = false by decide, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, tokens]
        cases e : endOfText s (i + 1) false with
        | none => rw [e] at found; exact (found done).symm
        | some r =>
          obtain ⟨j, marked⟩ := r
          rw [e] at found
          obtain ⟨run, more, rfl, there, plain, go⟩ := found
          have lt : i < j := by
            have all := next.size; have := there.size
            rw [bytes_append, List.length_append] at all; omega
          have rest := (there.ascii (by decide)).2.2
          have less : more.length ≤ n := by simp only [List.length_append, List.length_cons] at less; omega
          simp only [lt, ite_true, go, closed, List.reverse_nil, List.nil_append]
          cases marked with
          | false =>
            simp only [Bool.false_eq_true, ite_false, cut_at next there, textOf_plain run (plain rfl).2]
            exact ih more less _ _ rest
          | true =>
            simp only [ite_true, unmark_eq s j _ there _ run (Nat.le_refl _) _ _ 0 (.inl rfl) next, textOf_run]
            cases (units [] run).bind (unmarked "" 0) with
            | none => rfl
            | some t => exact ih more less _ _ rest
      · obtain ⟨run, more, e, there, first, go⟩ := word_end s (c :: l) i h
        obtain ⟨run, rfl⟩ := first c l rfl (by simpa using space) (by simpa using sign)
        have lt : i < endOfWord s i := by
          have all := h.size; have := there.size; have := bytes_length (c :: run)
          rw [e, bytes_append, List.length_append] at all; simp only [List.length_cons] at *; omega
        have as_word : tokens done .between (c :: l) = tokens done (.word []) (c :: l) := by simp [tokens, space, sign, quote]
        have value : wordAt s i (endOfWord s i) = word (c :: run) := word_at (by rw [← e]; exact h) there (by simp)
        have less : more.length ≤ n := by have := congrArg List.length e; simp only [List.cons_append, List.length_cons, List.length_append] at *; omega
        simp only [space, sign, beq_eq_false_iff_ne.mpr quote, Bool.false_eq_true, ite_false, lt, ite_true, value, as_word, go, closedWord, List.reverse_nil, List.nil_append]
        cases word (c :: run) with
        | none => rfl
        | some v => exact ih more less _ _ there
/-- **What runs reads what `read` says.** -/
@[csimp] theorem read_fast : @read = @readFast := by
  funext s
  have start : At s 0 (bytesOf s.toList) := by
    refine ⟨Nat.zero_le _, ?_⟩
    rw [List.drop_zero, ← String.utf8Encode_toList]; simp [List.utf8Encode, bytesOf]
  rw [readFast, tokens_at s _ _ (Nat.le_refl _) 0 [] start]; rfl

/-- The JSON that `b` holds, such as the body of a request. `none`: see `read`, or it is no UTF-8. -/
def readBytes (b : ByteArray) : Option Value := (String.fromUTF8? b).bind read

end Tsunagi.json
