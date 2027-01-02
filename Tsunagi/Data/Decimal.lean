module
public import Tsunagi.Data.ReadJson
/-! Numbers with a point that are exact, for money and all else where `0.1 + 0.2` must be `0.3`. Nothing is rounded but where one says so, and then one also
says how. That it calculates rightly is proved here. -/

@[expose] public section
namespace Tsunagi

/-- `digits / 10 ^ scale`: `12.50` is `⟨1250, 2⟩`, and can be written as `12.50`. It keeps the zeros at its end, but `12.5 == 12.50`. -/
structure Decimal where
  digits : Int
  /-- How many digits stand behind the point. -/
  scale : Nat := 0
  deriving Repr, Inhabited
/-- What becomes of a number that lies between two others. -/
inductive Rounding
  /-- To the nearest, and from the middle away from zero, as one learns it at school and as PostgreSQL does it with a `numeric`. -/
  | halfUp
  /-- To the nearest, and from the middle to the one that is even. So many of them do not add up to too much. -/
  | halfEven
  /-- Towards zero: what is too much is cut off. -/
  | down
  /-- Away from zero. -/
  | up
  /-- To the smaller one, also below zero. -/
  | floor
  /-- To the larger one, also below zero. -/
  | ceiling
  deriving Repr, DecidableEq, Inhabited
namespace Decimal

instance (n : Nat) : OfNat Decimal n := ⟨⟨n, 0⟩⟩
instance : OfScientific Decimal := ⟨fun digits below exponent => if below then ⟨digits, exponent⟩ else ⟨digits * 10 ^ exponent, 0⟩⟩
instance : Coe Int Decimal := ⟨fun n => ⟨n, 0⟩⟩
instance : Coe Nat Decimal := ⟨fun n => ⟨n, 0⟩⟩

/-- The digits, if there are `n` of them behind the point. That must not be less than there are. -/
def at_ (d : Decimal) (n : Nat) : Int := d.digits * 10 ^ (n - d.scale)
instance : Add Decimal := ⟨fun a b => let n := max a.scale b.scale; ⟨a.at_ n + b.at_ n, n⟩⟩
instance : Zero Decimal := ⟨0⟩
instance : Neg Decimal := ⟨fun a => ⟨-a.digits, a.scale⟩⟩
instance : Sub Decimal := ⟨fun a b => let n := max a.scale b.scale; ⟨a.at_ n - b.at_ n, n⟩⟩
instance : Mul Decimal := ⟨fun a b => ⟨a.digits * b.digits, a.scale + b.scale⟩⟩
/-- `==`, `<` and `≤` compare the numbers and not how they are written. -/
def compare (a b : Decimal) : Ordering := let n := max a.scale b.scale; Ord.compare (a.at_ n) (b.at_ n)
instance : Ord Decimal := ⟨compare⟩
instance : BEq Decimal := ⟨fun a b => let n := max a.scale b.scale; a.at_ n == b.at_ n⟩
instance : LT Decimal := ⟨fun a b => a.at_ (max a.scale b.scale) < b.at_ (max a.scale b.scale)⟩
instance : LE Decimal := ⟨fun a b => a.at_ (max a.scale b.scale) ≤ b.at_ (max a.scale b.scale)⟩
instance (a b : Decimal) : Decidable (a < b) := inferInstanceAs (Decidable (_ < (_ : Int)))
instance (a b : Decimal) : Decidable (a ≤ b) := inferInstanceAs (Decidable (_ ≤ (_ : Int)))
instance : Max Decimal := maxOfLe
instance : Min Decimal := minOfLe
/-- Without its sign. -/
def abs (d : Decimal) : Decimal := ⟨d.digits.natAbs, d.scale⟩

/-! ### That it calculates rightly -/

/-- The number that it stands for. -/
def rat (d : Decimal) : Rat := d.digits / 10 ^ d.scale
theorem ten (n : Nat) : (0 : Rat) < 10 ^ n := Rat.pow_pos (by decide)
theorem ten_add (a b : Nat) : (10 : Rat) ^ (a + b) = 10 ^ a * 10 ^ b := by
  induction b with
  | zero => simp
  | succ b h => rw [← Nat.add_assoc, Rat.pow_succ, h, Rat.pow_succ, Rat.mul_assoc]
theorem at_rat (d : Decimal) (n : Nat) (h : d.scale ≤ n) : (d.at_ n : Rat) = d.rat * 10 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := ten d.scale
  simp only [at_, rat, Nat.add_sub_cancel_left, ten_add, Rat.intCast_mul, Rat.intCast_pow]
  grind
theorem add_rat (a b : Decimal) : (a + b).rat = a.rat + b.rat := by
  have ha := at_rat a (max a.scale b.scale) (by omega); have hb := at_rat b (max a.scale b.scale) (by omega)
  show ((a.at_ (max a.scale b.scale) + b.at_ (max a.scale b.scale) : Int) : Rat) / 10 ^ max a.scale b.scale = _
  rw [Rat.intCast_add, ha, hb, ← Rat.add_mul, Rat.mul_div_cancel (Rat.ne_of_gt (ten _))]
theorem sub_rat (a b : Decimal) : (a - b).rat = a.rat - b.rat := by
  have ha := at_rat a (max a.scale b.scale) (by omega); have hb := at_rat b (max a.scale b.scale) (by omega)
  show ((a.at_ (max a.scale b.scale) - b.at_ (max a.scale b.scale) : Int) : Rat) / 10 ^ max a.scale b.scale = _
  rw [Rat.intCast_sub, ha, hb, show ∀ x y t : Rat, x * t - y * t = (x - y) * t by grind, Rat.mul_div_cancel (Rat.ne_of_gt (ten _))]
theorem neg_rat (a : Decimal) : (-a).rat = -a.rat := by
  show ((-a.digits : Int) : Rat) / 10 ^ a.scale = _
  rw [Rat.intCast_neg, Rat.div_def, Rat.neg_mul, ← Rat.div_def]; rfl
theorem mul_rat (a b : Decimal) : (a * b).rat = a.rat * b.rat := by
  have := ten a.scale; have := ten b.scale
  show ((a.digits * b.digits : Int) : Rat) / 10 ^ (a.scale + b.scale) = _
  rw [Rat.intCast_mul, ten_add]; simp only [rat]; grind
theorem lt_rat (a b : Decimal) : a < b ↔ a.rat < b.rat := by
  have ha := at_rat a (max a.scale b.scale) (by omega); have hb := at_rat b (max a.scale b.scale) (by omega)
  show a.at_ _ < b.at_ _ ↔ _
  rw [← Rat.intCast_lt_intCast, ha, hb, Rat.mul_lt_mul_right (ten _)]
theorem le_rat (a b : Decimal) : a ≤ b ↔ a.rat ≤ b.rat := by
  have ha := at_rat a (max a.scale b.scale) (by omega); have hb := at_rat b (max a.scale b.scale) (by omega)
  show a.at_ _ ≤ b.at_ _ ↔ _
  rw [← Rat.intCast_le_intCast, ha, hb, ← Rat.not_lt, Rat.mul_lt_mul_right (ten _), Rat.not_lt]
theorem beq_rat (a b : Decimal) : (a == b) = true ↔ a.rat = b.rat := by
  have ha := at_rat a (max a.scale b.scale) (by omega); have hb := at_rat b (max a.scale b.scale) (by omega)
  show (a.at_ _ == b.at_ _) = true ↔ _
  rw [beq_iff_eq, ← Rat.intCast_inj, ha, hb]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← Rat.mul_div_cancel (a := a.rat) (Rat.ne_of_gt (ten (max a.scale b.scale))), h, Rat.mul_div_cancel (Rat.ne_of_gt (ten _))]


/-! ## Rounding and division -/

/-- `n / d` as a whole number. `d` must be more than 0. -/
def _root_.Tsunagi.Rounding.divide (how : Rounding) (n d : Int) : Int :=
  let q := n / d; let r := n % d
  if r = 0 then q else
  let more : Bool := match how with
    | .halfUp => d < 2 * r || (2 * r = d && 0 ≤ n)
    | .halfEven => d < 2 * r || (2 * r = d && q % 2 = 1)
    | .down => n < 0
    | .up => 0 ≤ n
    | .floor => false
    | .ceiling => true
  if more then q + 1 else q
/-- With just `places` digits behind the point: `(2.345 : Decimal).round 2` is `2.35`. If it has less, zeros are added. -/
def round (a : Decimal) (places : Nat) (how : Rounding := .halfUp) : Decimal :=
  if a.scale ≤ places then ⟨a.at_ places, places⟩ else ⟨how.divide a.digits (10 ^ (a.scale - places)), places⟩
/-- `a / b` with `places` digits behind the point. It is rounded once, from the exact number. `none`: `b` is 0. -/
def div (a b : Decimal) (places : Nat) (how : Rounding := .halfUp) : Option Decimal :=
  let n := a.digits * 10 ^ (b.scale + places); let d := b.digits * 10 ^ a.scale
  if d = 0 then none else some ⟨if 0 < d then how.divide n d else how.divide (-n) (-d), places⟩

/-- It is less than one away, -/
theorem divide_near (how : Rounding) (n d : Int) (h : 0 < d) : n - d < how.divide n d * d ∧ how.divide n d * d < n + d := by
  have e := Int.mul_ediv_add_emod n d; have a := Int.emod_nonneg n (Int.ne_of_gt h); have b := Int.emod_lt_of_pos n h
  rw [Int.mul_comm] at e
  simp only [Rounding.divide]
  split
  · omega
  · split <;> split <;> (try rw [Int.add_mul]) <;> omega
/-- and with the first two at most a half. -/
theorem divide_half (how : Rounding) (n d : Int) (h : 0 < d) (half : how = .halfUp ∨ how = .halfEven) :
    2 * n - d ≤ 2 * (how.divide n d * d) ∧ 2 * (how.divide n d * d) ≤ 2 * n + d := by
  have e := Int.mul_ediv_add_emod n d; have a := Int.emod_nonneg n (Int.ne_of_gt h); have b := Int.emod_lt_of_pos n h
  rw [Int.mul_comm] at e
  rcases half with rfl | rfl <;> simp only [Rounding.divide] <;> split <;> try omega
  all_goals
    split <;> rename_i more <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at more <;> (try rw [Int.add_mul]) <;> omega
/-- What needs no rounding is not changed. -/
theorem divide_exact (how : Rounding) (n d : Int) (h : n % d = 0) : how.divide n d * d = n := by
  have e := Int.mul_ediv_add_emod n d
  rw [Int.mul_comm] at e
  simp only [Rounding.divide, h, ↓reduceIte]; omega
theorem round_longer (a : Decimal) (places : Nat) (how : Rounding) (h : a.scale ≤ places) : (a.round places how).rat = a.rat := by
  simp only [round, h, ↓reduceIte]
  show ((a.at_ places : Int) : Rat) / 10 ^ places = _
  rw [at_rat a places h, Rat.mul_div_cancel (Rat.ne_of_gt (ten _))]

/-- A `Rat` with just `places` digits behind the point: `Decimal.ofRat (2 / 3) 2` is `0.67`. It is rounded once, from the exact number. So calculate with `Rat`, and come back with this at the end. -/
def ofRat (r : Rat) (places : Nat) (how : Rounding := .halfUp) : Decimal := ⟨how.divide (r.num * 10 ^ places) r.den, places⟩
theorem ofRat_scaled (r : Rat) (places : Nat) : ((r.num * 10 ^ places : Int) : Rat) = r * 10 ^ places * ((r.den : Int) : Rat) := by
  have h : r * (r.den : Rat) = r.num := by first | exact Rat.mul_den_self r | exact Rat.num_eq_mul_den r | (conv => lhs; lhs; rw [← Rat.mkRat_self r, Rat.mkRat_eq_div]); exact Rat.div_mul_cancel (by exact_mod_cast r.den_nz)
  rw [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_natCast]
  show (r.num : Rat) * 10 ^ places = _
  grind
theorem ofRat_rat (r : Rat) (places : Nat) (how : Rounding) : (ofRat r places how).rat * 10 ^ places = (how.divide (r.num * 10 ^ places) r.den : Rat) := by
  have := ten places
  simp only [ofRat, rat]; grind
/-- It is less than one away in the last place, -/
theorem ofRat_near (r : Rat) (places : Nat) (how : Rounding) :
    r * 10 ^ places - 1 < (ofRat r places how).rat * 10 ^ places ∧ (ofRat r places how).rat * 10 ^ places < r * 10 ^ places + 1 := by
  have hd : (0 : Int) < r.den := by exact_mod_cast r.den_pos
  have hq : (0 : Rat) < ((r.den : Int) : Rat) := by exact_mod_cast hd
  obtain ⟨a, b⟩ := divide_near how (r.num * 10 ^ places) r.den hd
  have a := Rat.intCast_lt_intCast.mpr a; have b := Rat.intCast_lt_intCast.mpr b
  rw [Rat.intCast_sub, ofRat_scaled, Rat.intCast_mul] at a
  rw [Rat.intCast_add, ofRat_scaled, Rat.intCast_mul] at b
  rw [ofRat_rat]
  constructor
  · rw [← Rat.mul_lt_mul_right hq]; grind
  · rw [← Rat.mul_lt_mul_right hq]; grind
theorem divide_mul (how : Rounding) (n d : Int) (h : 0 < d) : how.divide (n * d) d = n := by
  have e := divide_exact how (n * d) d (Int.mul_emod_left n d)
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt h) e
/-- and there and back changes nothing if there are places enough -/
theorem ofRat_back (d : Decimal) (places : Nat) (how : Rounding) (h : d.scale ≤ places) : (ofRat d.rat places how).rat = d.rat := by
  have hd : (0 : Int) < d.rat.den := by exact_mod_cast d.rat.den_pos
  have t := ten places
  have e : d.rat.num * 10 ^ places = d.at_ places * d.rat.den := by
    rw [← Rat.intCast_inj, ofRat_scaled, Rat.intCast_mul, at_rat d places h]
  have f : (ofRat d.rat places how).rat = ((d.at_ places : Int) : Rat) / 10 ^ places := by
    simp only [ofRat]; rw [e, divide_mul how _ _ hd]; rfl
  rw [f, at_rat d places h, Rat.mul_div_cancel (Rat.ne_of_gt t)]

def shorter : Int → Nat → Decimal
  | n, 0 => ⟨n, 0⟩
  | n, scale + 1 => if n % 10 = 0 then shorter (n / 10) scale else ⟨n, scale + 1⟩
/-- Without the zeros at its end: `12.50` becomes `12.5`. -/
def short (a : Decimal) : Decimal := shorter a.digits a.scale
theorem shorter_rat (n : Int) (scale : Nat) : (shorter n scale).rat = (⟨n, scale⟩ : Decimal).rat := by
  induction scale generalizing n with
  | zero => rfl
  | succ scale ih =>
    simp only [shorter]
    split
    · rename_i h
      have e : n = n / 10 * 10 := by omega
      have t := ten scale
      rw [ih]
      simp only [rat, Rat.pow_succ]
      conv => rhs; rw [e, Rat.intCast_mul]
      grind
    · rfl
theorem short_rat (a : Decimal) : a.short.rat = a.rat := shorter_rat a.digits a.scale
/-- As a whole number, if it is one: `3.00` is 3, and `3.5` is none. -/
def whole (a : Decimal) : Option Int := let a := a.short; if a.scale = 0 then some a.digits else none

/-! ## As a text -/

/-- The digits without the sign and the point, with zeros before them if there are too few. -/
def chars (a : Decimal) : List Char := let l := Nat.toDigits 10 a.digits.natAbs; List.replicate (a.scale + 1 - l.length) '0' ++ l
def written (a : Decimal) : List Char :=
  let l := a.chars; let n := l.length - a.scale
  (if a.digits < 0 then ['-'] else []) ++ l.take n ++ if a.scale = 0 then [] else '.' :: l.drop n
/-- `12.50`, with `scale` digits behind the point. -/
def text (a : Decimal) : String := String.ofList a.written
instance : ToString Decimal := ⟨text⟩

def unsignedIn (minus : Bool) (l : List Char) : Option Decimal :=
  let before := l.takeWhile Char.isDigit
  let sign (n : Nat) : Int := if minus then -n else n
  if before.isEmpty then none else match l.dropWhile Char.isDigit with
  | [] => some ⟨sign (Nat.ofDigitChars 10 before 0), 0⟩
  | c :: after => if c = '.' && !after.isEmpty && after.all Char.isDigit then some ⟨sign (Nat.ofDigitChars 10 (before ++ after) 0), after.length⟩ else none
/-- `12`, `12.50` or `-0.5`, and nothing else: no exponent, no `+`, no space, no sign between the thousands, and a digit on both sides of a point. -/
def read (s : String) : Option Decimal := match s.toList with | '-' :: l => unsignedIn true l | l => unsignedIn false l

/-- Behind the `e`: digits, perhaps with a `+` or a `-`. -/
def exponentIn (l : List Char) : Option Int :=
  let whole (l : List Char) : Option Int := if l.isEmpty || !l.all Char.isDigit then none else some (Nat.ofDigitChars 10 l 0 : Nat)
  match l with | '-' :: l => (whole l).map (- ·) | '+' :: l => whole l | l => whole l
/-- As `read`, but also with an exponent, as Java and others write it: `1.5E+10` is `15000000000`, and `1.5e-3` is `0.0015`. `none` also if the exponent is over 1000, since `1e999999999` would fill the memory. -/
def readAny (s : String) : Option Decimal := match read s with
  | some a => some a
  | none => match s.toList.span fun c => c != 'e' && c != 'E' with
    | (l, _ :: e) => do
      let a ← read (String.ofList l); let e ← exponentIn e
      if 1000 < e.natAbs then none else if e ≤ a.scale then return ⟨a.digits, (a.scale - e).toNat⟩ else return ⟨a.digits * 10 ^ (e - a.scale).toNat, 0⟩
    | _ => none

theorem chars_digits (a : Decimal) : ∀ c ∈ a.chars, c.isDigit = true := by
  intro c h
  simp only [chars, List.mem_append, List.mem_replicate] at h
  rcases h with ⟨_, rfl⟩ | h
  · decide
  · exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
theorem chars_length (a : Decimal) : a.scale < a.chars.length := by simp only [chars, List.length_append, List.length_replicate]; omega
theorem chars_value (a : Decimal) : Nat.ofDigitChars 10 a.chars 0 = a.digits.natAbs := by
  simp only [chars, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero, Nat.mul_zero]
  exact Nat.ofDigitChars_ten_toDigits
theorem unsignedIn_chars (a : Decimal) (minus : Bool) :
    unsignedIn minus (a.chars.take (a.chars.length - a.scale) ++ if a.scale = 0 then [] else '.' :: a.chars.drop (a.chars.length - a.scale)) =
      some ⟨if minus then -(a.digits.natAbs : Int) else a.digits.natAbs, a.scale⟩ := by
  have long := chars_length a
  have front : ∀ c ∈ a.chars.take (a.chars.length - a.scale), c.isDigit = true := fun c h => chars_digits a c (List.mem_of_mem_take h)
  have some_ : (a.chars.take (a.chars.length - a.scale)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, List.length_take]; omega
  by_cases z : a.scale = 0
  · have all : a.chars.take (a.chars.length - a.scale) = a.chars := by rw [z]; simp
    simp only [z, ↓reduceIte, List.append_nil] at *
    rw [show a.chars.take (a.chars.length - 0) = a.chars by simp] at *
    have taken := List.takeWhile_append_of_pos (l₂ := []) front; have left := List.dropWhile_append_of_pos (l₂ := []) front
    simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at taken left
    simp [unsignedIn, taken, left, List.isEmpty_eq_false_iff.mp some_, chars_value]
  · simp only [z, ↓reduceIte]
    have back : (a.chars.drop (a.chars.length - a.scale)).all Char.isDigit = true := List.all_eq_true.mpr fun c h => chars_digits a c (List.mem_of_mem_drop h)
    have count : (a.chars.drop (a.chars.length - a.scale)).length = a.scale := by rw [List.length_drop]; omega
    have more : (a.chars.drop (a.chars.length - a.scale)).isEmpty = false := by rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
    have dot : Char.isDigit '.' = false := by decide
    simp only [unsignedIn, List.takeWhile_append_of_pos front, List.dropWhile_append_of_pos front, List.takeWhile_cons, List.dropWhile_cons, dot]
    simp [some_, back, more, count, chars_value]
/-- Whatever was written is read as the same again, with all its zeros. -/
theorem read_text (a : Decimal) : read a.text = some a := by
  have h := unsignedIn_chars a
  simp only [read, text, written, String.toList_ofList]
  by_cases minus : a.digits < 0
  · simp only [minus, ↓reduceIte, List.cons_append, List.nil_append, h, Option.some.injEq]
    cases a; simp only [mk.injEq, and_true] at *; omega
  · simp only [minus, ↓reduceIte, List.nil_append]
    split
    · rename_i l e
      -- It begins with a digit, so not with `-`.
      have long := chars_length a
      have : '-' ∈ a.chars := by
        cases k : a.chars.take (a.chars.length - a.scale) with
        | nil => have := congrArg List.length k; rw [List.length_take] at this; simp at this; omega
        | cons c rest => rw [k] at e; simp only [List.cons_append, List.cons.injEq] at e; exact List.mem_of_mem_take (i := a.chars.length - a.scale) (by rw [k, e.1]; exact List.mem_cons_self)
      exact absurd (chars_digits a _ this) (by decide)
    · rw [h]; cases a; simp only [Option.some.injEq, mk.injEq, and_true] at *; simp; omega

theorem readAny_text (a : Decimal) : readAny a.text = some a := by simp [readAny, read_text]

/-! ## In JSON -/

/-- As a number, written `1250e-2`. A browser reads it as one that is only near. Who needs it exactly there sends the `text`. -/
def json (a : Decimal) : Tsunagi.json.Value := if a.scale = 0 then .int a.digits else .decimal a.digits (-a.scale)
instance : Coe Decimal Tsunagi.json.Value := ⟨json⟩
instance : Tsunagi.log.Shown Decimal := ⟨json⟩
end Decimal

/-- Any number, exactly as it was written, `12`, `12.50` or `1e3`. `none` also for more than 1000 zeros, since `1e999999999` would fill the memory. -/
def json.Value.asDecimal : json.Value → Option Decimal
  | .int n => some ⟨n, 0⟩
  | .decimal n e => if 1000 < e.natAbs then none else some (if 0 ≤ e then ⟨n * 10 ^ e.toNat, 0⟩ else ⟨n, (-e).toNat⟩)
  | _ => none

end Tsunagi
