module
public import Tsunagi.Data.Date
/-! When something is to be done again and again: `0 3 * * *`, `30 9 * * mon-fri +09:00`, `every 10s`. `Plan.read` reads such a text, and `Plan.next` says which moment comes next. It is proved that a time of `cron` is later than the one before, fits, and that none between them was left out (`Cron.next_fits`). `Tsunagi.Schedule` does the waiting. -/

@[expose] public section
namespace Tsunagi.schedule

/-- The five fields of a line of `cron`, each with all its numbers. -/
structure Cron where
  minutes : List Nat
  hours : List Nat
  days : List Nat
  /-- `L`: the last day of the month. -/
  lastDay : Bool
  months : List Nat
  /-- 0 is Sunday. -/
  weekdays : List Nat
  /-- Neither the day of the month nor that of the week begins with `*`. Then one of the two is enough, as everywhere with `cron`. -/
  either : Bool
  deriving DecidableEq, Repr

/-- Whether something is to be done on this day, counted from the beginning of 1970, which was a Thursday. -/
def Cron.dayFits (c : Cron) (day : Nat) : Bool :=
  let here := (date.utc (day * 86400)).date
  let inMonth := c.days.contains here.day.toNat || (c.lastDay && (date.utc ((day + 1) * 86400)).date.day.toNat == 1)
  let inWeek := c.weekdays.contains ((day + 4) % 7)
  c.months.contains here.month.toNat && (if c.either then inMonth || inWeek else inMonth && inWeek)
/-- The same for a minute of a day. -/
def Cron.timeFits (c : Cron) (minute : Nat) : Bool := c.hours.contains (minute / 60) && c.minutes.contains (minute % 60)
/-- The same for a minute since the beginning of 1970, by the clock of the plan. -/
def Cron.fits (c : Cron) (minute : Nat) : Bool := c.dayFits (minute / 1440) && c.timeFits (minute % 1440)

/-- The first of `n` numbers from `start` on for which `f` gives something. -/
def firstOf {α : Type} (f : Nat → Option α) : (n start : Nat) → Option α
  | 0, _ => none
  | n + 1, start => match f start with | some a => some a | none => firstOf f n (start + 1)
/-- The first minute of this day from `start` on that fits, as a minute since 1970. -/
def Cron.inDay (c : Cron) (start day : Nat) : Option Nat :=
  if c.dayFits day then
    let begin_ := if day = start / 1440 then start % 1440 else 0
    firstOf (fun m => if c.timeFits m then some (day * 1440 + m) else none) (1440 - begin_) begin_
  else none
/-- How many days are looked at, which is 41 years. 29 February on a given day of the week can take 40. -/
def far : Nat := 15000
/-- The first minute from `start` on that fits. -/
def Cron.next (c : Cron) (start : Nat) : Option Nat := firstOf (c.inDay start) far (start / 1440)

theorem firstOf_some {α : Type} {f : Nat → Option α} {n start : Nat} {a : α} (h : firstOf f n start = some a) :
    ∃ k, start ≤ k ∧ k < start + n ∧ f k = some a ∧ ∀ j, start ≤ j → j < k → f j = none := by
  induction n generalizing start with
  | zero => simp [firstOf] at h
  | succ n ih =>
    simp only [firstOf] at h
    split at h
    · rename_i b found
      exact ⟨start, Nat.le_refl _, by omega, by rw [found, h], fun j _ _ => by omega⟩
    · rename_i nothing
      obtain ⟨k, low, high, found, before⟩ := ih h
      refine ⟨k, by omega, by omega, found, fun j l u => ?_⟩
      by_cases e : j = start
      · rw [e, nothing]
      · exact before j (by omega) u
theorem firstOf_none {α : Type} {f : Nat → Option α} {n start : Nat} (h : firstOf f n start = none) : ∀ j, start ≤ j → j < start + n → f j = none := by
  induction n generalizing start with
  | zero => intro j _ _; omega
  | succ n ih =>
    simp only [firstOf] at h
    split at h
    · cases h
    · rename_i nothing
      intro j l u
      by_cases e : j = start
      · rw [e, nothing]
      · exact ih h j (by omega) (by omega)

/-- If a day has nothing for us, no minute of it from `start` on fits. -/
theorem Cron.inDay_none {c : Cron} {start minute : Nat} (h : c.inDay start (minute / 1440) = none) (late : start ≤ minute) : c.fits minute = false := by
  simp only [Cron.inDay] at h
  simp only [Cron.fits]
  split at h
  · have nothing := firstOf_none h (minute % 1440) (by split <;> omega) (by split <;> omega)
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true] at nothing
    simp [nothing]
  · rename_i other
    simp [Bool.eq_false_iff.mpr other]

/-- **`next` gives the first minute from `start` on that fits:** it fits, and no earlier one does. -/
theorem Cron.next_fits {c : Cron} {start minute : Nat} (h : c.next start = some minute) :
    start ≤ minute ∧ c.fits minute = true ∧ ∀ other, start ≤ other → other < minute → c.fits other = false := by
  obtain ⟨day, low, _, found, before⟩ := firstOf_some h
  have whole := found
  simp only [Cron.inDay] at found
  split at found
  · rename_i good
    obtain ⟨m, from_, to, here, earlier⟩ := firstOf_some found
    split at here
    · rename_i fine
      simp only [Option.some.injEq] at here
      have small : m < 1440 := by split at to <;> omega
      have a : minute / 1440 = day := by omega
      have b : minute % 1440 = m := by omega
      refine ⟨by split at from_ <;> omega, by simp [Cron.fits, a, b, good, fine], fun other l u => ?_⟩
      by_cases same : other / 1440 = day
      · have nothing := earlier (other % 1440) (by split <;> omega) (by omega)
        simp only [ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true] at nothing
        simp [Cron.fits, nothing]
      · exact Cron.inDay_none (before _ (by omega) (by omega)) l
    · cases here
  · cases found

inductive Times where
  | cron (c : Cron)
  /-- Whenever so many seconds of the day are over, and not so long after the last time: `every 15m` is at 0, 15, 30 and 45 past. -/
  | every (seconds : Nat)
  deriving DecidableEq, Repr
structure Plan where
  times : Times
  /-- How many minutes its clock is ahead of UTC. -/
  offset : Int := 0
  /-- As it was written. -/
  text : String
  deriving DecidableEq, Repr

/-- The first moment after `now` at which something is to be done. Both are milliseconds since the beginning of 1970, as `clockMilliseconds` gives them. -/
def Plan.next (p : Plan) (now : Nat) : Option Nat := match p.times with
  | .cron c => (c.next ((Int.ofNat (now / 60000) + p.offset).toNat + 1)).map fun minute => (Int.ofNat minute - p.offset).toNat * 60000
  | .every n =>
    if n = 0 then none
    else some ((Int.ofNat (((Int.ofNat (now / 1000) + p.offset * 60).toNat / n + 1) * n) - p.offset * 60).toNat * 1000)

/-- What comes next is later, so nothing is done twice for the same moment. -/
theorem Plan.next_later {p : Plan} {now moment : Nat} (h : p.next now = some moment) : now < moment := by
  simp only [Plan.next] at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨minute, found, rfl⟩ := h
    have := (Cron.next_fits found).1
    simp only [Int.ofNat_eq_natCast] at *
    omega
  · rename_i n _
    split at h
    · cases h
    · rename_i some_
      simp only [Option.some.injEq] at h
      have := Nat.lt_div_mul_add (a := (Int.ofNat (now / 1000) + p.offset * 60).toNat) (b := n) (by omega)
      rw [← h, Nat.add_mul, Nat.one_mul]
      simp only [Int.ofNat_eq_natCast] at *
      omega

/-! ## To read one -/

/-- What a field can hold. -/
structure Field where
  name : String
  low : Nat
  high : Nat
  /-- Words for the numbers from `low` on. -/
  words : List String := []

def Field.number (f : Field) (s : String) : Except String Nat :=
  match f.words.idxOf? s.toLower with
  | some i => .ok (f.low + i)
  | none =>
    if s.isEmpty || !s.toList.all Char.isDigit || s.length > 4 then .error s!"'{s}' is no {f.name}"
    else
      let n := s.toNat?.getD 0
      if f.low ≤ n && n ≤ f.high then .ok n else .error s!"{n} is no {f.name}, which is from {f.low} to {f.high}"
/-- One of the pieces between two `,`. -/
def Field.piece (f : Field) (s : String) : Except String (List Nat) := do
  let (range, step) ← match s.splitOn "/" with
    | [range] => pure (range, none)
    | [range, step] =>
      if step.isEmpty || !step.toList.all Char.isDigit || step.length > 4 then throw s!"'{step}' is no number of steps"
      let n := step.toNat?.getD 0
      if n = 0 || n > f.high - f.low then throw s!"'{s}': a step for the {f.name} is from 1 to {f.high - f.low}"
      pure (range, some n)
    | _ => throw s!"there is more than one `/` in '{s}'"
  let (first, last) ← if range == "*" then pure (f.low, f.high) else match range.splitOn "-" with
    | [one] =>
      if step.isSome then throw s!"'{s}': say how far it goes, such as {one}-{f.high}/{step.getD 1}"
      let n ← f.number one
      pure (n, n)
    | [a, b] =>
      let first ← f.number a
      let last ← f.number b
      -- Sunday is also the end of the week.
      let last := if f.high = 7 && last = 0 then 7 else last
      if last < first then throw s!"'{range}' goes backwards"
      pure (first, last)
    | _ => throw s!"'{range}' is no {f.name}"
  return (List.range ((last - first) / step.getD 1 + 1)).map (first + · * step.getD 1)
def Field.read (f : Field) (s : String) : Except String (List Nat) := do
  if s.contains '?' then throw "write `*` in place of `?`"
  return (← (s.splitOn ",").mapM f.piece).flatten.eraseDups

def readCron : (fields : List String) → Except String Cron
  | [minute, hour, day, month, weekday] => do
    let minutes ← Field.read ⟨"minute", 0, 59, []⟩ minute
    let hours ← Field.read ⟨"hour", 0, 23, []⟩ hour
    let pieces := day.splitOn ","
    let numbers := pieces.filter (· != "L")
    let days ← if numbers.isEmpty then pure [] else Field.read ⟨"day of the month", 1, 31, []⟩ (",".intercalate numbers)
    let months ← Field.read ⟨"month", 1, 12, ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]⟩ month
    let weekdays ← Field.read ⟨"day of the week", 0, 7, ["sun", "mon", "tue", "wed", "thu", "fri", "sat"]⟩ weekday
    let c : Cron := { minutes, hours, days, lastDay := pieces.contains "L", months, weekdays := (weekdays.map (· % 7)).eraseDups, either := !day.startsWith "*" && !weekday.startsWith "*" }
    if (c.next 0).isNone then throw "there is no such day"
    return c
  | fields =>
    let more := if fields.length = 6 || fields.length = 7 then ". There are none for seconds and years: for seconds there is `every 10s`" else ""
    .error s!"a plan is `every 10s`, or has five fields, minute, hour, day, month and day of the week, such as `0 3 * * *`. Here are {fields.length}{more}"
def readEvery (s : String) : Except String Nat :=
  let number := (s.dropEnd 1).toString
  let unit := match s.toList.getLast? with | some 's' => 1 | some 'm' => 60 | some 'h' => 3600 | some 'd' => 86400 | _ => 0
  if unit = 0 || number.isEmpty || !number.toList.all Char.isDigit || number.length > 9 then .error s!"'{s}' is not a time such as 10s, 5m, 2h or 1d"
  else match number.toNat?.getD 0 * unit with
    | 0 => .error "every 0 seconds is too often"
    | n => .ok n
/-- `+09:00` as minutes. -/
def readOffset (s : String) : Except String Int :=
  match (s.drop 1).toString.splitOn ":" with
  | [hours, minutes] => match digits.read 2 hours, digits.read 2 minutes with
    | some h, some m =>
      if h ≤ 14 && m < 60 then .ok (if s.startsWith "-" then -Int.ofNat (h * 60 + m) else .ofNat (h * 60 + m)) else .error s!"no clock is '{s}' from UTC"
    | _, _ => .error s!"'{s}' is not a distance from UTC such as +09:00"
  | _ => .error s!"'{s}' is not a distance from UTC such as +09:00"
/-- Reads `0 3 * * *` or `every 10s`, with a distance from UTC such as `+09:00` behind it or none. -/
def Plan.read (text : String) : Except String Plan := do
  let words := (text.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
  let last := words.getLast?.getD ""
  let away := last.startsWith "+" || last.startsWith "-"
  let offset ← if away then readOffset last else pure 0
  let times ← match if away then words.dropLast else words with
    | ["every", s] => .every <$> readEvery s
    | fields => .cron <$> readCron fields
  return { times, offset, text := " ".intercalate words }

end Tsunagi.schedule
