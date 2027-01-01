module
public import Tsunagi.Syntax
public import Tsunagi.Data.Date
public import Tsunagi.Data.Json
/-! What a program tells whoever runs it, line by line on the standard output. `tsu log accepted info "order accepted" (id : nat)` makes a part `accepted`, which takes `id` and adds a line to what waits. `keep`, in a task of its own, has another
thread write it. So nobody waits for a slow reader, and the lines stay in the order in which they were logged.

What a value holds is never looked at but to write it down: nothing in it can begin a new line (`Event.line_one`), or make the program do something. -/

@[expose] public section
namespace Tsunagi.log

/-! ## Levels and settings -/

inductive Level | trace | debug | info | warn | error | off
  deriving DecidableEq, Repr
def Level.rank : Level → Nat | .trace => 0 | .debug => 1 | .info => 2 | .warn => 3 | .error => 4 | .off => 5
def Level.text : Level → String | .trace => "trace" | .debug => "debug" | .info => "info" | .warn => "warn" | .error => "error" | .off => "off"
def Level.all : List Level := [.trace, .debug, .info, .warn, .error, .off]
def Level.read (s : String) : Except String Level := match all.find? (·.text == s) with
  | some l => .ok l
  | none => .error s!"there is no level '{s}'. There are {", ".intercalate (all.map (·.text))}"

inductive Format | text | json
  deriving DecidableEq, Repr

structure Settings where
  format : Format := .text
  /-- How many bytes may wait. -/
  most : Nat := 8000000
  level : Level := .info
  /-- For what has this name, or is below it. The longest names come first. -/
  names : List (String × Level) := []
  deriving Repr

/-- `shop` is for `shop` and `shop.order`, but not for `shopping`. -/
def covers (rule name : String) : Bool := name.startsWith rule && (name.utf8ByteSize == rule.utf8ByteSize || name.startsWith (rule ++ "."))
/-- The least level that is logged for this name: that of the longest name that covers it. -/
def Settings.least (s : Settings) (name : String) : Level := match s.names.find? (covers ·.1 name) with
  | some (_, level) => level
  | none => s.level

/-- Settings while they are read: what was not said yet is `none`. -/
structure Draft where
  format : Option Format := none
  most : Option Nat := none
  level : Option Level := none
  names : List (String × Level) := []

def once {α : Type} (what : String) (old : Option α) (new : α) : Except String (Option α) :=
  if old.isSome then .error s!"'{what}' is there twice" else .ok (some new)
def Draft.name (d : Draft) (name : String) (level : Level) : Except String Draft :=
  if (name.splitOn ".").any (·.isEmpty) then .error s!"'{name}' is not a name"
  else if d.names.any (·.1 == name) then .error s!"'level {name}' is there twice"
  else .ok { d with names := (name, level) :: d.names }
def words (s : String) : List String := ((s.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (!·.isEmpty)
def Draft.line (d : Draft) (line : String) : Except String Draft := do
  let line := line.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then return d
  let [key, value] := line.splitOn "=" | throw "this is not like `level = info`"
  let value := value.trimAscii.toString
  match words key with
  | ["format"] => match value with
    | "json" => return { d with format := ← once "format" d.format .json }
    | "text" => return { d with format := ← once "format" d.format .text }
    | _ => throw s!"there is no format '{value}'. There are text, json"
  | ["most"] => match value.toNat? with
    | some n => if 1000 ≤ n ∧ n ≤ 1000000000 then return { d with most := ← once "most" d.most n } else throw "'most' must be from 1000 to 1000000000"
    | none => throw s!"'{value}' is not a number"
  | ["level"] => return { d with level := ← once "level" d.level (← Level.read value) }
  | ["level", name] => d.name name (← Level.read value)
  | _ => throw s!"there is no setting '{key.trimAscii}'. There are format, most, level, level NAME"
def Draft.done (d : Draft) : Settings :=
  { format := d.format.getD .text, most := d.most.getD 8000000, level := d.level.getD .info, names := d.names.mergeSort fun a b => a.1.utf8ByteSize ≥ b.1.utf8ByteSize }

/-- Reads what stands in `.log.conf`. What is wrong is said with its line. -/
def Settings.read (data : ByteArray) : Except String Settings := do
  let some text := String.fromUTF8? data | throw "it is not UTF-8"
  let mut d : Draft := {}
  for (line, i) in (text.splitOn "\n").zipIdx 1 do
    match d.line line with
    | .ok new => d := new
    | .error why => throw s!"line {i}: {why}"
  return d.done
/-- `info, shop.order=debug`. All else stays as it is. -/
def Settings.withLevels (s : Settings) (text : String) : Except String Settings := do
  let mut d : Draft := {}
  for one in text.splitOn "," do
    match one.splitOn "=" with
    | [level] => d := { d with level := ← once "level" d.level (← Level.read level.trimAscii.toString) }
    | [name, level] => d ← d.name name.trimAscii.toString (← Level.read level.trimAscii.toString)
    | _ => throw s!"'{one}' is not like `shop.order=debug`"
  return { d.done with format := s.format, most := s.most }

/-! ## How a line is written -/

/-- What stands in a line as it is. After `0xC2` there can be a sign that a terminal obeys. -/
def isPlain (c : UInt8) : Bool := 32 ≤ c && c != 34 && c != 92 && c != 127 && c != 0xC2
def plainFrom (b : ByteArray) (i : Nat) : Bool := if h : i < b.size then isPlain b[i] && plainFrom b (i + 1) else true
termination_by b.size - i
/-- `\u001b` -/
def mark (b : ByteArray) (c : UInt8) : ByteArray := (((((b.push 92).push 117).push 48).push 48).push (hex.small (c / 16))).push (hex.small (c % 16))
def putMarked : List UInt8 → ByteArray → ByteArray
  | [], b => b
  | 0xC2 :: c :: rest, b => if 0x80 ≤ c && c ≤ 0x9f then putMarked rest (mark b c) else putMarked (c :: rest) (b.push 0xC2)
  | c :: rest, b => putMarked rest (if c == 34 || c == 92 then (b.push 92).push c else if c < 32 || c == 127 then mark b c else b.push c)
/-- Mostly there is nothing to mark, and then all is copied at once. -/
def put (b : ByteArray) (s : String) : ByteArray := let bytes := s.toUTF8; if plainFrom bytes 0 then b ++ bytes else putMarked bytes.toList b

/-! ### The same, written faster

`put` says what is written, and all theorems are about it. With one sign to mark, it makes a list of the whole text and goes on byte by byte, and a text with JSON or several lines in it has many. So what runs then copies all that stands between two signs at once. `put_fast` shows that it is the same, and only for that reason the compiler takes it. -/

/-- What `mark` writes for each byte, made once. -/
def marks : Array ByteArray := Array.ofFn (n := 256) fun c => mark .empty (UInt8.ofNat c)
theorem marks_size : marks.size = 256 := Array.size_ofFn
def markFast (b : ByteArray) (c : UInt8) : ByteArray := b ++ marks[c.toNat]'(marks_size ▸ c.toNat_lt)
@[csimp] theorem mark_fast : @mark = @markFast := by
  funext b c; apply ByteArray.ext; apply Array.toList_inj.1; simp [mark, markFast, marks, ByteArray.push]
/-- `b`, and the bytes of `s` from `start` to `i` behind it. -/
def copied (s : ByteArray) (start i : Nat) (b : ByteArray) : ByteArray := s.copySlice start b b.size (i - start) false
/-- From `start` to `i` there is nothing to mark, and it is not copied yet. -/
def putFrom (s : ByteArray) (start i : Nat) (b : ByteArray) : ByteArray :=
  if h : i < s.size then
    if isPlain s[i] then putFrom s start (i + 1) b
    else if s[i] == 0xC2 then
      if g : i + 1 < s.size then
        if 0x80 ≤ s[i + 1] && s[i + 1] ≤ 0x9f then putFrom s (i + 2) (i + 2) (mark (copied s start i b) s[i + 1]) else putFrom s start (i + 1) b
      else putFrom s start (i + 1) b
    else if s[i] == 34 || s[i] == 92 then putFrom s (i + 1) (i + 1) (((copied s start i b).push 92).push s[i])
    else putFrom s (i + 1) (i + 1) (mark (copied s start i b) s[i])
  else copied s start i b
termination_by s.size - i
def putFast (b : ByteArray) (s : String) : ByteArray := let bytes := s.toUTF8; if plainFrom bytes 0 then b ++ bytes else putFrom bytes 0 0 b

theorem toList_loop (s : ByteArray) (i : Nat) (r : List UInt8) : ByteArray.toList.loop s i r = r.reverse ++ s.data.toList.drop i := by
  fun_induction ByteArray.toList.loop s i r with
  | case1 i r h ih =>
    have h : i < s.data.toList.length := h
    rw [ih, List.drop_eq_getElem_cons h]
    have : s.get! i = s.data.toList[i] := by simp [ByteArray.get!, getElem!_pos s.data i h]
    simp [this]
  | case2 i r h => rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]; simp
theorem toList_eq (s : ByteArray) : s.toList = s.data.toList := by simp [ByteArray.toList, toList_loop]
theorem copied_eq (s : ByteArray) (start i : Nat) (b : ByteArray) (le : start ≤ i) : copied s start i b = ⟨b.data ++ s.data.extract start i⟩ := by
  have all : b.data.extract 0 b.size = b.data := Array.extract_size
  have rest (n : Nat) : b.data.extract (b.size + n) b.data.size = #[] := Array.extract_empty_of_stop_le_start (Nat.le_add_right ..)
  simp only [copied, ByteArray.copySlice, all, rest, Array.append_empty, Nat.add_sub_cancel' le]
theorem copied_none (s : ByteArray) (i : Nat) (b : ByteArray) : copied s i i b = b := by
  rw [copied_eq _ _ _ _ (Nat.le_refl i), Array.extract_empty_of_stop_le_start (Nat.le_refl i), Array.append_empty]
theorem copied_push (s : ByteArray) (start i : Nat) (b : ByteArray) (le : start ≤ i) (h : i < s.size) : copied s start (i + 1) b = (copied s start i b).push s[i] := by
  rw [copied_eq _ _ _ _ le, copied_eq _ _ _ _ (Nat.le_succ_of_le le)]
  simp only [ByteArray.push, ByteArray.mk.injEq]
  have := @Array.push_extract_getElem _ s.data start i h
  rw [Nat.min_eq_left le] at this
  exact (congrArg (b.data ++ ·) this.symm).trans Array.append_push
theorem putMarked_plain (c : UInt8) (rest : List UInt8) (b : ByteArray) (h : isPlain c = true) : putMarked (c :: rest) b = putMarked rest (b.push c) := by
  simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rw [putMarked.eq_3 _ _ _ fun _ _ e => absurd e h.2]
  simp [h, UInt8.not_lt.2 h.1.1.1.1]
theorem putFrom_eq (s : ByteArray) (start i : Nat) (b : ByteArray) (le : start ≤ i) : putFrom s start i b = putMarked (s.data.toList.drop i) (copied s start i b) := by
  have at_ (i : Nat) (h : i < s.size) : s.data.toList.drop i = s[i] :: s.data.toList.drop (i + 1) := List.drop_eq_getElem_cons (l := s.data.toList) h
  fun_induction putFrom s start i b with
  | case1 start i b h plain ih => rw [ih (by omega), at_ i h, putMarked_plain _ _ _ plain, copied_push _ _ _ _ le h]
  | case2 start i b h _ two g sign ih =>
    rw [ih (Nat.le_refl _), at_ i h, at_ (i + 1) g, eq_of_beq two, putMarked, ite_eq_left sign, copied_none]
  | case3 start i b h _ two g sign ih =>
    rw [ih (by omega), at_ i h, copied_push _ _ _ _ le h, at_ (i + 1) g, eq_of_beq two, putMarked, ite_eq_right sign]
  | case4 start i b h _ two g ih =>
    rw [ih (by omega), at_ i h, copied_push _ _ _ _ le h, eq_of_beq two, List.drop_eq_nil_of_le (Nat.le_of_not_lt g)]; rfl
  | case5 start i b h _ two sign ih =>
    rw [ih (Nat.le_refl _), at_ i h, copied_none, putMarked.eq_3 _ _ _ fun _ _ e => absurd (beq_iff_eq.2 e) two, ite_eq_left sign]
  | case6 start i b h plain two sign ih =>
    have low : (s[i] < 32 || s[i] == 127) = true := by
      simp only [isPlain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ← UInt8.not_lt] at plain two sign ⊢
      grind
    rw [ih (Nat.le_refl _), at_ i h, copied_none, putMarked.eq_3 _ _ _ fun _ _ e => absurd (beq_iff_eq.2 e) two, ite_eq_right sign, ite_eq_left low]
  | case7 start i b h => rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]; rfl
/-- **What runs writes what `put` says.** -/
@[csimp] theorem put_fast : @put = @putFast := by
  funext b s
  simp only [put, putFast, putFrom_eq _ _ _ _ (Nat.le_refl 0), copied_none, toList_eq, List.drop_zero]

def quote (b : ByteArray) (s : String) : ByteArray := (put (b.push 34) s).push 34
def key (b : ByteArray) (name : String) : ByteArray := (quote b name).push 58

mutual
def putValue : json.Value → ByteArray → ByteArray
  | .null, b => put b "null"
  | .bool v, b => put b (if v then "true" else "false")
  | .int n, b => put b (toString n)
  | .decimal n e, b => put (put (put b (toString n)) "e") (toString e)
  | .text s, b => quote b s
  | .list l, b => (putList l true (b.push 91)).push 93
  | .object l, b => (putMembers l true (b.push 123)).push 125
def putList : List json.Value → Bool → ByteArray → ByteArray
  | [], _, b => b
  | v :: rest, first, b => putList rest false (putValue v (if first then b else b.push 44))
def putMembers : List (String × json.Value) → Bool → ByteArray → ByteArray
  | [], _, b => b
  | (name, v) :: rest, first, b => putMembers rest false (putValue v (key (if first then b else b.push 44) name))
end
/-- `id=43 user="ann"`, with a space before each. -/
def putFields : List (String × json.Value) → ByteArray → ByteArray
  | [], b => b
  | (name, v) :: rest, b => putFields rest (putValue v ((put (b.push 32) name).push 61))

export Shown (shown)
instance : Shown json.Value := ⟨id⟩
instance : Shown Nat := ⟨fun n => .int n⟩
instance : Shown Int := ⟨.int⟩
instance : Shown Bool := ⟨.bool⟩
instance : Shown String := ⟨.text⟩
instance : Shown Linux.Reason := ⟨fun why => .text why.text⟩
instance : Shown Address := ⟨fun a => .text a.text⟩
instance {α : Type} [Shown α] : Shown (List α) := ⟨fun l => .list (l.map shown)⟩
instance {α : Type} [Shown α] : Shown (Option α) := ⟨fun | some a => shown a | none => .null⟩

/-- Values with their names, for all lines that have to do with the same thing, such as a client or a request. A line that takes them has each as a value of its own. What they look like is only found out when the first line is written. -/
structure Fields where
  all : Thunk (List (String × json.Value)) := .mk fun _ => []
/-- What each line has already. -/
def reserved : List String := ["time", "level", "name", "message"]
/-- One more value. If there is one with this name, the new one takes its place. A name that each line has already gets a `_` behind it. -/
def Fields.and {α : Type} [Shown α] (f : Fields) (name : String) (value : α) : Fields :=
  ⟨.mk fun _ => let name := if reserved.contains name then name ++ "_" else name; f.all.get.filter (·.1 != name) ++ [(name, shown value)]⟩
/-- The same with several, that are found out together: `f.also fun _ => [("what", shown what)]`. Take this if it takes long, since nothing is done if no line is written. -/
def Fields.also (f : Fields) (more : Unit → List (String × json.Value)) : Fields :=
  ⟨.mk fun _ => (more ()).foldl (init := f.all.get) fun l (name, value) => let name := if reserved.contains name then name ++ "_" else name; l.filter (·.1 != name) ++ [(name, value)]⟩

/-- A type of which a line shows several values, each with its name, and not one. -/
class Spread (α : Type) where
  spread : α → List (String × json.Value)
instance : Spread Fields := ⟨(·.all.get)⟩
/-- `own`: the names that the line has itself. Those count. -/
def spreadOver {α : Type} [Spread α] (own : List String) (value : α) (rest : List (String × json.Value)) : List (String × json.Value) :=
  (Spread.spread value).foldr (init := rest) fun one l => if own.contains one.1 then l else one :: l

structure Event where
  name : String
  level : Level
  message : String
  fields : List (String × json.Value) := []

/-- What stands before the values. There is room for a usual line, so that it need not move while it grows. -/
def Event.head (e : Event) (format : Format) (stamp : String) : ByteArray := match format with
  | .json =>
    let b := quote (key ((ByteArray.emptyWithCapacity 400).push 123) "time") stamp
    let b := quote (key (b.push 44) "level") e.level.text
    let b := quote (key (b.push 44) "name") e.name
    quote (key (b.push 44) "message") e.message
  | .text =>
    let level := match e.level with | .info => "info " | .warn => "warn " | .off => "off  " | l => l.text
    let b := (put ((put (ByteArray.emptyWithCapacity 400) stamp).push 32) level).push 32
    put ((put b e.name).push 32) e.message
/-- Some values behind what is there already. -/
def putIn (format : Format) (l : List (String × json.Value)) (b : ByteArray) : ByteArray := match format with | .json => putMembers l false b | .text => putFields l b
def close (format : Format) (b : ByteArray) : ByteArray := match format with | .json => b.push 125 | .text => b
/-- `stamp` is the moment. The end of the line is not in it. -/
def Event.line (e : Event) (format : Format) (stamp : String) : ByteArray := close format (putIn format e.fields (e.head format stamp))

/-! ### A line is one line -/

def OneLine (b : ByteArray) : Prop := ∀ c ∈ b.data.toList, 32 ≤ c

theorem OneLine.empty : OneLine .empty := by intro c h; cases h
theorem OneLine.room (n : Nat) : OneLine (ByteArray.emptyWithCapacity n) := by intro c h; cases h
theorem OneLine.push {b : ByteArray} (h : OneLine b) {c : UInt8} (large : 32 ≤ c) : OneLine (b.push c) := by
  intro x m
  simp only [ByteArray.push, Array.toList_push, List.mem_append, List.mem_singleton] at m
  rcases m with m | rfl
  · exact h x m
  · exact large
theorem OneLine.append {a b : ByteArray} (h : OneLine a) (g : OneLine b) : OneLine (a ++ b) := by
  intro x m
  simp only [ByteArray.data_append, Array.toList_append, List.mem_append] at m
  exact m.elim (h x) (g x)

theorem plain_large {c : UInt8} (h : isPlain c = true) : 32 ≤ c := by
  simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
theorem plainFrom_all (b : ByteArray) (i : Nat) (h : plainFrom b i = true) : ∀ j, i ≤ j → (g : j < b.size) → 32 ≤ b[j] := by
  fun_induction plainFrom b i with
  | case1 i small ih =>
    simp only [Bool.and_eq_true] at h
    intro j le g
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact plain_large h.1
    · exact ih h.2 j lt g
  | case2 i large => intro j le g; omega
theorem plainFrom_line {b : ByteArray} (h : plainFrom b 0 = true) : OneLine b := by
  intro c m
  obtain ⟨j, g, rfl⟩ := List.getElem_of_mem m
  exact plainFrom_all b 0 h j (Nat.zero_le _) (by simpa using g)
theorem small_large : ∀ n : Fin 256, 32 ≤ hex.small (UInt8.ofNat n / 16) ∧ 32 ≤ hex.small (UInt8.ofNat n % 16) := by decide +kernel
theorem OneLine.mark {b : ByteArray} (h : OneLine b) (c : UInt8) : OneLine (mark b c) := by
  have := small_large ⟨c.toNat, c.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at this
  exact ((((((h.push (by decide)).push (by decide)).push (by decide)).push (by decide)).push this.1).push this.2)
theorem OneLine.putMarked (l : List UInt8) (b : ByteArray) (h : OneLine b) : OneLine (putMarked l b) := by
  fun_induction log.putMarked l b with
  | case1 => exact h
  | case2 b c rest _ ih => exact ih (OneLine.mark h _)
  | case3 b c rest _ ih => exact ih (h.push (by decide))
  | case4 b c rest _ ih =>
    refine ih ?_
    split
    · rename_i q
      refine (h.push (by decide)).push ?_
      simp only [Bool.or_eq_true, beq_iff_eq] at q
      rcases q with rfl | rfl <;> decide
    · split
      · exact OneLine.mark h _
      · rename_i q
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt8.not_lt] at q
        exact h.push q.1
theorem OneLine.put {b : ByteArray} (h : OneLine b) (s : String) : OneLine (put b s) := by
  simp only [log.put]
  split
  · exact h.append (plainFrom_line (by assumption))
  · exact .putMarked _ _ h
theorem OneLine.quote {b : ByteArray} (h : OneLine b) (s : String) : OneLine (quote b s) := ((h.push (by decide)).put s).push (by decide)
theorem OneLine.key {b : ByteArray} (h : OneLine b) (s : String) : OneLine (key b s) := (h.quote s).push (by decide)
theorem OneLine.comma {b : ByteArray} (h : OneLine b) (first : Bool) : OneLine (if first then b else b.push 44) := by
  split
  · exact h
  · exact h.push (by decide)
mutual
theorem OneLine.value : (v : json.Value) → {b : ByteArray} → OneLine b → OneLine (putValue v b)
  | .null, _, h | .bool _, _, h | .int _, _, h => by simp only [putValue]; exact h.put _
  | .decimal .., _, h => by simp only [putValue]; exact ((h.put _).put _).put _
  | .text _, _, h => by simp only [putValue]; exact h.quote _
  | .list l, _, h => by simp only [putValue]; exact (OneLine.list l true (h.push (by decide))).push (by decide)
  | .object l, _, h => by simp only [putValue]; exact (OneLine.members l true (h.push (by decide))).push (by decide)
theorem OneLine.list : (l : List json.Value) → (first : Bool) → {b : ByteArray} → OneLine b → OneLine (putList l first b)
  | [], _, _, h => by simpa only [putList] using h
  | v :: rest, first, _, h => by simp only [putList]; exact OneLine.list rest false (OneLine.value v (h.comma first))
theorem OneLine.members : (l : List (String × json.Value)) → (first : Bool) → {b : ByteArray} → OneLine b → OneLine (putMembers l first b)
  | [], _, _, h => by simpa only [putMembers] using h
  | (name, v) :: rest, first, _, h => by simp only [putMembers]; exact OneLine.members rest false (OneLine.value v ((h.comma first).key name))
end
theorem OneLine.fields (l : List (String × json.Value)) {b : ByteArray} (h : OneLine b) : OneLine (putFields l b) := by
  induction l generalizing b with
  | nil => simpa only [putFields] using h
  | cons one rest ih => simp only [putFields]; exact ih (.value _ (((h.push (by decide)).put _).push (by decide)))

theorem OneLine.putIn {b : ByteArray} (h : OneLine b) (format : Format) (l : List (String × json.Value)) : OneLine (putIn format l b) := by
  cases format
  · exact .fields _ h
  · exact .members _ _ h
theorem OneLine.close {b : ByteArray} (h : OneLine b) (format : Format) : OneLine (close format b) := by
  cases format
  · exact h
  · exact h.push (by decide)
theorem Event.head_one (e : Event) (format : Format) (stamp : String) : OneLine (e.head format stamp) := by
  cases format <;> simp only [Event.head] <;> repeat' with_reducible first
    | exact OneLine.room _ | apply OneLine.key | apply OneLine.quote | apply OneLine.put | apply OneLine.push
  all_goals decide
/-- **Whatever stands in the values, a line is one line,** and has no sign in it that begins a new one or that a terminal obeys. -/
theorem Event.line_one (e : Event) (format : Format) (stamp : String) : OneLine (e.line format stamp) := ((e.head_one format stamp).putIn format _).close format

/-- Values that stand in several lines, and are written only once. If the format has changed since then, they are written anew. -/
structure Made where
  fields : List (String × json.Value)
  format : Format
  bytes : ByteArray
  one : OneLine bytes
def Made.of (fields : List (String × json.Value)) (format : Format) : Made := ⟨fields, format, putIn format fields .empty, OneLine.empty.putIn format fields⟩
def Made.nothing : Made := ⟨[], .text, .empty, .empty⟩
instance : Spread Made := ⟨(·.fields)⟩
def Made.put (m : Made) (format : Format) (b : ByteArray) : ByteArray := if m.format = format then b ++ m.bytes else putIn format m.fields b
/-- `e.line` with the values of `m` before its own. -/
def Event.lineWith (e : Event) (m : Made) (format : Format) (stamp : String) : ByteArray := close format (putIn format e.fields (m.put format (e.head format stamp)))
theorem Event.lineWith_one (e : Event) (m : Made) (format : Format) (stamp : String) : OneLine (e.lineWith m format stamp) := by
  refine OneLine.close (OneLine.putIn ?_ format _) format
  simp only [Made.put]; split
  · exact (e.head_one format stamp).append m.one
  · exact (e.head_one format stamp).putIn format _

/-! ## What waits to be written -/

structure State where
  settings : Settings := {}
  waiting : ByteArray := .empty
  /-- How many lines that is. -/
  lines : Nat := 0
  /-- Lines that came after there was no more room. Until the next piece is taken, all others are lost too, so that they are missing at one place. -/
  lost : Nat := 0
  /-- Lines that another thread writes just now, with those of which it only says that they are missing: if that is not written, nobody knows of them. `none`: nobody writes. So two never write at once. -/
  away : Option Nat := none
  /-- Lines of which nobody knows whether they were written, since there was an error. -/
  unsure : Nat := 0
  /-- Whether `keep` is there. -/
  kept : Bool := false
  /-- Whether the program wants a log: it has said `load` or `keep`. If not, nobody would write what libraries log. -/
  used : Bool := false
  /-- The second of the last line, and how it is written: lines often come in the same one. -/
  second : Nat := 0
  shown : String := "1970-01-01T00:00:00"

def stampOf (second : Nat) : String :=
  let t := date.utc second
  s!"{date.text t.date.year.toInt.toNat t.date.month.toNat t.date.day.toNat}T{digits.padded 2 t.time.hour.toNat}:{digits.padded 2 t.time.minute.toNat}:{digits.padded 2 t.time.second.toNat}"
def State.at (s : State) (milliseconds : Nat) : State :=
  if s.second == milliseconds / 1000 then s else { s with second := milliseconds / 1000, shown := stampOf (milliseconds / 1000) }
/-- After `at` with the same moment. -/
def State.stamp (s : State) (milliseconds : Nat) : String :=
  let digit (n : Nat) : Char := Char.ofNat (48 + n % 10)
  ((((s.shown.push '.').push (digit (milliseconds / 100))).push (digit (milliseconds / 10))).push (digit milliseconds)).push 'Z'

/-- The state is taken apart, so that `waiting` grows in place. -/
def State.push : State → ByteArray → State
  | ⟨settings, waiting, lines, lost, away, unsure, kept, used, second, shown⟩, line =>
    if lost = 0 ∧ waiting.size + line.size ≤ settings.most then ⟨settings, waiting ++ line, lines + 1, 0, away, unsure, kept, used, second, shown⟩
    else ⟨settings, waiting, lines, lost + 1, away, unsure, kept, used, second, shown⟩
/-- `line` makes the line, of the format and the moment. If there is no room, it is not made. -/
def State.addLine (s : State) (line : Format → String → ByteArray) (milliseconds : Nat) : State :=
  let s := s.at milliseconds
  if s.lost > 0 then { s with lost := s.lost + 1 } else
  let line := (line s.settings.format (s.stamp milliseconds)).push 10
  s.push line
def State.add (s : State) (e : Event) (milliseconds : Nat) : State := s.addLine e.line milliseconds

theorem State.push_fits (s : State) (line : ByteArray) (h : s.waiting.size ≤ s.settings.most) :
    (s.push line).waiting.size ≤ (s.push line).settings.most := by
  simp only [State.push]; split
  · simp only [ByteArray.size_append]; omega
  · exact h
theorem State.at_same (s : State) (n : Nat) : (s.at n).waiting = s.waiting ∧ (s.at n).settings = s.settings := by simp only [State.at]; split <;> simp
/-- What waits never gets longer than `most`. -/
theorem State.add_fits (s : State) (line : Format → String → ByteArray) (milliseconds : Nat) (h : s.waiting.size ≤ s.settings.most) :
    (s.addLine line milliseconds).waiting.size ≤ (s.addLine line milliseconds).settings.most := by
  have same := s.at_same milliseconds
  simp only [State.addLine]; split
  · simpa only [same.1, same.2] using h
  · exact State.push_fits _ _ (by simpa only [same.1, same.2] using h)
/-- Each line is there or counted as lost. -/
theorem State.add_counts (s : State) (line : Format → String → ByteArray) (milliseconds : Nat) :
    (s.addLine line milliseconds).lines + (s.addLine line milliseconds).lost = s.lines + s.lost + 1 := by
  have same : (s.at milliseconds).lines = s.lines ∧ (s.at milliseconds).lost = s.lost := by simp only [State.at]; split <;> simp
  simp only [State.addLine, State.push]; split
  · simp only [same.1, same.2]; omega
  · split <;> simp only [same.1, same.2] at * <;> omega

/-- What stands where lines are missing. It is there at each level. -/
def lostHere (n : Nat) : Event := { name := "log.lost", level := .warn, message := "more was logged than was written, and here so many lines are missing", fields := [("lines", shown n)] }
def unsureHere (n : Nat) : Event := { name := "log.unsure", level := .warn, message := "an error while writing: before this line up to so many are missing", fields := [("lines", shown n)] }
/-- All that waits, with what is to be said about lines that are missing. After an error the last line may have been cut off, so a new one begins. -/
def State.piece (s : State) (milliseconds : Nat) : ByteArray :=
  let say (e : Event) := (e.line s.settings.format (s.stamp milliseconds)).push 10
  let b := if s.unsure = 0 then s.waiting else (ByteArray.empty.push 10) ++ say (unsureHere s.unsure) ++ s.waiting
  if s.lost = 0 then b else b ++ say (lostHere s.lost)

tsu cell state : State := {}
/-- What stood in `.log.conf` when we last looked. -/
tsu cell seen : bytes := .empty
/-- How often there was something new for who waits: a line after there was none, or a piece that is written. They look at this and not at `state`, as all threads share what somebody waits for, and each use of that costs more. So `state` is only shared if something `apart` logs. -/
tsu cell changes : nat := 0

/-! ## What the parts of `tsu log` do -/

tsu update stir -> ok of changes := ok (changes + 1)
/-- **Say this first, then look at `state`, then wait with `stirred`.** What comes in between has changed the number, so it is not missed. -/
tsu function soFar -> ok (since : nat) reads changes := ok changes
tsu updateWhen stirred (since : nat) -> ok reads changes := if changes == since then wait else ok
tsu updateWhenBy stirredBy (since : nat) -> ok reads changes := if changes == since then wait else ok
tsu function on (name : text, level : nat) -> yes | no reads state := if (state.settings.least name).rank ≤ level then yes else no
/-- the same for what libraries log -/
tsu function onInLibrary (name : text, level : nat) -> yes | no reads state := if state.used && (state.settings.least name).rank ≤ level then yes else no
tsu function add (event : Event, milliseconds : nat) -> ok | first writes state :=
  if state.lines == 0 && state.lost == 0 then first (state.add event milliseconds) else ok (state.add event milliseconds)
/-- `tsu log accepted info "order accepted" (id : nat, user : text)` makes a part `accepted` that needs `id` and `user`. If its level is on, it adds a line, and it never waits. Its name in the line is that of the namespace and its own. The types of what it
takes need a `Shown`. A `log.Fields` stands there with all that is in it. -/
syntax (name := tsuLog) (docComment)? "tsu " &"log " ident ppSpace ident ppSpace str (ppSpace Core.tsuCtx)? : command

-- All in one part: each call of another one would cost about as much as to write the line.
open Lean in
set_option hygiene false in
macro_rules
  | `($[$_:docComment]? tsu log $x:ident $level:ident $message:str $[$needs:tsuCtx]?) => do
    let levels := ["trace", "debug", "info", "warn", "error"]
    let some rank := levels.idxOf? (level.getId.toString) | Macro.throwErrorAt level s!"there is no level '{level.getId}'. There are {", ".intercalate levels}"
    let fields ← match needs with
      | none => pure #[]
      | some n => match n with
        | `(Core.tsuCtx| ($vs,*)) => vs.getElems.mapM fun v => match v with
          | `(Core.tsuVar| $y:ident : $t:term) => pure (y, t)
          | _ => Macro.throwUnsupported
        | _ => Macro.throwUnsupported
    for ((y, _), i) in fields.zipIdx do
      let word := y.getId.toString
      if ["time", "level", "name", "message"].contains word then Macro.throwErrorAt y s!"each line has a '{word}' already. Take another name"
      if (fields.toList.take i).any (·.1.getId == y.getId) then Macro.throwErrorAt y s!"'{word}' is there twice"
    let whole := ((← Macro.getCurrNamespace) ++ x.getId).toString (escape := false)
    let name := Syntax.mkStrLit (if whole.startsWith "Tsunagi." then (whole.drop 8).toString else whole)
    let own ← `([$(fields.map fun (y, _) => Syntax.mkStrLit y.getId.toString),*])
    -- The second one last, so that it is `Shown` that is asked for if there is neither.
    let shown ← fields.foldrM (init := ← `(([] : List (String × Tsunagi.json.Value)))) fun (y, t) rest => withRef t
      `((by first | exact Tsunagi.log.spreadOver $own $y $rest | exact ($(Syntax.mkStrLit y.getId.toString), Tsunagi.log.shown $y) :: $rest))
    let on := mkIdent (if whole.startsWith "Tsunagi." then `Tsunagi.log.onInLibrary else `Tsunagi.log.on)
    let made := mkIdentFrom x (x.getId ++ `event)
    `(tsu function $made:ident $[$needs]? -> madeEvent (event : Tsunagi.log.Event) :=
        madeEvent { name := $name, level := $(mkIdentFrom level (`Tsunagi.log.Level ++ level.getId)):ident, message := $message, fields := $shown }
      tsu part $x:ident $[$needs]? -> ok
        $on:ident name=$name:str level=$(Syntax.mkNumLit (toString rank)):num
          | no => return ok
        $made:ident
        Tsunagi.clockMilliseconds
        Tsunagi.log.add
          | first => Tsunagi.log.stir
        return ok)

/-! ## Who writes -/

tsu function take (milliseconds : nat) -> some (data : bytes) | none | busy writes state :=
  if state.away.isSome then busy state
  else if state.lines == 0 && state.lost == 0 then none state
  else let s := state.at milliseconds
    some (s.piece milliseconds) { s with waiting := .empty, lines := 0, lost := 0, unsure := 0, away := Option.some (s.lines + s.lost + s.unsure) }
/-- Nobody gets a piece while another one is being written, so the pieces are written one after the other. -/
theorem take_alone (s : State) (milliseconds : Nat) (data : ByteArray) (h : (take.run milliseconds s).1 = .inl (data, ())) : s.away = none ∧ (take.run milliseconds s).2.1.1.away ≠ none := by
  simp only [take.run] at h ⊢
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i nobody some_
      rw [ite_eq_right nobody, ite_eq_right some_]
      exact ⟨by simpa using nobody, by simp⟩
tsu function wrote -> ok writes state := ok { state with away := .none }
tsu function failed -> ok writes state := ok { state with away := .none, unsure := state.unsure + state.away.getD 0 }
tsu function here -> ok writes state := ok { state with kept := true, used := true }
tsu function isKept -> yes | no reads state := if state.kept then yes else no
tsu function idle -> yes | no reads state := if state.lines == 0 && state.lost == 0 && state.away.isNone then yes else no
tsu part out (data : bytes) -> ok | failed apart
  write data=data
    | err => return failed
  return ok
/-- writes what waits, if nobody does so already -/
tsu part step -> ok | failed | none | busy
  clockMilliseconds
  take
    | none => return none
    | busy => return busy
  out
    | failed => log.failed; stir; return failed
  wrote
  stir
  return ok

/-! ## Settings: the file `.log.conf` in the directory where the program runs -/

tsu function configure (data : bytes) -> ok | bad (why : text) writes state, seen := match Settings.read data with
  | .ok settings => ok { state with settings } data
  | .error why => bad s!".log.conf: {why}" state data
tsu function isNew (data : bytes) -> yes | no reads seen := if seen == data then no else yes
tsu function unreadable (why : reason) -> ok (why : text) := ok s!".log.conf cannot be read: {why.text}"
tsu function wanted -> ok writes state := ok { state with used := true }

/-- takes the settings from `.log.conf`. Without such a file all stays as it is: lines of text from `info` on, and at most 8 MB that wait. `bad`: there is a mistake in it, and nothing has changed -/
tsu part load -> ok | bad (why : text)
  wanted
  loadFile name=".log.conf"
    | missing => return ok
    | err => unreadable; return bad
  configure
    | bad => return bad
  return ok

/-- other levels while the program runs, such as `info, shop.order=debug`. If `.log.conf` changes after that, what is in it counts -/
tsu function setLevels (levels : text) -> ok | bad (why : text) writes state := match state.settings.withLevels levels with
  | .ok settings => ok { state with settings }
  | .error why => bad why state

tsu log renewed info "there are new settings in .log.conf, which are used from now on"
tsu log notRenewed error "there is a mistake in .log.conf, so the settings from before stay" (why : text)
tsu log cannotStart error "cannot start" (why : text)

/-- looks every ten seconds whether `.log.conf` has changed. If there is a mistake in it, or no file any more, all stays as it is -/
tsu part watch -> never
  repeat
    after seconds=10
    sleepUntil
    loadFile name=".log.conf"
      | missing | err => continue
    isNew
      | no => continue
    configure
      | bad => notRenewed; continue
    renewed

/-- writes the lines, as long as the program runs, and takes new settings when `.log.conf` changes. It is for a task of its own: `split`, and there `log.keep` -/
tsu part keep -> never
  here
  split
    | new => watch
  -- Not an actor: in the first thread this has its turn when the others wait, so what they logged meanwhile is one piece. Another thread would be there at once, and each line would cost a `write` and the way there.
  repeat
    soFar
    step
      | ok => continue
      | none | busy => stirred
      -- What cannot be written now may be later, but not at once.
      | failed => afterMilliseconds milliseconds=100; sleepUntil

/-- ends the program when all lines are written, or after so many seconds if nobody reads them. Without `keep` it writes them itself, and then waits for the reader as long as it takes -/
tsu part exitWithin (status : nat, seconds : nat) -> never
  after deadline=last
  repeat
    soFar
    isKept
      | no =>
        step
          | ok => continue
          | none | failed => Tsunagi.exit
          | busy => stirredBy deadline=last
              | ok => continue
              | late => Tsunagi.exit
    idle
      | yes => Tsunagi.exit
    stirredBy deadline=last
      | late => Tsunagi.exit
/-- ends the program when all lines are written, or after five seconds if nobody reads them -/
tsu part exit (status : nat) -> never
  exitWithin seconds=5

open Lean in
/-- `tsu logged main` is `tsu main` with a log: it takes the settings from `.log.conf`, and a task of its own writes the lines. If there is a mistake in that file, it logs that and ends with the status 2. End it with `log.exit status=0`. -/
syntax (name := tsuLogged) (docComment)? "tsu " &"logged " &"main" (ppSpace Core.tsuCtx)? ppLine Core.tsuBlock : command
open Lean in
set_option hygiene false in
macro_rules
  | `($[$_:docComment]? tsu logged main%$x $[$needs:tsuCtx]? $b:tsuBlock) => do
    let l := match b with
      | `(Core.tsuBlock| $[$s]*) => s
      | _ => b.raw[0].getSepArgs.map (⟨·⟩)
    let begin ← `(Core.tsuBlock|
      Tsunagi.log.load
        | bad => Tsunagi.log.cannotStart; Tsunagi.log.exit status=2
      split
        | new => Tsunagi.log.keep)
    let first := match begin with
      | `(Core.tsuBlock| $[$s]*) => s
      | _ => begin.raw[0].getSepArgs.map (⟨·⟩)
    let all := first ++ l
    `(tsu main%$x $[$needs]?
        $[$all]*)

end Tsunagi.log
