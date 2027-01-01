module
public import TsunagiHttp
/-! A library that counts paths, and keeps the counts in a file. It has a cell, functions, and proofs about them. -/

@[expose] public section
namespace counts
open Tsunagi http

structure Counts where
  rows : List (ByteArray × Nat) := []
  others : Nat := 0

def most : Nat := 1000
/-- Longer paths are counted with the others. -/
def longPath : Nat := 200

/-- Adds one to the row of this path, if it has one. -/
def bump (path : ByteArray) : List (ByteArray × Nat) → Option (List (ByteArray × Nat))
  | [] => none
  | (p, n) :: rest => if p == path then some ((p, n + 1) :: rest) else (bump path rest).map ((p, n) :: ·)

def Counts.add (path : ByteArray) (c : Counts) : Counts :=
  if longPath < path.size then { c with others := c.others + 1 } else
  match bump path c.rows with
  | some rows => { c with rows }
  | none => if c.rows.length < most then { c with rows := (path, 1) :: c.rows }
    else { c with others := c.others + 1 }

def sum (rows : List (ByteArray × Nat)) : Nat := (rows.map (·.2)).sum
def Counts.total (c : Counts) : Nat := sum c.rows + c.others

theorem bump_sum {path rows new} (h : bump path rows = some new) :
    sum new = sum rows + 1 ∧ new.length = rows.length := by
  induction rows generalizing new with
  | nil => simp [bump] at h
  | cons row rest ih =>
    simp only [bump] at h
    split at h
    · cases h; simp [sum]; omega
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, found, rfl⟩ := h
      have := ih found
      simp [sum] at this ⊢; omega

/-- No request is lost, and none is counted twice. -/
theorem Counts.add_total (path : ByteArray) (c : Counts) : (c.add path).total = c.total + 1 := by
  simp only [Counts.add]
  split
  · simp only [Counts.total]; omega
  split
  · have := (bump_sum (by assumption)).1; simp only [Counts.total]; omega
  · split <;> simp [Counts.total, sum] <;> omega

/-- What always holds for the memory, so that it stays small. -/
def Counts.Fits (c : Counts) : Prop := c.rows.length ≤ most ∧ ∀ row ∈ c.rows, row.1.size ≤ longPath

theorem bump_paths {path rows new} (h : bump path rows = some new) :
    new.map (·.1) = rows.map (·.1) := by
  induction rows generalizing new with
  | nil => simp [bump] at h
  | cons row rest ih =>
    simp only [bump] at h
    split at h
    · cases h; simp
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, found, rfl⟩ := h
      simp [ih found]

theorem Counts.empty_fits : ({} : Counts).Fits := by simp [Counts.Fits]

theorem Counts.add_fits (path : ByteArray) (c : Counts) (h : c.Fits) : (c.add path).Fits := by
  simp only [Counts.add]
  split
  · exact h
  split
  · rename_i rows found
    refine ⟨by have := (bump_sum found).2; have := h.1; simp only; omega, fun row m => ?_⟩
    have : row.1 ∈ c.rows.map (·.1) := bump_paths found ▸ List.mem_map_of_mem m
    obtain ⟨old, there, same⟩ := List.mem_map.mp this
    exact same ▸ h.2 old there
  · split
    · refine ⟨by simp only [List.length_cons]; omega, fun row m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · simp only; omega
      · exact h.2 row m
    · exact h

/-- How many bytes the rows take, about. -/
def Counts.bytes (c : Counts) : Nat := (c.rows.map fun row => row.1.size + 8).sum

theorem Counts.bytes_fit {c : Counts} (h : c.Fits) : c.bytes ≤ most * (longPath + 8) := by
  have all : ∀ rows : List (ByteArray × Nat), (∀ row ∈ rows, row.1.size ≤ longPath) →
      (rows.map fun row => row.1.size + 8).sum ≤ rows.length * (longPath + 8) := by
    intro rows
    induction rows with
    | nil => simp
    | cons row rest ih =>
      intro short
      have a := short row (by simp)
      have b := ih fun r m => short r (by simp [m])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega
  exact Nat.le_trans (all c.rows h.2) (Nat.mul_le_mul_right _ h.1)

/-! ## The file: first `others`, then a line for each row, with the last digit of each number first. -/

def digits (n : Nat) : List UInt8 :=
  if n < 10 then [.ofNat (48 + n)] else .ofNat (48 + n % 10) :: digits (n / 10)
termination_by n
decreasing_by omega

def digitOf (c : UInt8) : Option Nat := if 48 ≤ c && c ≤ 57 then some (c.toNat - 48) else none

def value : List UInt8 → Option Nat
  | [] => none
  | [c] => digitOf c
  | c :: rest => do return (← digitOf c) + 10 * (← value rest)

/-- What comes before the first `sep`, and what comes after. -/
def cut (sep : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | c :: rest => if c = sep then some ([], rest) else (cut sep rest).map fun (a, b) => (c :: a, b)

def line (row : ByteArray × Nat) : List UInt8 :=
  digits row.2 ++ 0x20 :: (encode row.1.data.toList ++ [0x0a])

def save (c : Counts) : List UInt8 := digits c.others ++ 0x0a :: c.rows.flatMap line

def readRows : Nat → List UInt8 → Option (List (ByteArray × Nat))
  | _, [] => some []
  | 0, _ => none
  | k + 1, bytes => do
    let (l, rest) ← cut 0x0a bytes
    let (n, path) ← cut 0x20 l
    return (⟨(← decode path).toArray⟩, ← value n) :: (← readRows k rest)

def load (bytes : ByteArray) : Option Counts := do
  let (others, rest) ← cut 0x0a bytes.data.toList
  let rows ← readRows rest.length rest
  if rows.length ≤ most ∧ ∀ row ∈ rows, row.1.size ≤ longPath then some ⟨rows, ← value others⟩ else none

theorem digitOf_digit : ∀ k : Fin 10, digitOf (.ofNat (48 + k)) = some k.val := by decide

theorem digits_ne (n : Nat) : digits n ≠ [] := by unfold digits; split <;> simp

theorem value_digits (n : Nat) : value (digits n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digits
    split
    · exact digitOf_digit ⟨n, by omega⟩
    · have a := digitOf_digit ⟨n % 10, by omega⟩
      have b := ih (n / 10) (by omega)
      cases h : digits (n / 10) with
      | nil => exact absurd h (digits_ne _)
      | cons c rest =>
        rw [h] at b
        simp only at a
        simp only [value, a, b, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq]
        omega

theorem digit_plain : ∀ k : Fin 10, UInt8.ofNat (48 + k) ≠ 0x0a ∧ UInt8.ofNat (48 + k) ≠ 0x20 := by
  decide

theorem digits_plain (n : Nat) : 0x0a ∉ digits n ∧ 0x20 ∉ digits n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digits
    split
    · have := digit_plain ⟨n, by omega⟩
      exact ⟨by simpa using this.1.symm, by simpa using this.2.symm⟩
    · have a := digit_plain ⟨n % 10, by omega⟩
      have b := ih (n / 10) (by omega)
      simp only [List.mem_cons, not_or]
      exact ⟨⟨a.1.symm, b.1⟩, a.2.symm, b.2⟩

theorem hex_plain : ∀ n : Fin 256, hex.large (UInt8.ofNat n / 16) ≠ 0x0a ∧ hex.large (UInt8.ofNat n % 16) ≠ 0x0a := by
  decide +kernel

theorem encode_plain (l : List UInt8) : 0x0a ∉ encode l := by
  induction l with
  | nil => simp [encode]
  | cons c rest ih =>
    have := hex_plain ⟨c.toNat, c.toNat_lt⟩
    simp only [UInt8.ofNat_toNat] at this
    simp [encode, ih, this.1.symm, this.2.symm]

theorem cut_append {sep : UInt8} {a b : List UInt8} (h : sep ∉ a) :
    cut sep (a ++ sep :: b) = some (a, b) := by
  induction a with
  | nil => simp [cut]
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at h
    simp [cut, ih h.2, Ne.symm h.1]

theorem readRows_lines (rows : List (ByteArray × Nat)) (k : Nat) (enough : rows.length ≤ k) :
    readRows k (rows.flatMap line) = some rows := by
  induction rows generalizing k with
  | nil => cases k <;> simp [readRows]
  | cons row rest ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      have split1 : (row :: rest).flatMap line
          = (digits row.2 ++ 0x20 :: encode row.1.data.toList) ++ 0x0a :: rest.flatMap line := by
        simp [line]
      have no : 0x0a ∉ digits row.2 ++ 0x20 :: encode row.1.data.toList := by
        simp [(digits_plain row.2).1, encode_plain]
      have some_ : (digits row.2 ++ 0x20 :: encode row.1.data.toList) ++ 0x0a :: rest.flatMap line ≠ [] := by
        simp
      rw [split1]
      unfold readRows
      split
      · exact absurd (by assumption) some_
      · contradiction
      · rename_i k' e _
        cases e
        rw [cut_append no]
        simp [cut_append (digits_plain row.2).2, decode_encode, value_digits,
          ih k (by simpa using enough)]

theorem lines_length (rows : List (ByteArray × Nat)) : rows.length ≤ (rows.flatMap line).length := by
  induction rows with
  | nil => simp
  | cons row rest ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, line] at *; omega

theorem load_fits {bytes : ByteArray} {c : Counts} (h : load bytes = some c) : c.Fits := by
  simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, rows, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    cases h; assumption
  · cases h

/-- What is saved can be loaded, and is the same. -/
theorem load_save (c : Counts) (h : c.Fits) : load ⟨(save c).toArray⟩ = some c := by
  have fits : c.rows.length ≤ most ∧ ∀ row ∈ c.rows, row.1.size ≤ longPath := h
  simp only [load, save, cut_append (digits_plain c.others).1, readRows_lines _ _ (lines_length c.rows),
    value_digits, Option.bind_eq_bind, Option.bind_some, ite_eq_left fits]

def saveSteps : Nat := 1000000

/-- `save` below pays this. It is always enough, so the counts never cease to be saved. -/
theorem saving_enough (c : Counts) (h : c.Fits) : c.bytes * 4 ≤ saveSteps := by
  have := Counts.bytes_fit h; simp only [most, longPath, saveSteps] at *; omega

/-- The path as the client wrote it. Bytes that could be markup or end the line become `%XX`. -/
def show_ (path : ByteArray) : String :=
  String.join (path.toList.map fun c =>
    if 0x21 ≤ c && c ≤ 0x7e && !"<>&\"'".toUTF8.toList.contains c then (Char.ofNat c.toNat).toString
    else String.ofList ((encode [c]).map fun d => Char.ofNat d.toNat))

/-- always `Counts.Fits`, so it stays small -/
tsu cell table : Counts := {}
/-- How often it was changed, and how many of these changes are in the file. -/
tsu cell changes : nat := 0
tsu cell saved : nat := 0

tsu function add (path : path) -> ok (change : nat) writes table, changes steps 1000000 :=
  do
    Work.spend ((min path.1.size longPath + 8) * table.rows.length)
    return ok (changes + 1) (table.add path.1) (changes + 1)

tsu function write -> ok (data : bytes) reads table steps 1000000 :=
  do
    Work.spend (table.bytes * 4)
    return ok ⟨(save table).toArray⟩

tsu function read (data : bytes) -> ok | malformed writes table :=
  match load data with | some t => ok t | none => malformed table

tsu function text -> ok (text : text) reads table steps 1000000 :=
  do
    Work.spend (table.bytes * 4)
    let rows := table.rows.mergeSort fun a b => a.2 ≥ b.2
    return ok (String.join (rows.map fun (p, n) => s!"{n} {show_ p}\n") ++ s!"{table.others} (others)\n{table.total} (total)\n")

/-- waits until there is a change that is not in the file -/
tsu updateWhen another (change : nat) -> ok (change : nat) reads changes := if changes == change then wait else ok changes
tsu update isSaved (change : nat) -> ok of saved := ok change
tsu updateWhen hasFile (change : nat) -> ok reads saved := if change ≤ saved then ok else wait
tsu function none_ -> ok (change : nat) := ok 0
/-- The only task that writes, and always the newest counts. If everybody wrote, older ones could be the last. -/
tsu part keeper (name : ownFile) -> never
  none_
  repeat
    another
    write
      | tooLong => isSaved; continue
    saveFile
      | ok | err => isSaved; continue

/-- counts the path, and waits until that is saved; the caller goes on even if it fails. Only after `load` -/
tsu part count (path : path) -> done
  add
    | tooLong => return done
  hasFile
  return done

/-- reads the counts at the start; and keeps them there from then on. After `failed` the program has to end, or `count` would overwrite a file that made no sense -/
tsu part load (name : ownFile) -> done | failed
  loadFile
    | missing => keeper.spawn; return done
    | err => return failed
  read
    | malformed => return failed
  keeper.spawn
  return done

end counts
