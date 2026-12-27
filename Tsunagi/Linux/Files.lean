module
public import Tsunagi.Linux.Sys
/-! Whole files: read them, and replace them, also so that a power cut does no harm. Each comes with the proof
that it keeps to the table and leaves everything as it was: what it opens, it closes, whatever Linux answers. -/

@[expose] public section
namespace Tsunagi.Linux

/-- The most bytes in one `read` or `recv`. -/
def pieceMost : Nat := 65536
/-- The most that `readAll` reads. -/
def loadMost : Nat := 256 * 1024 * 1024

/-- How much to ask for. Never 0: then the end and an empty answer would look the same. -/
def piece (most : Nat) : UInt32 := .ofNat (max 1 (min most pieceMost))

/-- Reads to the end. Each piece has a byte at least, so `fuel` bytes need no more rounds. -/
def readRest (file : UInt32) (fuel : Nat) (all : ByteArray) : Talk (Except UInt32 ByteArray) :=
  match fuel with
  | 0 => .done (.error 27)  -- EFBIG
  | fuel + 1 => .call (.read file (piece pieceMost)) fun
    | .error e => .done (.error e)
    | .ok new => if new.isEmpty then .done (.ok all)
      else if all.size + new.size > loadMost then .done (.error 27)
      else readRest file fuel (all ++ new)

/-- The content of a regular file. `openFile` says which names are possible. -/
def readAll (name : ByteArray) (reach : Reach := .below) : Talk (Except UInt32 ByteArray) := do
  match ← (Call.openFile (name.push 0) reach).ask with
  | .error e => return .error e
  | .ok file =>
    let result ← match ← (Call.stat file).ask with
      | .ok (type, size) => if type == 0x8000 && size ≤ loadMost
          then readRest file (loadMost + 1) (.emptyWithCapacity size) else pure (.error 27)
      | .error e => pure (.error e)
    let _ ← (Call.close file).ask
    return result

def writeRest (file : UInt32) (bytes : ByteArray) (fuel written : Nat) : Talk (Except UInt32 Unit) :=
  if written ≥ bytes.size then .done (.ok ()) else
  match fuel with
  | 0 => .done (.error 5)  -- EIO
  | fuel + 1 => .call (.write file bytes (.ofNat written)) fun
    | .error e => .done (.error e)
    | .ok n => if n == 0 then .done (.error 5) else writeRest file bytes fuel (written + n.toNat)

/-- Waits until the disk knows the names in the directory where the program runs. -/
def syncNames : Talk (Except UInt32 Unit) := do
  match ← (Call.openFile (".".toUTF8.push 0)).ask with
  | .error e => return .error e
  | .ok here =>
    let result ← (Call.sync here).ask
    let _ ← (Call.close here).ask
    return result.map fun _ => ()

/-- Waits until the disk has what was written, if that worked. -/
def syncFile (file : UInt32) (disk : Bool) : Except UInt32 Unit → Talk (Except UInt32 Unit)
  | .ok _ => if disk then do return (← (Call.sync file).ask).map fun _ => () else .done (.ok ())
  | .error e => .done (.error e)

/-- Writes the file `new` and then gives it the name of the old one. With `disk` it is safe from power cuts:
the content is on the disk before the name, and the name before this ends. -/
def replaceVia (new name : String) (bytes : ByteArray) (disk : Bool) : Talk (Except UInt32 Unit) := do
  let new := new.toUTF8.push 0
  match ← (Call.create new).ask with
  | .error e => return .error e
  | .ok file =>
    let written ← syncFile file disk (← writeRest file bytes bytes.size 0)
    match ← (Call.close file).ask, written with
    | .error e, _ | .ok _, .error e => return .error e
    | .ok _, .ok _ => match ← (Call.rename new (name.toUTF8.push 0)).ask with
      | .ok _ => if disk then syncNames else return .ok ()
      | .error e => return .error e

/-! ## Directories -/

inductive Kind | file | directory | link | other deriving DecidableEq, Repr, Inhabited
/-- One thing in a directory. A name is bytes: Linux does not ask for more. -/
structure Entry where
  name : ByteArray
  kind : Kind
  deriving Inhabited

/-- Reads what getdents64 has written: for each name 8 bytes, 8 bytes, the length of all (2 bytes), the kind (1 byte),
and the name up to a zero byte. -/
def entriesIn (b : ByteArray) (fuel at_ : Nat) (out : List Entry) : List Entry :=
  match fuel with
  | 0 => out
  | fuel + 1 =>
    if at_ + 19 > b.size then out else
    let length := b[at_ + 16]!.toNat + 256 * b[at_ + 17]!.toNat
    if length == 0 then out else
    let name := b.extract (at_ + 19) (at_ + length)
    let name := name.extract 0 ((name.findIdx? (· == 0)).getD name.size)
    let kind := match b[at_ + 18]! with | 8 => .file | 4 => .directory | 10 => .link | _ => .other
    let hidden := name == ".".toUTF8 || name == "..".toUTF8
    entriesIn b fuel (at_ + length) (if hidden then out else ⟨name, kind⟩ :: out)

/-- Not more than some million names. -/
def listRest (dir : UInt32) (fuel : Nat) (all : List Entry) : Talk (Except UInt32 (List Entry)) :=
  match fuel with
  | 0 => .done (.error 27)
  | fuel + 1 => .call (.list dir) fun
    | .error e => .done (.error e)
    | .ok new => if new.isEmpty then .done (.ok all.reverse) else listRest dir fuel (entriesIn new new.size 0 all)

def listDir (name : ByteArray) (reach : Reach := .below) : Talk (Except UInt32 (List Entry)) := do
  match ← (Call.openDir (name.push 0) reach).ask with
  | .error e => return .error e
  | .ok dir =>
    let result ← listRest dir 10000 []
    let _ ← (Call.close dir).ask
    return result

/-- The directory of a path, and the name in it. -/
def splitPath (path : ByteArray) : ByteArray × ByteArray :=
  let l := path.data.toList.reverse
  let leaf := (l.takeWhile (· != 0x2f)).reverse
  let dir := ((l.dropWhile (· != 0x2f)).drop 1).reverse
  (if leaf.length == l.length then ".".toUTF8 else if dir.isEmpty then "/".toUTF8 else ⟨dir.toArray⟩, ⟨leaf.toArray⟩)

/-- Opens a directory, does something with it, and closes it. -/
def withDir {α : Type} (path : ByteArray) (reach : Reach) (f : UInt32 → Talk (Except UInt32 α)) : Talk (Except UInt32 α) := do
  match ← (Call.openDir (path.push 0) reach).ask with
  | .error e => return .error e
  | .ok dir =>
    let result ← f dir
    let _ ← (Call.close dir).ask
    return result

/-- Opens the directory of a path, and does something with the name in it. -/
def inDir {α : Type} (path : ByteArray) (reach : Reach) (f : UInt32 → (name : ByteArray) → isLeaf name = true → Talk (Except UInt32 α)) :
    Talk (Except UInt32 α) :=
  let (dir, leaf) := splitPath path
  if good : isLeaf (leaf.push 0) = true then withDir dir reach fun dir => f dir _ good
  else .done (.error 22)

def makeDir (path : ByteArray) (reach : Reach := .below) : Talk (Except UInt32 UInt32) :=
  inDir path reach fun dir name _ => (Call.makeDir dir name).ask
def remove (path : ByteArray) (directory : Bool) (reach : Reach := .below) : Talk (Except UInt32 UInt32) :=
  inDir path reach fun dir name _ => (Call.remove dir name directory).ask
/-- What has no name of its own, like `/` or `..`, is asked from inside. -/
def info (path : ByteArray) (reach : Reach := .below) : Talk (Except UInt32 Info) :=
  if isLeaf ((splitPath path).2.push 0) then inDir path reach fun dir name _ => (Call.info dir name).ask
  else withDir (if path.isEmpty then ".".toUTF8 else path) reach fun dir => (Call.info dir itself).ask
/-- A name that nobody else uses, or two threads that save the same file would write into each other. -/
def besides (name : String) (random : ByteArray) : String :=
  s!"{name}.{String.join (random.data.toList.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])}.new"
/-- Replaces a file as a whole: others see the old content or the new one. If it fails, nothing is left of the new one. -/
def replaceFile (name : String) (bytes : ByteArray) (disk : Bool) : Talk (Except UInt32 Unit) := do
  match ← (Call.random 4).ask with
  | .error e => return .error e
  | .ok random => match ← replaceVia (besides name random) name bytes disk with
    | .ok _ => return .ok ()
    | .error e => do let _ ← remove (besides name random).toUTF8 false .below; return .error e

def move (path new : ByteArray) (replace : Bool) (reach : Reach := .below) : Talk (Except UInt32 UInt32) :=
  inDir path reach fun dir name _ => inDir new reach fun to leaf _ => (Call.move dir name to leaf replace).ask

/-! ## Files that are read and written at any place -/

def readAtRest (file : UInt32) (fuel offset most : Nat) (all : ByteArray) : Talk (Except UInt32 ByteArray) :=
  if most == 0 then .done (.ok all) else
  match fuel with
  | 0 => .done (.error 5)
  | fuel + 1 => .call (.readAt file (piece most) (.ofNat offset)) fun
    | .error e => .done (.error e)
    | .ok new => if new.isEmpty then .done (.ok all) else readAtRest file fuel (offset + new.size) (most - new.size) (all ++ new)

def writeAtRest (file : UInt32) (bytes : ByteArray) (offset fuel written : Nat) : Talk (Except UInt32 Unit) :=
  if written ≥ bytes.size then .done (.ok ()) else
  match fuel with
  | 0 => .done (.error 5)
  | fuel + 1 => .call (.writeAt file bytes (.ofNat written) (.ofNat (offset + written))) fun
    | .error e => .done (.error e)
    | .ok n => if n == 0 then .done (.error 5) else writeAtRest file bytes offset fuel (written + n.toNat)

/-- All of it to descriptor 1. -/
def outputRest (bytes : ByteArray) (fuel written : Nat) : Talk (Except UInt32 Unit) :=
  if written ≥ bytes.size then .done (.ok ()) else
  match fuel with
  | 0 => .done (.error 5)
  | fuel + 1 => .call (.output bytes (.ofNat written)) fun
    | .error e => .done (.error e)
    | .ok n => if n == 0 then .done (.error 5) else outputRest bytes fuel (written + n.toNat)

/-! ## The proofs -/
set_option linter.unusedSimpArgs false
section
variable {k : Kernel}

theorem Kernel.set_same (k : Kernel) (fd : UInt32) (o : Option Open) : k.set fd o fd = o := by simp [Kernel.set]
theorem Kernel.set_twice (k : Kernel) (fd : UInt32) (a b : Option Open) : (k.set fd a).set fd b = k.set fd b := by
  funext x; simp only [Kernel.set]; split <;> rfl
theorem Kernel.set_other (k : Kernel) {fd x : UInt32} (o : Option Open) (h : x ≠ fd) : k.set fd o x = k x := by
  simp [Kernel.set, h]

theorem piece_pos (n : Nat) : (piece n != 0) = true := by
  have : (piece n).toNat ≠ 0 := by
    simp only [piece, pieceMost, UInt32.toNat_ofNat']; omega
  simp only [bne_iff_ne]; intro h; rw [h] at this; exact this rfl
theorem isName_push (b : ByteArray) : isName (b.push 0) = true := by
  cases b; simp [isName, ByteArray.push]

theorem readRest_safe {file : UInt32} {o : Open} (h : k file = some o) (p : o.phase = .file) (fuel : Nat) (all : ByteArray) :
    (readRest file fuel all).safe k fun _ k' => k' = k := by
  induction fuel generalizing all with
  | zero => simp [readRest]
  | succ fuel ih =>
    simp only [readRest, Talk.safe, may.eq_def, Kernel.is, h, Option.any_some, p, beq_self_eq_true, piece_pos,
      Bool.and_self, after.eq_def, failed, true_and, implies_true, and_true]
    intro new k' e
    split at e
    · cases e; split
      · rfl
      · split
        · rfl
        · exact ih _
    · cases e

theorem writeRest_safe {file : UInt32} {o : Open} (h : k file = some o) (p : o.phase = .newFile) (bytes : ByteArray)
    (fuel written : Nat) : (writeRest file bytes fuel written).safe k fun _ k' => k' = k := by
  induction fuel generalizing written with
  | zero => unfold writeRest; split <;> simp
  | succ fuel ih =>
    unfold writeRest
    split
    · rfl
    · simp only [Talk.safe, may.eq_def, Kernel.is, h, Option.any_some, p, beq_self_eq_true,
        after.eq_def, failed, true_and, implies_true, and_true]
      intro n k' e
      split at e
      · cases e; split
        · rfl
        · exact ih _
      · cases e

theorem change_at {fd : UInt32} {o : Open} (h : k fd = some o) (f : Open → Open) : k.change fd f = k.set fd (some (f o)) := by
  simp [Kernel.change, h]
theorem set_twice (fd : UInt32) (a b : Option Open) : (k.set fd a).set fd b = k.set fd b := by
  funext x; by_cases e : x = fd <;> simp [Kernel.set, e]
theorem set_set (k : Kernel) (fd : UInt32) (h : k fd = none) (o : Option Open) : (k.set fd o).set fd none = k := by
  funext x; by_cases e : x = fd <;> simp [Kernel.set, e, h]

theorem give_some {fd : UInt32} {o : Open} {k' : Kernel} (h : k.give fd o = some k') : k fd = none ∧ k' = k.set fd (some o) := by
  unfold Kernel.give at h; split at h
  · next n => cases h; exact ⟨by simpa using n, rfl⟩
  · cases h

theorem readAll_safe (name : ByteArray) (reach : Reach) : (readAll name reach).safe k fun _ k' => k' = k := by
  unfold readAll
  simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, true_and]
  refine ⟨fun fd k' e => ?_, fun e => rfl⟩
  obtain ⟨free, rfl⟩ := give_some e
  have at_ : (k.set fd (some { phase := .file })) fd = some { phase := .file } := Kernel.set_same ..
  simp only [Kernel.is, at_, Option.any_some, beq_self_eq_true, Bool.true_or, true_and, after.eq_def, failed]
  refine ⟨fun a k' e => ?_, fun e => ?_⟩
  · cases e
    split
    · simp only [Talk.safe_bind']
      exact Talk.safe_mono (readRest_safe at_ rfl _ _) fun r k' e => by
        subst e; simp [may.eq_def, Kernel.is, Phase.closable, at_, after.eq_def, failed, set_set k fd free]
    · simp [may.eq_def, Kernel.is, Phase.closable, at_, after.eq_def, failed, set_set k fd free]
  · simp [may.eq_def, Kernel.is, Phase.closable, at_, after.eq_def, failed, set_set k fd free]

theorem syncNames_safe : syncNames.safe k fun _ k' => k' = k := by
  unfold syncNames
  simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, true_and]
  refine ⟨fun fd k' e => ?_, fun e => rfl⟩
  obtain ⟨free, rfl⟩ := give_some e
  have at_ : (k.set fd (some { phase := .file })) fd = some { phase := .file } := Kernel.set_same ..
  simp [may.eq_def, Kernel.is, Phase.closable, at_, after.eq_def, failed, set_set k fd free]

theorem syncFile_safe {file : UInt32} {o : Open} (h : k file = some o) (p : o.phase = .newFile) (disk : Bool)
    (r : Except UInt32 Unit) : (syncFile file disk r).safe k fun _ k' => k' = k := by
  cases r <;> cases disk <;> simp [syncFile, may.eq_def, Kernel.is, h, p, after.eq_def, failed]

theorem replaceVia_safe (new name : String) (bytes : ByteArray) (disk : Bool) : (replaceVia new name bytes disk).safe k fun _ k' => k' = k := by
  unfold replaceVia
  simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, true_and]
  refine ⟨fun fd k' e => ?_, fun e => rfl⟩
  obtain ⟨free, rfl⟩ := give_some e
  have at_ : (k.set fd (some { phase := .newFile })) fd = some { phase := .newFile } := Kernel.set_same ..
  refine Talk.safe_mono (writeRest_safe at_ rfl _ _ _) fun written k' e => ?_
  subst e
  refine Talk.safe_mono (syncFile_safe at_ rfl disk written) fun good k' e => ?_
  subst e
  refine ⟨by simp [may.eq_def, Kernel.is, Phase.closable, at_], fun a k' e => ?_, fun e => ?_⟩
  · cases e
    cases good
    · simp [set_set k fd free]
    · simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, Bool.and_self, after.eq_def, failed, set_set k fd free, true_and]
      refine ⟨fun _ _ e => ?_, fun _ => rfl⟩
      cases e; split
      · exact syncNames_safe
      · rfl
  · simp [failed, set_set k fd free]
end

section
variable {k : Kernel}

theorem listRest_safe {dir : UInt32} {o : Open} (h : k dir = some o) (p : o.phase = .dir) (fuel : Nat) (all : List Entry) :
    (listRest dir fuel all).safe k fun _ k' => k' = k := by
  induction fuel generalizing all with
  | zero => simp [listRest]
  | succ fuel ih =>
    simp only [listRest, Talk.safe, may.eq_def, Kernel.is, h, Option.any_some, p, beq_self_eq_true, after.eq_def, failed, true_and, implies_true, and_true]
    intro new k' e; cases e; split
    · rfl
    · exact ih _

theorem listDir_safe (name : ByteArray) (reach : Reach) : (listDir name reach).safe k fun _ k' => k' = k := by
  unfold listDir
  simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, true_and]
  refine ⟨fun fd k' e => ?_, fun e => rfl⟩
  obtain ⟨free, rfl⟩ := give_some e
  exact Talk.safe_mono (listRest_safe (Kernel.set_same ..) rfl _ _) fun r k' e => by
    subst e; simp [may.eq_def, Kernel.is, Kernel.set_same, Phase.closable, after.eq_def, failed, set_set k fd free]

theorem withDir_safe {α : Type} (path : ByteArray) (reach : Reach) (f : UInt32 → Talk (Except UInt32 α))
    (safe : ∀ dir, k dir = none → (f dir).safe (k.set dir (some { phase := .dir })) fun _ k' => k' = k.set dir (some { phase := .dir })) :
    (withDir path reach f).safe k fun _ k' => k' = k := by
  unfold withDir
  simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, true_and]
  refine ⟨fun fd k' e => ?_, fun e => rfl⟩
  obtain ⟨free, rfl⟩ := give_some e
  exact Talk.safe_mono (safe fd free) fun r k' e => by
    subst e; simp [may.eq_def, Kernel.is, Kernel.set_same, Phase.closable, after.eq_def, failed, set_set k fd free]

theorem inDir_safe {α : Type} (path : ByteArray) (reach : Reach) (f : UInt32 → (name : ByteArray) → isLeaf name = true → Talk (Except UInt32 α))
    (safe : ∀ dir name good, k dir = none → (f dir name good).safe (k.set dir (some { phase := .dir })) fun _ k' => k' = k.set dir (some { phase := .dir })) :
    (inDir path reach f).safe k fun _ k' => k' = k := by
  unfold inDir
  dsimp only
  split
  · exact withDir_safe _ _ _ fun dir free => safe dir _ _ free
  · rfl

theorem makeDir_safe (path : ByteArray) (reach : Reach) : (makeDir path reach).safe k fun _ k' => k' = k :=
  inDir_safe path reach _ fun dir name good _ => by simp [may.eq_def, Kernel.is, Kernel.set_same, good, after.eq_def, failed]
theorem remove_safe (path : ByteArray) (directory : Bool) (reach : Reach) : (remove path directory reach).safe k fun _ k' => k' = k :=
  inDir_safe path reach _ fun dir name good _ => by simp [may.eq_def, Kernel.is, Kernel.set_same, good, after.eq_def, failed]
theorem replaceFile_safe (name : String) (bytes : ByteArray) (disk : Bool) : (replaceFile name bytes disk).safe k fun _ k' => k' = k := by
  unfold replaceFile
  simp only [Talk.safe_bind', Call.safe_ask]
  refine ⟨by simp [may.eq_def], fun random k' e => ?_, fun _ => rfl⟩
  simp only [after.eq_def] at e
  split at e <;> cases e
  refine Talk.safe_mono (replaceVia_safe _ _ _ _) fun r k' e => ?_
  subst e
  cases r with
  | ok _ => rfl
  | error e =>
    simp only [Talk.safe_bind']
    exact Talk.safe_mono (remove_safe _ _ _) fun _ _ e => e
theorem info_safe (path : ByteArray) (reach : Reach) : (info path reach).safe k fun _ k' => k' = k := by
  unfold info; split
  · exact inDir_safe path reach _ fun dir name good _ => by simp [may.eq_def, Kernel.is, Kernel.set_same, good, after.eq_def, failed]
  · exact withDir_safe _ _ _ fun dir _ => by simp [may.eq_def, Kernel.is, Kernel.set_same, after.eq_def, failed]
theorem move_safe (path new : ByteArray) (replace : Bool) (reach : Reach) : (move path new replace reach).safe k fun _ k' => k' = k :=
  inDir_safe path reach _ fun dir name good _ => inDir_safe new reach _ fun to leaf good' free => by
    have ne : dir ≠ to := by rintro rfl; simp [Kernel.set_same] at free
    simp [may.eq_def, Kernel.is, Kernel.set_same, Kernel.set_other _ _ ne, good, good', after.eq_def, failed]

theorem readAtRest_safe {file : UInt32} {o : Open} (h : k file = some o) (p : o.phase = .data) (fuel offset most : Nat) (all : ByteArray) :
    (readAtRest file fuel offset most all).safe k fun _ k' => k' = k := by
  induction fuel generalizing offset most all with
  | zero => unfold readAtRest; split <;> simp
  | succ fuel ih =>
    unfold readAtRest
    split
    · rfl
    simp only [Talk.safe, may.eq_def, Kernel.is, h, Option.any_some, p, beq_self_eq_true, piece_pos,
      Bool.and_self, after.eq_def, failed, true_and, implies_true, and_true]
    intro new k' e
    split at e
    · cases e; split
      · rfl
      · exact ih _ _ _
    · cases e

theorem writeAtRest_safe {file : UInt32} {o : Open} (h : k file = some o) (p : o.phase = .data) (bytes : ByteArray)
    (offset fuel written : Nat) : (writeAtRest file bytes offset fuel written).safe k fun _ k' => k' = k := by
  induction fuel generalizing written with
  | zero => unfold writeAtRest; split <;> simp
  | succ fuel ih =>
    unfold writeAtRest
    split
    · rfl
    · simp only [Talk.safe, may.eq_def, Kernel.is, h, Option.any_some, p, beq_self_eq_true,
        after.eq_def, failed, true_and, implies_true, and_true]
      intro n k' e
      split at e
      · cases e; split
        · rfl
        · exact ih _
      · cases e

theorem outputRest_safe (bytes : ByteArray) (fuel written : Nat) : (outputRest bytes fuel written).safe k fun _ k' => k' = k := by
  induction fuel generalizing written with
  | zero => unfold outputRest; split <;> simp
  | succ fuel ih =>
    unfold outputRest
    split
    · rfl
    · simp only [Talk.safe, may.eq_def, after.eq_def, failed, true_and, implies_true, and_true]
      intro n k' e
      split at e
      · cases e; split
        · rfl
        · exact ih _
      · cases e
end

/-- A talk with its proof: it only makes calls that it may make, and leaves everything that is open as it was.
Such talks can follow each other without a new proof. -/
structure Checked (α : Type) where
  talk : Talk α
  safe : ∀ k, talk.safe k fun _ k' => k' = k

namespace Checked
instance : Monad Checked where
  pure a := ⟨pure a, fun _ => rfl⟩
  bind t f := ⟨t.talk >>= fun a => (f a).talk, fun k =>
    Talk.safe_bind'.2 (Talk.safe_mono (t.safe k) fun a _ e => e ▸ (f a).safe k)⟩
/-- Does it. `Talk.run` does the same for a talk that has no proof. -/
def run {α : Type} (t : Checked α) : BaseIO α := t.talk.run
end Checked

/-- The content of a regular file of at most 256 MB. With `below`, the name must lead to a file in or below the directory
where the program runs, and so it is with all that follow. -/
def readFile (name : String) (reach : Reach := .below) : Checked (Except Reason ByteArray) :=
  return (← (⟨readAll name.toUTF8 reach, fun _ => readAll_safe _ _⟩ : Checked _)).mapError .of
/-- Replaces a file as a whole: others see the old content or the new one. `disk`: when this says `ok`, a power
cut cannot undo it. Only for files of the program itself: nobody else can read them afterwards. For others there is `replace`. -/
def saveFile (name : String) (bytes : ByteArray) (disk : Bool := false) : Checked (Except Reason Unit) :=
  return (← (⟨replaceFile name bytes disk, fun _ => replaceFile_safe name bytes disk⟩ : Checked _)).mapError .of
/-- What is in a directory. An empty path is the one where the program runs. -/
def list (path : String) (reach : Reach := .below) : Checked (Except Reason (List Entry)) :=
  let path := if path.isEmpty then ".".toUTF8 else path.toUTF8
  return (← (⟨listDir path reach, fun _ => listDir_safe path _⟩ : Checked _)).mapError .of
def makeDirectory (path : String) (reach : Reach := .below) : Checked (Except Reason Unit) :=
  return (← (⟨makeDir path.toUTF8 reach, fun _ => makeDir_safe _ _⟩ : Checked _)).mapError .of |>.map fun _ => ()
def removeFile (path : String) (reach : Reach := .below) : Checked (Except Reason Unit) :=
  return (← (⟨remove path.toUTF8 false reach, fun _ => remove_safe _ _ _⟩ : Checked _)).mapError .of |>.map fun _ => ()
/-- Only an empty one. -/
def removeDirectory (path : String) (reach : Reach := .below) : Checked (Except Reason Unit) :=
  return (← (⟨remove path.toUTF8 true reach, fun _ => remove_safe _ _ _⟩ : Checked _)).mapError .of |>.map fun _ => ()
def fileInfo (path : String) (reach : Reach := .below) : Checked (Except Reason Info) :=
  return (← (⟨info path.toUTF8 reach, fun _ => info_safe _ _⟩ : Checked _)).mapError .of
/-- Without `replace` nothing is overwritten. -/
def moveFile (path new : String) (replace : Bool := false) (reach : Reach := .below) : Checked (Except Reason Unit) :=
  return (← (⟨move path.toUTF8 new.toUTF8 replace reach, fun _ => move_safe _ _ _ _⟩ : Checked _)).mapError .of |>.map fun _ => ()
end Tsunagi.Linux
