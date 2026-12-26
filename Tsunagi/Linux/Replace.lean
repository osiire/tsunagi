module
public import Tsunagi.Linux.Files
/-! Replaces a file at any place, as an editor or a tool should do it: others see the old content or the new one, and
who may read it stays as it was. -/

@[expose] public section
namespace Tsunagi.Linux

/-- Who may read the new file: whoever could read the old one. `none`: there was none. Only a regular file is replaced. A
link would be lost, and then others would go on with the file behind it. -/
def modeLike : Except UInt32 Info → Except UInt32 (Option UInt32)
  | .ok i => if i.type == 0x8000 then .ok (some (i.mode &&& 0o777)) else if i.type == 0xa000 then .error 40 else if i.type == 0x4000 then .error 21 else .error 22
  | .error e => if e == 2 then .ok none else .error e

def fill (file : UInt32) (mode : Option UInt32) (bytes : ByteArray) (disk : Bool) : Talk (Except UInt32 Unit) := do
  let allowed ← match mode with | some m => (Call.setMode file m).ask | none => pure (.ok 0)
  match allowed with
  | .error e => return .error e
  | .ok _ => syncFile file disk (← writeRest file bytes bytes.size 0)

/-- Writes `new`, and gives it the name `old`. If something fails, nothing is left of it. -/
def replaceIn (dir : UInt32) (old new : ByteArray) (bytes : ByteArray) (disk : Bool) : Talk (Except UInt32 Unit) := do
  match modeLike (← (Call.info dir old).ask) with
  | .error e => return .error e
  | .ok mode => match ← (Call.createIn dir new (mode.getD 0o666)).ask with
    | .error e => return .error e
    | .ok file =>
      let written ← fill file mode bytes disk
      let closed ← (Call.close file).ask
      let moved ← match closed, written with
        | .ok _, .ok _ => (Call.move dir new dir old true).ask
        | .error e, _ | .ok _, .error e => pure (.error e)
      match moved with
      | .error e => do let _ ← (Call.remove dir new false).ask; return .error e
      | .ok _ => if disk then return (← (Call.sync dir).ask).map fun _ => () else return .ok ()

/-- A name that nobody else uses, so that two programs can replace the same file. -/
def newName (random : ByteArray) : ByteArray :=
  (".tsunagi-" ++ String.join (random.data.toList.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])).toUTF8.push 0

def replaceAt (path bytes : ByteArray) (disk : Bool) (reach : Reach) : Talk (Except UInt32 Unit) := do
  match ← (Call.random 8).ask with
  | .error e => return .error e
  | .ok random =>
    if _good : isLeaf (newName random) = true then inDir path reach fun dir name _ => replaceIn dir name (newName random) bytes disk
    else return .error 22

/-! ## The proof -/
set_option linter.unusedSimpArgs false
section
variable {k : Kernel}

theorem fill_safe {file : UInt32} {o : Open} (h : k file = some o) (p : o.phase = .newFile) (mode : Option UInt32) (bytes : ByteArray) (disk : Bool) :
    (fill file mode bytes disk).safe k fun _ k' => k' = k := by
  have rest : (writeRest file bytes bytes.size 0).safe k fun r k' => (syncFile file disk r).safe k' fun _ k' => k' = k :=
    Talk.safe_mono (writeRest_safe h p _ _ _) fun r k' e => by subst e; exact syncFile_safe h p disk r
  unfold fill
  cases mode with
  | none => rw [Talk.safe_bind']; exact Talk.safe_bind'.2 rest
  | some m =>
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, h, Option.any_some, p, beq_self_eq_true, Bool.true_or, after.eq_def, failed, true_and]
    exact ⟨fun _ _ e => by cases e; exact rest, fun _ => rfl⟩

theorem replaceIn_safe {dir : UInt32} {o : Open} (h : k dir = some o) (p : o.phase = .dir) {old new : ByteArray}
    (good : isLeaf old = true) (good' : isLeaf new = true) (bytes : ByteArray) (disk : Bool) :
    (replaceIn dir old new bytes disk).safe k fun _ k' => k' = k := by
  have mine : k.is dir (·.phase == .dir) = true := by simp [Kernel.is, h, p]
  have undo (e : UInt32) : ((Call.remove dir new false).ask >>= fun _ => (pure (.error e) : Talk (Except UInt32 Unit))).safe k fun _ k' => k' = k := by
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, mine, good', Bool.and_self, after.eq_def, failed, true_and]
    exact ⟨fun _ _ e => by cases e; rfl, fun _ => rfl⟩
  unfold replaceIn
  simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, mine, good, Bool.true_or, Bool.and_self, after.eq_def, failed, true_and]
  have main (i : Except UInt32 Info) : (match modeLike i with
      | .error e => (return .error e : Talk (Except UInt32 Unit))
      | .ok mode => do match ← (Call.createIn dir new (mode.getD 0o666)).ask with
        | .error e => return .error e
        | .ok file =>
          let written ← fill file mode bytes disk
          let closed ← (Call.close file).ask
          let moved ← match closed, written with
            | .ok _, .ok _ => (Call.move dir new dir old true).ask
            | .error e, _ | .ok _, .error e => pure (.error e)
          match moved with
          | .error e => do let _ ← (Call.remove dir new false).ask; return .error e
          | .ok _ => if disk then return (← (Call.sync dir).ask).map fun _ => () else return .ok ()).safe k fun _ k' => k' = k := by
    split
    · rfl
    next mode _ =>
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, mine, good', Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun file k' e => ?_, fun _ => rfl⟩
    obtain ⟨free, rfl⟩ := give_some e
    have at_ : (k.set file (some { phase := .newFile })) file = some { phase := .newFile } := Kernel.set_same ..
    refine Talk.safe_mono (fill_safe at_ rfl mode bytes disk) fun written k' e => ?_
    subst e
    refine ⟨by simp [may.eq_def, Kernel.is, Phase.closable, at_], fun a k' e => ?_, fun e => ?_⟩
    · cases e
      simp only [set_set k file free]
      cases written with
      | error e => exact undo e
      | ok _ =>
        simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, mine, good, good', Bool.and_self, after.eq_def, failed, true_and]
        refine ⟨fun _ _ e => ?_, fun _ => ⟨fun _ _ e => by cases e; rfl, fun _ => rfl⟩⟩
        cases e; split
        · simp [may.eq_def, Kernel.is, h, p, after.eq_def, failed]
        · rfl
    · simp only [set_set k file free]
      exact undo e
  exact ⟨fun _ _ e => by cases e; exact main _, fun e => main _⟩

theorem replaceAt_safe (path bytes : ByteArray) (disk : Bool) (reach : Reach) : (replaceAt path bytes disk reach).safe k fun _ k' => k' = k := by
  unfold replaceAt
  simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed]
  refine ⟨rfl, fun random k' e => ?_, fun _ => rfl⟩
  split at e <;> cases e
  split
  next good' => exact inDir_safe _ _ _ fun dir name good _ => replaceIn_safe (Kernel.set_same ..) rfl good good' _ _
  · rfl
end

/-- Replaces a file at any place, or makes a new one. A link is refused. `disk` as with `saveFile`. -/
def replace (path : String) (bytes : ByteArray) (disk : Bool := false) (reach : Reach := .anywhere) : Checked (Except Reason Unit) :=
  return (← (⟨replaceAt path.toUTF8 bytes disk reach, fun _ => replaceAt_safe _ _ _ _⟩ : Checked _)).mapError .of
end Tsunagi.Linux
