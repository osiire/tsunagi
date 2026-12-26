import Tsunagi.Linux
open Tsunagi.Linux

/-- Adds a line to a file. No proof is needed: it is made of parts that have one. -/
def addLine (name line : String) : Checked (Except Reason Nat) := do
  let old := match ← readFile name with | .ok b => b | .error _ => .empty
  match ← saveFile name (old ++ (line ++ "\n").toUTF8) (disk := true) with
  | .ok _ => return .ok (old.size + line.utf8ByteSize + 1)
  | .error why => return .error why

/-- Whether a port of this computer is free. These are calls of our own, so they need a proof. -/
def portFree (port : UInt16) : Talk Bool := do
  match ← (Call.socket true false).ask with
  | .error _ => return false
  | .ok fd =>
    let bound ← (Call.bind fd .here port).ask
    let _ ← (Call.close fd).ask
    return bound.isOk

theorem portFree_safe (port : UInt16) (k : Kernel) : (portFree port).safe k fun _ k' => k' = k := by
  simp only [portFree, Talk.safe_bind', Call.safe_ask, may.eq_def, true_and]
  refine ⟨fun fd k' e => ?_, fun _ => rfl⟩
  obtain ⟨free, rfl⟩ := give_some e
  simp [after.eq_def, failed, Kernel.is, Phase.closable, Kernel.set_same, change_at (Kernel.set_same ..), set_twice, set_set k fd free]

def isFree (port : UInt16) : Checked Bool := ⟨portFree port, portFree_safe port⟩

def main : IO Unit := do
  match ← (addLine "notes.txt" "hello").run with
  | .ok n => IO.println s!"{n} bytes"
  | .error why => IO.println why.text
  IO.println s!"port 18208 is free: {← (isFree 18208).run}"
  match ← (readFile "/etc/passwd").run with
  | .ok _ => IO.println "read"
  | .error why => IO.println s!"outside: {why.text}"

