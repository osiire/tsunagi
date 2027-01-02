import Steps
open Lean Elab Command Tsunagi.Core
run_cmd liftTermElabM do
  let env ← getEnv; let mut all : Array Name := #[]; let mut n : Nat := 0; let mut s : Nat := 0; let mut no : List String := []
  for ((name, _), k) in acts.zipIdx do
    let c := `Own.Acts ++ .mkSimple s!"a{k}_same"
    if env.contains c then
      n := n + 1
      for a in ← collectAxioms c do
        if !all.contains a then all := all.push a
    else no := no ++ [name]
  for k in List.range 40 do if env.contains (`Own.Standard ++ .mkSimple s!"f{k}") then s := s + 1
  logInfo m!"{n} operations of {acts.length} with a proof, {s} standard functions; axioms {all}; not: {no}"
