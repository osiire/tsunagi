import Tsunagi.Boost.Steps
/-! Writes the file LIST, for headers.py and small.py: all functions of `Init` and `Std` that Lean has in C, with their types in C. -/
open Lean Tsunagi.Boost Write Compiler LCNF
#eval show CoreM Unit from do
  let env ← getEnv
  let mut out := #[]
  for n in env.constants.fold (fun l n _ => n :: l) ([] : List Name) do
    if n.isInternal || !isExtern env n then continue
    let some m := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[m]!
    unless (`Init).isPrefixOf m || (`Std).isPrefixOf m do continue
    let t ← try getOtherDeclMonoType n catch _ => continue
    let mut l := []; let mut t := t
    while t.isForall do l := l ++ [← cOf t.bindingDomain!]; t := t.bindingBody!
    out := out.push s!"{simple n}\t{(getExternNameFor env `c n).getD "-"}\t{← cOf t}\t{l}\t{m}\t{n}"
  IO.FS.writeFile ((← IO.getEnv "LIST").getD "") ("\n".intercalate (out.qsort (· < ·)).toList ++ "\n")
