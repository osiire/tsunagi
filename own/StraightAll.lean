import Straight
import Lean
open Lean Meta Tsunagi Core Linux
/-! Which operations can be made from `perform` like this. Each is checked by Lean. -/
partial def envOf (needs : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let needs ← whnf needs
  if needs.isAppOf ``List.nil then k #[] (mkConst ``Unit.unit) else
  let p ← whnf needs.appFn!.appArg!; let t := p.appArg!
  withLocalDeclD `x (← whnfR (← mkAppM ``Ty.den #[← mkListLit (.sort 1) [], t])) fun x => envOf needs.appArg! fun xs e => do k (#[x] ++ xs) (← mkAppM ``Prod.mk #[x, e])
run_meta do
  let i ← getConstInfoInduct ``Act
  let mut good := #[]; let mut left := #[]; let mut bad := #[]; let mut waits := #[]
  for c in i.ctors do
    let short := c.getString!
    try
      let (kind, n) ← forallTelescope (← getConstInfoCtor c).type fun fs t => do
        let sig ← whnf t.appArg!
        envOf (sig.getArg! 0) fun _ e => do
          let b := mkAppN (mkConst ``perform) #[← mkListLit (.sort 1) [], ← mkAppOptM ``Option.none #[mkConst ``UInt32], mkRawNatLit 0, sig, mkAppN (mkConst c) fs, e]
          let b ← mkAppM ``Talk.run #[b]; check b
          let r ← Own.straighten b
          let eq ← mkEq b r.expr; let p ← r.getProof
          unless ← isDefEq (← inferType p) eq do throwError "proof"
          check p
          let calls := r.expr.foldConsts 0 fun n k => if (`Tsunagi.Linux.Sys).isPrefixOf n then k + 1 else k
          let has (n : Name) := (r.expr.find? (·.isConstOf n)).isSome
          return (if has ``Talk.run || has ``perform then 1 else if has ``Step.wait || has ``Step.rest then 2 else 0, calls)
      match kind with | 0 => good := good.push s!"{short}({n})" | 1 => left := left.push short | _ => waits := waits.push short
    catch e => bad := bad.push s!"{short}: {(← e.toMessageData.toString).take 90}"
  logInfo m!"all {i.ctors.length}\nstraight {good.size}: {good}\nwaits {waits.size}: {waits}\nsomething of Talk is left {left.size}: {left}\nnot {bad.size}: {bad}"
