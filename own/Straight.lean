module
public import Tsunagi
import all Init.System.ST
public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Split
public meta import Lean.Meta.Tactic.Refl
/-! Each operation as straight code: what `perform` says, with each call made where it stands. Lean proves that it is the same. -/
@[expose] public section
namespace Own
open Tsunagi Core Linux

theorem bind_assoc {α β γ : Type} (x : BaseIO α) (f : α → BaseIO β) (g : β → BaseIO γ) : ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by exact rfl
theorem pure_bind {α β : Type} (a : α) (f : α → BaseIO β) : (pure a >>= f) = f a := by exact rfl
theorem bind_pure {α : Type} (x : BaseIO α) : (x >>= pure) = x := by exact rfl
theorem run_bind {α β : Type} (t : Talk α) (f : α → Talk β) : (t >>= f).run = (t.run >>= fun a => (f a).run) := by
  change (t.bind f).run = _
  induction t with
  | done a => rfl
  | call c next ih => simp only [Talk.bind, Talk.run, ih, bind_assoc]
theorem run_ask {α : Type} (c : Call α) : c.ask.run = c.run := bind_pure c.run
theorem run_pure {α : Type} (a : α) : (pure a : Talk α).run = pure a := rfl
theorem run_ite {α : Type} {p : Prop} [Decidable p] (a b : Talk α) : (if p then a else b).run = if p then a.run else b.run := by split <;> rfl

open Lean Meta in
/-- `run` of a `match` is the `match` with `run` in each of its cases. -/
simproc_decl runMatch (Talk.run _) := fun e => do
  unless e.isAppOfArity ``Talk.run 2 do return .continue
  let some m ← matchMatcherApp? e.appArg! | return .continue
  let run := e.appFn!
  let type ← inferType e
  let motive ← lambdaTelescope m.motive fun xs _ => mkLambdaFVars xs type
  let alts ← (m.alts.zip m.altNumParams).mapM fun (a, n) => lambdaBoundedTelescope a n fun xs b => mkLambdaFVars xs (.app run b)
  let some i := m.uElimPos? | return .continue
  let new := { m with motive, alts, matcherLevels := m.matcherLevels.set! i (← getLevel type) }.toExpr
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq e new)
  for g in ← Split.splitMatch goal.mvarId! e.appArg! do g.refl
  return .visit { expr := new, proof? := some (← instantiateMVars goal) }

open Lean Meta Simp in
/-- The same as `b`, with the calls where they stand. -/
meta def straighten (b : Expr) : MetaM Simp.Result := do
  let names := [``perform.eq_def, ``run_bind, ``run_ask, ``run_pure, ``run_ite, ``bind_assoc, ``pure_bind, ``Call.run.eq_def]
  let mut s : SimpTheorems := {}
  for n in names do s ← s.addConst n
  for x in [`syncNames, `syncFile, `replaceVia, `listDir, `withDir, `inDir, `makeDir, `remove, `info, `replaceFile, `move, `replaceIn, `replaceAt, `startChild, `startWith, `giveUp, `listenLocal, `bindTo, `udpAt, `connectLocal, `watchDirectory, `spaceAt, `keepAlive, `tls, `pushNew, `pushRest, `pullSome, `readAll] do
    for p in [`Tsunagi.Linux, `Tsunagi.Core, `Tsunagi] do if (← getEnv).contains (p ++ x) then if let some e ← getUnfoldEqnFor? (p ++ x) (nonRec := true) then s ← s.addConst e
  let ctx ← Simp.mkContext (config := { Simp.neutralConfig with beta := true, eta := false, proj := true, iota := true, zeta := false, dsimp := true }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp b ctx (← SimprocsArray.add #[] ``runMatch true)).1

open Lean Meta Elab Command in
/-- `make_straight NAME := VALUE`: the value, worked out as far as the operation is known, and the theorem `NAME_same` that it is the same. -/
elab "make_straight " n:ident " := " v:term : command => liftTermElabM do
  let e ← Term.elabTerm v none; Term.synthesizeSyntheticMVarsNoPostponing; let e ← instantiateMVars e
  let r ← lambdaTelescope e fun xs b => do
    let r ← straighten b
    return (← mkLambdaFVars xs r.expr, ← mkForallFVars xs (← mkEq r.expr b), ← mkLambdaFVars xs (← mkEqSymm (← r.getProof)))
  let name := (← getCurrNamespace) ++ n.getId
  addAndCompile <| .defnDecl { name, levelParams := [], type := ← inferType r.1, value := r.1, hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl { name := name.appendAfter "_same", levelParams := [], type := r.2.1, value := r.2.2 }

make_straight sendStraight := fun (h : Handle) (data : ByteArray) => (perform (T := []) none 0 .send (h, data, ())).run
make_straight sendRestStraight := fun (h : Handle) => (perform (T := []) none 0 .sendRest (h, ())).run
make_straight recvStraight := fun (h : Handle) (most : Nat) => (perform (T := []) none 0 .receive (h, most, ())).run
end Own
