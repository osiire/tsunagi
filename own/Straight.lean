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

theorem run_call {α β : Type} (c : Call α) (f : Except UInt32 α → Talk β) : (Talk.call c f).run = (c.run >>= fun a => (f a).run) := rfl
theorem run_done {α : Type} (a : α) : (Talk.done a).run = pure a := rfl
theorem run_dite {α : Type} {p : Prop} [Decidable p] (a : p → Talk α) (b : ¬p → Talk α) : (if h : p then a h else b h).run = if h : p then (a h).run else (b h).run := by split <;> rfl
theorem run_bind_ {α β : Type} (t : Talk α) (f : α → Talk β) : (t.bind f).run = (t.run >>= fun a => (f a).run) := run_bind t f

/-! What goes round, one by one. -/
def readRest (file : UInt32) : Nat → ByteArray → BaseIO (Except UInt32 ByteArray)
  | 0, _ => pure (.error 27)
  | fuel + 1, all => do match ← Sys.read file (piece pieceMost) with
    | .error e => pure (.error e)
    | .ok new => if new.isEmpty then pure (.ok all) else if all.size + new.size > loadMost then pure (.error 27) else readRest file fuel (all ++ new)
theorem readRest_run (file : UInt32) (fuel : Nat) (all : ByteArray) : (Linux.readRest file fuel all).run = readRest file fuel all := by
  induction fuel generalizing all with
  | zero => rfl
  | succ n ih =>
    unfold Linux.readRest readRest; simp only [run_call, Call.run]; congr; funext r
    cases r <;> simp only [run_done]; split <;> try rfl
    split <;> first | rfl | exact ih _
def writeRest (file : UInt32) (bytes : ByteArray) : Nat → Nat → BaseIO (Except UInt32 Unit)
  | fuel, written => if written ≥ bytes.size then pure (.ok ()) else match fuel with
    | 0 => pure (.error 5)
    | fuel + 1 => do match ← Sys.write file bytes (.ofNat written) with
      | .error e => pure (.error e)
      | .ok n => if n == 0 then pure (.error 5) else writeRest file bytes fuel (written + n.toNat)
theorem writeRest_run (file : UInt32) (bytes : ByteArray) (fuel written : Nat) : (Linux.writeRest file bytes fuel written).run = writeRest file bytes fuel written := by
  induction fuel generalizing written with
  | zero => unfold Linux.writeRest writeRest; split <;> rfl
  | succ n ih =>
    unfold Linux.writeRest writeRest; split <;> try rfl
    simp only [run_call, Call.run]; congr; funext r
    cases r <;> simp only [run_done]; split <;> first | rfl | exact ih _
def outputRest (bytes : ByteArray) : Nat → Nat → BaseIO (Except UInt32 Unit)
  | fuel, written => if written ≥ bytes.size then pure (.ok ()) else match fuel with
    | 0 => pure (.error 5)
    | fuel + 1 => do match ← Sys.write 1 bytes (.ofNat written) with
      | .error e => pure (.error e)
      | .ok n => if n == 0 then pure (.error 5) else outputRest bytes fuel (written + n.toNat)
theorem outputRest_run (bytes : ByteArray) (fuel written : Nat) : (Linux.outputRest bytes fuel written).run = outputRest bytes fuel written := by
  induction fuel generalizing written with
  | zero => unfold Linux.outputRest outputRest; split <;> rfl
  | succ n ih =>
    unfold Linux.outputRest outputRest; split <;> try rfl
    simp only [run_call, Call.run]; congr; funext r
    cases r <;> simp only [run_done]; split <;> first | rfl | exact ih _
def writeAtRest (file : UInt32) (bytes : ByteArray) (offset : Nat) : Nat → Nat → BaseIO (Except UInt32 Unit)
  | fuel, written => if written ≥ bytes.size then pure (.ok ()) else match fuel with
    | 0 => pure (.error 5)
    | fuel + 1 => do match ← Sys.writeAt file bytes (.ofNat written) (.ofNat (offset + written)) with
      | .error e => pure (.error e)
      | .ok n => if n == 0 then pure (.error 5) else writeAtRest file bytes offset fuel (written + n.toNat)
theorem writeAtRest_run (file : UInt32) (bytes : ByteArray) (offset fuel written : Nat) : (Linux.writeAtRest file bytes offset fuel written).run = writeAtRest file bytes offset fuel written := by
  induction fuel generalizing written with
  | zero => unfold Linux.writeAtRest writeAtRest; split <;> rfl
  | succ n ih =>
    unfold Linux.writeAtRest writeAtRest; split <;> try rfl
    simp only [run_call, Call.run]; congr; funext r
    cases r <;> simp only [run_done]; split <;> first | rfl | exact ih _
def readAtRest (file : UInt32) : Nat → Nat → Nat → ByteArray → BaseIO (Except UInt32 ByteArray)
  | fuel, offset, most, all => if most == 0 then pure (.ok all) else match fuel with
    | 0 => pure (.error 5)
    | fuel + 1 => do match ← Sys.readAt file (piece most) (.ofNat offset) with
      | .error e => pure (.error e)
      | .ok new => if new.isEmpty then pure (.ok all) else readAtRest file fuel (offset + new.size) (most - new.size) (all ++ new)
theorem readAtRest_run (file : UInt32) (fuel offset most : Nat) (all : ByteArray) : (Linux.readAtRest file fuel offset most all).run = readAtRest file fuel offset most all := by
  induction fuel generalizing offset most all with
  | zero => unfold Linux.readAtRest readAtRest; split <;> rfl
  | succ n ih =>
    unfold Linux.readAtRest readAtRest; split <;> try rfl
    simp only [run_call, Call.run]; congr; funext r
    cases r <;> simp only [run_done]; split <;> first | rfl | exact ih _ _ _
def listRest (dir : UInt32) : Nat → List Entry → BaseIO (Except UInt32 (List Entry))
  | 0, _ => pure (.error 27)
  | fuel + 1, all => do match ← Sys.list dir with
    | .error e => pure (.error e)
    | .ok new => if new.isEmpty then pure (.ok all.reverse) else listRest dir fuel (entriesIn new new.size 0 all)
theorem listRest_run (dir : UInt32) (fuel : Nat) (all : List Entry) : (Linux.listRest dir fuel all).run = listRest dir fuel all := by
  induction fuel generalizing all with
  | zero => rfl
  | succ n ih =>
    unfold Linux.listRest listRest; simp only [run_call, Call.run]; congr; funext r
    cases r <;> simp only [run_done]; split <;> first | rfl | exact ih _
def closeAll : List UInt32 → BaseIO Unit
  | [] => pure ()
  | fd :: rest => do let _ ← Sys.close fd; closeAll rest
theorem closeAll_run (l : List UInt32) : (Linux.closeAll l).run = closeAll l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => unfold Linux.closeAll closeAll; simp only [run_call, Call.run, ih]
def firstRunnable {α : Type} (name : α → ByteArray) : List α → BaseIO (Option α)
  | [] => pure none
  | a :: rest => do match ← Sys.runnable ((name a).push 0) with
    | .ok n => if n = 1 then pure (some a) else firstRunnable name rest
    | .error _ => firstRunnable name rest
theorem firstRunnable_run {α : Type} (name : α → ByteArray) (l : List α) : (Linux.firstRunnable name l).run = firstRunnable name l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    unfold Linux.firstRunnable firstRunnable; simp only [run_call, Call.run]; congr; funext r
    cases r with
    | error => exact ih
    | ok => simp only []; split <;> first | rfl | exact ih

open Lean Meta in
/-- `run` of a `match` is the `match` with `run` in each of its cases. -/
simproc_decl runMatch (Talk.run _) := fun e => do
  unless e.isAppOfArity ``Talk.run 2 do return .continue
  if let .letE x t v b nd := e.appArg! then
    -- What comes after an `if` has a name, and is a function that gives a `Talk`.
    return .visit { expr := if v.isLambda then .app e.appFn! (b.instantiate1 v).headBeta else .letE x t v (.app e.appFn! b) nd }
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
  let names := [``perform.eq_def, ``run_bind, ``run_bind_, ``run_ask, ``run_pure, ``run_ite, ``run_dite, ``run_call, ``run_done, ``bind_assoc, ``pure_bind, ``Call.run.eq_def,
    ``readRest_run, ``writeRest_run, ``outputRest_run, ``writeAtRest_run, ``readAtRest_run, ``listRest_run, ``closeAll_run, ``firstRunnable_run]
  -- What `perform` uses.
  let parts := [``Linux.syncNames, ``Linux.syncFile, ``Linux.replaceVia, ``Linux.listDir, ``Linux.withDir, ``Linux.inDir, ``Linux.makeDir, ``Linux.remove, ``Linux.info, ``Linux.replaceFile, ``Linux.move, ``Linux.fill, ``Linux.replaceIn, ``Linux.replaceAt, ``Linux.startChild, ``Linux.startWith, ``Linux.giveUp, ``Linux.listenLocal, ``Linux.bindTo, ``Linux.bindTo.rest, ``Linux.udpAt, ``Linux.connectLocal, ``Linux.watchDirectory, ``Linux.spaceAt, ``Linux.keepAlive, ``Linux.readAll, ``Core.tls, ``Core.pushNew, ``Core.pushRest, ``Core.pullSome]
  let mut s : SimpTheorems := {}
  for n in names do s ← s.addConst n
  for n in parts do
    let some e ← getUnfoldEqnFor? n (nonRec := true) | throwError "{n}"
    s ← s.addConst e
  let ctx ← Simp.mkContext (config := { Simp.neutralConfig with beta := true, eta := false, proj := true, iota := true, zeta := false, dsimp := true }) (simpTheorems := #[s]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp b ctx (← SimprocsArray.add #[] ``runMatch true)).1

open Lean Meta in
/-- Inputs for what an operation needs, each by itself. -/
meta partial def inputs {α : Type} (needs : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let needs ← whnf needs
  if needs.isAppOf ``List.nil then k #[] (mkConst ``Unit.unit) else
  let t := (← whnf needs.appFn!.appArg!).appArg!
  withLocalDeclD `x (← whnfR (← mkAppM ``Ty.den #[← mkListLit (.sort 1) [], t])) fun x => inputs needs.appArg! fun xs e => do k (#[x] ++ xs) (← mkAppM ``Prod.mk #[x, e])
open Lean Meta Elab Command in
meta partial def listed (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return [] else return e.appFn!.appArg! :: (← listed e.appArg!)
open Lean Meta Elab Command in
/-- All operations by their place in `acts`: `Acts.a0` and so on, and for each the theorem `Acts.a0_same` that it is what `perform` says. Those that wait or end the task are not among them: that is done where the tasks are. -/
elab "make_acts" : command => liftTermElabM do
  let mut k := 0
  for p in ← listed (mkConst ``acts) do
    let p ← whnf p; let s ← whnf p.appArg!; let sig := s.appFn!.appArg!; let act ← whnf s.appArg!
    unless [``Act.wait, ``Act.sleepUntil, ``Act.finish, ``Act.exit].contains act.getAppFn.constName! do
      inputs ((← whnf sig).getArg! 0) fun xs e => do
        let b := mkAppN (mkConst ``perform) #[← mkListLit (.sort 1) [], ← mkAppOptM ``Option.none #[mkConst ``UInt32], mkNatLit 0, sig, act, e]
        let b ← mkAppM ``Talk.run #[b]
        let r ← straighten b
        if (r.expr.find? fun e => e.isConstOf ``Talk.run || e.isConstOf ``perform).isSome then throwError "{act}: something is left\n{r.expr}"
        let name := (← getCurrNamespace) ++ `Acts ++ .mkSimple s!"a{k}"
        let value ← mkLambdaFVars xs r.expr
        addAndCompile <| .defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
        addDecl <| .thmDecl { name := name.appendAfter "_same", levelParams := [], type := ← mkForallFVars xs (← mkEq r.expr b), value := ← mkLambdaFVars xs (← mkEqSymm (← r.getProof)) }
    k := k + 1
make_acts
open Lean Meta Elab Command in
/-- The functions that every program has, by their place in `standard`: `Standard.f0` and so on. Each is the same by definition. -/
elab "make_standard" : command => liftTermElabM do
  let mut k := 0
  let l ← mkAppOptM ``standard #[some (← mkListLit (.sort 1) [])]
  for p in ← listed l do
    let f ← whnf (← whnf p).appArg!
    let sig := f.getArg! 1
    inputs ((← whnf sig).getArg! 0) fun xs e => do
      let g ← whnf (← mkAppM ``Fn.run #[f])
      let both ← whnfCore (mkAppN g #[e, mkConst ``Unit.unit])
      unless both.isAppOf ``Prod.mk do throwError "{p}: {both}"
      let r ← whnfCore both.appFn!.appArg!
      let value ← mkLambdaFVars xs r
      addAndCompile <| .defnDecl { name := (← getCurrNamespace) ++ `Standard ++ .mkSimple s!"f{k}", levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
    k := k + 1
make_standard
/-- Which operation this is, as a function: an operation of Linux, or one of `standard`. Where the task waits or ends, it is none. -/
inductive Made | act (k : Nat) | standard (k : Nat)
def madeOf (name : String) (s : Sig) : Option Made :=
  if ["waitRead", "waitWrite", "waitEither", "sleepUntil", "finish", "exit"].contains name then none
  else match acts.findIdx? fun (n, a) => n == name && a.1 == s with
    | some k => some (.act k)
    | none => ((standard (T := [])).findIdx? fun (n, f) => n == name && f.sig == s).map .standard
def Made.name : Made → Lean.Name | .act k => `Own.Acts ++ .mkSimple s!"a{k}" | .standard k => `Own.Standard ++ .mkSimple s!"f{k}"

end Own
