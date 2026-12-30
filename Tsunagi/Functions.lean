module
public import Tsunagi.Run.Functions
public meta import Tsunagi.Syntax
public meta import Lean.Elab.Command
/-! `tsu functions`, after `tsu main`: writes the program as a typed graph, each part as plain functions, and for each part the proof that both do the same.
Nothing here is trusted: what it writes is checked by Lean. -/
open Lean Elab Command Meta
public meta section
namespace Tsunagi.Fun
open Tsunagi.Core

partial def items (e : Expr) : List Expr := match e.consumeMData.getAppFnArgs with | (``List.cons, #[_, a, r]) => a :: items r | _ => []
def valueOf (n : Name) (args : Array Expr) : MetaM Expr := do
  let some v := ((← getEnv).find? n).bind (·.value? (allowOpaque := true)) | throwError "{n} has no value here"
  return v.instantiateLevelParams [] [] |>.beta args
/-- A function of the program, or one that is always there. -/
syntax (name := fnOf) "fnOf% " str (ppSpace term:max)? : term
@[term_elab fnOf] def elabFnOf : Term.TermElab := fun stx _ => do
  let some x := stx[1].isStrLit? | throwUnsupportedSyntax
  let T ← if stx[2].getNumArgs == 0 then pure (mkConst (← resolveGlobalConstNoOverload (mkIdent `tsuTypes))) else Term.elabTermEnsuringType stx[2][0] (mkConst ``Types)
  let l := items (← valueOf ``standard #[T])
  for p in l do if let (``Prod.mk, #[_, _, n, f]) := p.consumeMData.getAppFnArgs then
    if (← whnf n) == mkStrLit x then
      -- As a structure, so that nothing has to be looked up when it runs.
      return (← if f.isAppOf ``Fn.mk then pure f else whnf f)
  throwError "there is no function {x}"
/-- An operation by its place in `acts`. -/
syntax (name := actOf) "actOf% " num : term
@[term_elab actOf] def elabActOf : Term.TermElab := fun stx _ => do
  let mut l := mkConst ``acts
  for _ in [0:stx[1].toNat] do
    let (``List.cons, #[_, _, r]) := (← whnf l).getAppFnArgs | throwError "no such operation"
    l := r
  let (``List.cons, #[_, a, _]) := (← whnf l).getAppFnArgs | throwError "no such operation"
  let (``Prod.mk, #[_, _, _, s]) := (← whnf a).getAppFnArgs | throwError "no such operation"
  let (``Sigma.mk, #[_, _, _, a]) := (← whnf s).getAppFnArgs | throwError "no such operation"
  let a ← whnf a
  mkExpectedTypeHint a (← instantiateMVars (← inferType a))

/-- `by rfl`, but only the kernel looks whether it is true. It is much faster at this than the elaborator. -/
syntax (name := same) "same%" : term
@[term_elab same] def elabSame : Term.TermElab := fun _ t => do
  let t ← Term.tryPostponeIfHasMVars t "same%"
  let some (_, a, _) := (← whnfR t).eq? | throwError "same% is for equations, not for {t}"
  return mkExpectedPropHint (← mkEqRefl a) t
/-- A term with another type, that the kernel has to find to be the same. -/
syntax (name := asType) "as% " term : term
@[term_elab asType] def elabAs : Term.TermElab := fun stx t => do
  let some t := t | throwError "as%: no type"
  let e ← Term.elabTerm stx[1] none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  mkExpectedTypeHint e (← instantiateMVars t)

def q (s : String) : String := s.quote
def sigText (s : Sig) : String := s!"⟨{ctxText s.needs}, [{", ".intercalate (s.outs.map fun (o, Γ) => s!"({q o}, {ctxText Γ})")}]⟩"
def getS : {Γ Γ' : Ctx} → {x : String} → {t : Ty} → Get Γ x t Γ' → String
  | _, _, _, _, .val => ".val" | _, _, _, _, .res _ => "(.res rfl)" | _, _, _, _, .later => ".later" | _, _, _, _, .duty => ".duty"
  | _, _, _, _, .skip _ g => s!"(.skip (ne_of rfl) {getS g})"
def litS : (v : Val) → v.Lit → String
  | .nat, n => s!"({n} : Nat)"
  | .text, s => s!"({q s} : String)"
  | .bytes, b => s!"(String.toUTF8 {q ((String.fromUTF8? b).getD "")})"
  | .path, p => s!"(⟨String.toUTF8 {q ((String.fromUTF8? p.1).getD "")}, by decide +kernel⟩ : Val.Lit .path)"
  | .ownFile, p => s!"(⟨{q p.1}, by decide +kernel⟩ : Val.Lit .ownFile)"
  | _, _ => "UNKNOWN"
def takeS : {Γ n r : Ctx} → Take Γ n r → String
  | _, _, _, .done => ".done"
  | _, _, _, .var x g m => s!"(.var {q x} {getS g} {takeS m})"
  | _, _, _, .lit (v := v) l m => s!"(.lit (v := {reprStr v}) {litS v l} {takeS m})"
def fitsS : {Γ n : Ctx} → Fits Γ n → String
  | _, _, .done _ => "(.done rfl)" | _, _, .more g f => s!"(.more {getS g} {fitsS f})"
  | _, _, .same => ".same" | _, _, .keep f => s!"(.keep {fitsS f})" | _, _, .drop f => s!"(.drop {fitsS f})"
def slotS : {Γ : Ctx} → {t : Ty} → Slot Γ t → String | _, _, .here => ".here" | _, _, .skip s => s!"(.skip {slotS s})"
def slotsS : {all Γ : Ctx} → Slots all Γ → String | _, _, .done => ".done" | _, _, .more s o => s!"(.more {slotS s} {slotsS o})"

/-! What a node has, as the texts of terms. -/
def getV (any : Bool) : {Γ Γ' : Ctx} → {x : String} → {t : Ty} → Get Γ x t Γ' → List String → String × List String
  | _, _, _, _, .val, a :: r => (a, a :: r)
  | (_, .res r) :: _, _, _, .res r', .res _, a :: l => (if r = r' then a else if any then (match r with | .own _ (some _) => a ++ ".1" | _ => a) else s!"(Res.pass (T := tsuTypes) (r := {reprStr r}) (r' := {reprStr r'}) rfl {a})", l)
  | _, _, _, _, .later, a :: r | _, _, _, _, .duty, a :: r => (a, r)
  | _, _, _, _, .skip _ g, b :: r => let (a, r) := getV any g r; (a, b :: r)
  | _, _, _, _, _, [] => ("UNKNOWN", [])
def takeV (any : Bool) : {Γ n r : Ctx} → Take Γ n r → List String → List String × List String
  | _, _, _, .done, e => ([], e)
  | _, _, _, .var _ g m, e => let (a, e) := getV any g e; let (more, e) := takeV any m e; (a :: more, e)
  | _, _, _, .lit (v := v) l m, e => let (more, e) := takeV any m e; (litS v l :: more, e)
def fitsV (any : Bool) : {Γ n : Ctx} → Fits Γ n → List String → List String
  | _, _, .done _, _ => [] | _, _, .more g f, e => let (a, e) := getV any g e; a :: fitsV any f e
  | _, _, .same, e => e | _, _, .keep f, a :: e => a :: fitsV any f e | _, _, .drop f, _ :: e => fitsV any f e | _, _, _, [] => []
/-- The parts of a tuple. -/
def fields (e : String) (Γ : Ctx) : List String := (List.range Γ.length).map fun i => e ++ String.join (List.replicate i ".2") ++ ".1"
def tupleS (l : List String) : String := "(" ++ String.join (l.map (· ++ ", ")) ++ "())"

inductive Kind | act | fn (name slots : String) (cells : Bool) | call (part : Nat) | apart (part : Nat) | other
structure Out where
  target : Nat ⊕ Nat
  names : Ctx
  fits : String
  /-- What the target gets, from the names of what comes and what was there. -/
  gives : List String → List String → List String
instance : Inhabited Out := ⟨⟨.inl 0, [], "", fun _ => id⟩⟩
structure Made where
  op : String
  kind : Kind
  /-- Whether nothing open may be left, and whether it concerns the whole task. -/
  closed : Bool
  whole : Bool
  sig : Sig
  sigName : String
  take : String
  rest : Ctx
  name : List (String × String)
  args : List String
  /-- The same from other names of what there is. -/
  argsOf : List String → List String
  outs : List Out
instance : Inhabited Made := ⟨⟨"", .other, false, false, ⟨[], []⟩, "", "", [], [], [], id, []⟩⟩

/-- One of `n` in a tuple. -/
def at_ (n i : Nat) : String := String.join (List.replicate i ".2") ++ (if i + 1 == n then "" else ".1")
def vars (Γ : Ctx) : List String := Γ.zipIdx.map fun ((x, _), i) => if (Γ.take i).any (·.1 == x) then s!"«{x}»{i}" else s!"«{x}»"
def binders (Γ : Ctx) : String := String.join (((vars Γ).zip Γ).map fun (x, _, t) => s!" ({x.replace "»" "»"} : Ty.den tsuTypes ({reprStr t}))")
def arrows (Γ : Ctx) : String := String.join (Γ.map fun (_, t) => s!"Ty.den tsuTypes ({reprStr t}) → ")
def spaced (l : List String) : String := String.join (l.map (" " ++ ·))

/-- What a function that uses cells gives, and what there is around it then. -/
def fnCode (f slots : String) (args : List String) : String × String :=
  let s := s!"({slots} : Slots W.cells ({f}).cells)"
  let r := s!"(({f}).run {tupleS args} ({s}.open w'.all.cells).1)"
  (r ++ ".1", s!"(\{ w' with all := ⟨{s}.close {r}.2 ({s}.open w'.all.cells).2, w'.all.pools⟩ } : Around P)")
initialize times : IO.Ref (List (String × Nat × Nat)) ← IO.mkRef []
initialize texts : IO.Ref (Array String) ← IO.mkRef #[]
def run (text : String) : CommandElabM Unit := do
  texts.modify (·.push text)
  if (← getOptions).getBool `trace.tsuFun then logInfo text
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok s =>
    let a ← IO.monoMsNow
    elabCommand s
    let b ← IO.monoMsNow
    if let some f ← IO.getEnv "TSU_TIMES" then
      let h ← IO.FS.Handle.mk f .append; h.putStrLn s!"{b} {b - a} {text.length} {(((text.replace "\n" " ").take 60).toString)}"
    if b - a > 1500 then logInfo m!"SLOW {b - a} ms: {(text.take 160).toString}"
    let kind := ((text.splitOn "_").headD "").trimAscii.toString
    times.modify fun l => if l.any (·.1 == kind) then l.map fun (k, n, t) => if k == kind then (k, n + 1, t + (b - a)) else (k, n, t) else (kind, 1, b - a) :: l
  | .error e => throwError "{e}\n{text}"

/-- What is reached from these names. -/
def reachedFrom (start : List String) (l : List Item) : List Item := Id.run do
  let mut have_ : List String := []; let mut todo := start
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if have_.contains n then continue
    have_ := n :: have_
    match l.find? (fun i => i.name == n && !(i matches .type _)) with
    | some (.part _ needs exits _ nodes _) =>
      let types := (needs :: exits.map (·.2)).flatMap fun s => (s.splitOn ", ").filterMap fun v => ofFuture ["future"] v |>.map fun v => (v.splitOn ": ").getLast!
      todo := nodes.flatMap (fun n => n.op :: (ofFuture ["begin", "await", "forget"] n.op).toList) ++ types ++ todo
    | some (.fn _ _ _ _ r w _) => todo := r ++ w ++ todo
    | _ => pure ()
  return l.filter fun i => match i with | .part .. | .fn .. | .cell .. => have_.contains i.name | _ => true

/-- All that is known of a program, or of some parts of a library. -/
structure Collected where
  names : Names
  fns : Sigs
  cells : Ctx
  p : RawProg
  fnSigs : Sigs
  fnCells : List (String × List String)
  usedFns : List String
  usedActs : List Nat
  all : Array (Array Made × Array Ctx × Out)
/-- `any`: for functions that do not know the program. Then a value that is passed on as something plainer is written as in Lean itself. -/
def collect (ref : Syntax) (l : List Item) (any : Bool) : CommandElabM Collected := do
  let names ← say ref (namesOf l); let fns ← say ref (fnSigs names l); let cells ← say ref (cellsOf names l); let p ← say ref (progOf names l)
  let std := (standard (T := [])).map fun (n, f) => (n, f.sig)
  let fnSigs := std ++ fns
  let fnCells := l.filterMap fun | .fn n _ _ _ r w _ => some (n, r ++ w) | _ => none
  let (_, found) := p.problems fnSigs (sharedOf l)
  let bodies := p.bodies.toArray
  let _states := p.names.states.filterMap (·.state)
  let _duties := p.names.duties.map (·.duty)
  let _pools := p.names.pools.map (·.pool)
  let apart := (p.bodies.filter (·.apart)).map (·.name)
  let index (x : String) := p.bodies.findIdx? (·.name == x)
  let mut usedFns : List String := []
  let mut usedActs : List Nat := []
  let mut all : Array (Array Made × Array Ctx × Out) := #[]
  for b in bodies do
    let ctxsOf := ((found.lookup b.name).getD {}).ctxs
    let ctxs := (b.nodes.map fun n => ctxsOf.getD n.name []).toArray
    let edge (Γ : Ctx) (target : String) : Except String (Nat ⊕ Nat) × Except String (Sigma (Fits Γ)) :=
      if target.startsWith "exit." then
        let e := b.outs.findIdx (·.1 == (target.drop 5).toString)
        (.ok (.inr e), (fitsIn Γ ((b.outs[e]?.map (·.2)).getD [])).map fun f => ⟨_, f⟩)
      else match b.nodes.findIdx? (·.name == target) with
        | some i => (.ok (.inl i), (fitsIn Γ (ctxs[i]?.getD [])).map fun f => ⟨_, f⟩)
        | none => (.error s!"no {target}", .error "")
    let mut made := #[]
    for (n, i) in b.nodes.zipIdx do
      let Γ := ctxs[i]!
      let mut cands : List (String × Kind × Sig × String) := []
      if let some s := fnSigs.lookup n.op then
        let used := (fnCells.lookup n.op).getD []
        let slots ← say ref (slotsIn cells (used.map fun x => (x, (cells.lookup x).getD (.val .nat))))
        let k := (usedFns.idxOf? n.op).getD usedFns.length
        unless usedFns.contains n.op do usedFns := usedFns ++ [n.op]
        cands := cands ++ [(s!".fn fn_{k} {slotsS slots}", .fn s!"fn_{k}" (slotsS slots) (!used.isEmpty), s, s!"(fn_{k}).sig")]
      if let some k := index n.op then
        let s := bodies[k]!.sig
        cands := cands ++ [if apart.contains n.op then (s!".apart ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl rfl", .apart k, s, s!"sig_{k}") else (s!".call ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩", .call k, s, s!"sig_{k}")]
      for (word, f) in [(".begin", fun (s : Sig) k => s.beginning k), (".await", fun s k => s.awaiting k), (".forget", fun _ k => forgetting k)] do
        let part := (n.op.dropEnd word.length).toString
        if n.op.endsWith word && apart.contains part then if let some k := index part then
          let s := f bodies[k]!.sig k
          cands := cands ++ [(s!"{word} ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl{if word == ".forget" then "" else " rfl"}", .other, s, s!"({sigText s} : Sig)")]
      for (s, k) in p.names.states.zipIdx do if let some t := s.state then
        if n.op == s.name ++ ".make" then cands := cands ++ [(s!".make ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other, t.making k, s!"({sigText (t.making k)} : Sig)")]
        if n.op == s.name ++ ".open" then cands := cands ++ [(s!".open_ ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other, t.opening k, s!"({sigText (t.opening k)} : Sig)")]
      for (s, k) in p.names.duties.zipIdx do
        let t := s.duty
        if n.op == s.name ++ ".make" then cands := cands ++ [(s!".owe ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other, t.making k, s!"({sigText (t.making k)} : Sig)")]
        if n.op == s.name ++ ".open" then cands := cands ++ [(s!".settle ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other, t.opening k, s!"({sigText (t.opening k)} : Sig)")]
      for (s, k) in p.names.pools.zipIdx do
        let t := s.pool
        let pool := s!"(p := ⟨{q t.home}, {reprStr t.res}, {t.most}⟩)"
        let seat := String.join (List.replicate k "(.skip ") ++ ".here" ++ String.join (List.replicate k ")")
        if n.op == s.name ++ ".put" then cands := cands ++ [(s!".put {pool} {seat} rfl", .other, t.putting, s!"({sigText t.putting} : Sig)")]
        if n.op == s.name ++ ".take" then cands := cands ++ [(s!".take {pool} {seat} rfl", .other, t.taking, s!"({sigText t.taking} : Sig)")]
      for ((x, ⟨s, _⟩), k) in acts.zipIdx do if x == n.op then cands := cands ++ [(s!".act act_{k}", .act, s, s!"act_{k}")]
      let name (x : String) := match n.args.lookup x with | some (.var y) => y | _ => x
      let mut done := false
      for (op, kind, sig, sigName) in cands do
        if done || !sig.knows n.args then continue
        let .ok ⟨rest, take⟩ := takeIn n.args Γ sig.needs | continue
        let args := (takeV any take (vars Γ)).1
        let mut outs : List Out := []
        for (o, Ρ) in sig.outs do
          let some t := n.next.lookup o | continue
          let (.ok target, .ok ⟨_, f⟩) := edge (Ρ.rename name ++ rest) t | continue
          outs := outs ++ [{ target, names := Ρ, fits := fitsS f, gives := fun old new => fitsV any f (new ++ (takeV any take old).2) }]
        if outs.length != sig.outs.length then continue
        let renamed := (sig.outs.flatMap (·.2.map (·.1))).eraseDups.filterMap fun x => if name x == x then none else some (x, name x)
        let act : Option (Bool × Bool) := match kind with | .act => (acts[((op.drop ".act act_".length).toString).toNat!]?.map fun (a : String × Sigma Act) => (a.2.2.forks, a.2.2.wholeTask)) | _ => none
        let closed := sig.outs.isEmpty || (act.map (·.1)).getD false
        let whole := (act.map (·.2)).getD closed
        made := made.push { op, kind, closed, whole, sig, sigName, take := takeS take, rest, name := renamed, args, argsOf := fun e => (takeV any take e).1, outs }
        if let .act := kind then if let some k := ((op.drop ".act act_".length).toString).toNat? then unless usedActs.contains k do usedActs := k :: usedActs
        done := true
      unless done do throwErrorAt ref "{b.name}, {n.name}: no operation fits"
    let (.ok target, .ok ⟨_, f⟩) := edge b.needs b.entry | throwErrorAt ref "{b.name}: no entry"
    all := all.push (made, ctxs, { target, names := [], fits := fitsS f, gives := fun _ new => fitsV any f new })
  return { names, fns, cells, p, fnSigs, fnCells, usedFns, usedActs, all }

/-- Where the ways go, the nodes with those that come later first, and the heads: where a way comes back to a node that it has come from. -/
def shapeOf (made : Array Made) (entry : Out) : (Nat → List Nat) × Array Nat × List Nat := Id.run do
  let targets (i : Nat) := (made[i]!.outs.filterMap fun o => match o.target with | .inl t => some t | _ => none).eraseDups
  let mut state : Array Nat := .replicate made.size 0
  let mut heads : List Nat := []
  let mut nodes : Array Nat := #[]
  for start in (match entry.target with | .inl i => [i] | _ => []) ++ List.range made.size do
    if state[start]! != 0 then continue
    let mut stack := [(start, targets start)]
    state := state.set! start 1
    for _ in [0:made.size * 20 + 20] do
      match stack with
      | [] => break
      | (i, []) :: more => state := state.set! i 2; nodes := nodes.push i; stack := more
      | (i, t :: ts) :: more =>
        stack := (i, ts) :: more
        if state[t]! == 1 then unless heads.contains t do heads := heads ++ [t]
        if state[t]! == 0 then state := state.set! t 1; stack := (t, targets t) :: stack

  return (targets, nodes, heads)

elab "tsu " &"functions" : command => do
  let ref ← getRef
  let l := reached (← known)
  let { names, fns, cells, p, fnSigs, fnCells, usedFns, usedActs, all } ← collect ref l false
  let bodies := p.bodies.toArray
  let states := p.names.states.filterMap (·.state)
  let duties := p.names.duties.map (·.duty)
  let pools := p.names.pools.map (·.pool)
  run "@[expose] public section"
  run "open Tsunagi.Core Tsunagi.Fun"
  run "set_option maxRecDepth 10000"
  run "set_option linter.all false"
  -- The world.
  for (b, i) in bodies.zipIdx do run s!"@[reducible] def sig_{i} : Sig := {sigText b.sig}"
  let homes := ", ".intercalate (bodies.toList.map fun b => q (homeOf b.name))
  let field : Option (String × Val) → String | none => "none" | some (x, v) => s!"some ({q x}, {reprStr v})"
  run s!"@[reducible] def W : World tsuTypes := \{ states := [{", ".intercalate (states.map fun s => s!"⟨{q s.home}, {reprStr s.base}, {field s.field}, rfl⟩")}], duties := [{", ".intercalate (duties.map fun d => s!"⟨{q d.home}, {field d.field}⟩")}], pools := [{", ".intercalate (pools.map fun d => s!"⟨{q d.home}, {reprStr d.res}, {d.most}⟩")}], homes := fun i => [{homes}].getD i \"\", cells := {ctxText cells}, sigs := #[{", ".intercalate ((List.range bodies.size).map (s!"sig_{·}"))}] }"
  for (f, k) in usedFns.zipIdx do
    let own := l.findSome? fun | .fn n lean _ _ r w _ => if n == f then some (wrapped cells ((fns.lookup n).getD ⟨[], []⟩) n lean r w) else none | _ => none
    let sig := (fnSigs.lookup f).getD ⟨[], []⟩
    let used : Ctx := ((fnCells.lookup f).getD []).map fun x => (x, (cells.lookup x).getD (.val .nat))
    -- What it calculates is nobody's business in the proofs. Without this Lean would try to run it there.
    run s!"@[inline, irreducible] def run_{k} : Env tsuTypes {ctxText sig.needs} → Env tsuTypes {ctxText used} → Did tsuTypes {sigText sig} × Env tsuTypes {ctxText used} := Fn.run {match own with | some t => s!"({t}).2" | none => s!"(fnOf% {q f})"}"
    run s!"abbrev fn_{k} : Fn tsuTypes := ⟨{sigText sig}, {ctxText used}, run_{k}, rfl⟩"
  for k in usedActs do run s!"abbrev act_{k} := actOf% {k}"
  let tgt : Nat ⊕ Nat → String | .inl i => s!".node ⟨{i}, (Nat.le_of_ble_eq_true rfl)⟩" | .inr i => s!".exit ⟨{i}, (Nat.le_of_ble_eq_true rfl)⟩"
  let table (l : List String) := s!"⟨#[{", ".intercalate (l.zipIdx.map fun (x, i) => s!"⟨⟨{i}, (Nat.le_of_ble_eq_true rfl)⟩, {x}⟩")}], rfl, right_of rfl⟩"
  -- What asks for another part, once with the type that it has: to find that in the world takes longer the more parts there are.
  let mut ops : Std.HashMap (String × String) String := {}
  let mut named := #[]
  for ((made, ctxs, entry), p) in all.zipIdx do
    let home := q (homeOf bodies[p]!.name)
    let mut made' := made
    for (m, i) in made.zipIdx do
      match m.kind with
      | .act | .fn .. => pure ()
      | _ =>
        unless ops.contains (home, m.op) do
          run s!"@[reducible] def op_{ops.size} : Op W {home} {m.sigName} := {m.op}"
          ops := ops.insert (home, m.op) s!"op_{ops.size}"
        made' := made'.set! i { m with op := ops[(home, m.op)]! }
    named := named.push (made', ctxs, entry)
  let all := named
  -- The graph.
  for ((made, ctxs, entry), p) in all.zipIdx do
    let home := q (homeOf bodies[p]!.name)
    for (Γ, i) in ctxs.zipIdx do run s!"@[reducible] def ctx_{p}_{i} : Ctx := {ctxText Γ}"
    run s!"@[reducible] def ctxs_{p} : Array Ctx := #[{", ".intercalate ((List.range ctxs.size).map (s!"ctx_{p}_{·}"))}]"
    for (m, i) in made.zipIdx do
      let sig := match m.kind with | .act => none | _ => some m.sigName
      let name := "fun " ++ String.join (m.name.map fun (a, b) => s!"| {q a} => {q b} ") ++ "| x => x"
      let next := (table (m.outs.map fun o => s!"Edge.way _ _ _ ⟨{tgt o.target}, {o.fits}⟩"))
      run s!"def block_{p}_{i} : Block W {home} ctxs_{p} sig_{p}.outs ctx_{p}_{i} :=
  let take : Take ctx_{p}_{i} {match sig with | some s => s!"(Sig.needs {s})" | none => s!"({ctxText m.sig.needs})"} {ctxText m.rest} := {m.take}
  \{ op := {m.op}, take, name := {name}, next := {next}, closed := {if m.closed then "fun _ => rfl" else "no rfl"}, whole := {if m.whole then "fun _ => rfl" else "no rfl"}, needs := take.needsPlan, left := take.leftPlan }"
    run s!"def body_{p} : Body W {home} sig_{p} := \{ ctxs := ctxs_{p}, block := {table ((List.range ctxs.size).map (s!"block_{p}_{·}"))}, entry := ⟨{tgt entry.target}, {entry.fits}⟩, start := Fits.plan _ }"
  let main := p.bodies.findIdx (·.name == "main")
  let far := bodies[main]!.sig == mainSig true
  run s!"def P : Prog tsuTypes := \{ world := W, body := {table ((List.range bodies.size).map (s!"body_{·}"))}, main := ⟨{main}, (Nat.le_of_ble_eq_true rfl)⟩, far := {far}, plain := rfl, threads := {if p.bodies.any (·.apart) then p.threads else 0} }"
  -- The functions, callees first.
  let calls (i : Nat) := (all[i]!.1.toList.filterMap fun m => match m.kind with | .call k | .apart k => some k | _ => none).eraseDups
  let mut order : Array Nat := #[]
  for _ in [0:bodies.size] do for i in [0:bodies.size] do
    if !order.contains i && (calls i).all order.contains then order := order.push i
  for p in order do
    let (made, ctxs, entry) := all[p]!
    let (targets, nodes, heads) := shapeOf made entry
    let isHead := heads.contains
    -- Where several ways meet, the code is there once.
    let ways (i : Nat) := (made.toList.flatMap fun m => m.outs.filter fun o => match o.target with | .inl t => t == i | _ => false).length
    -- Which heads one gets to from a node.
    let mut reach : Array (List Nat) := .replicate made.size []
    for i in nodes do reach := reach.set! i ((targets i).flatMap fun t => if isHead t then [t] else reach[t]!).eraseDups
    let ret := s!"Run P sig_{p}"
    let loops (j : String) (i : Nat) := spaced (reach[i]!.map (s!"(loop_{p}_{·} c' {j})"))
    let to (go : Nat → String) (o : Out) (w : String) (old new : List String) : String :=
      let gives := o.gives old new
      match o.target with
      | .inr e => s!".done (.ok ({w}, ⟨⟨{e}, (Nat.le_of_ble_eq_true rfl)⟩, {tupleS gives}⟩))"
      | .inl t => if isHead t then s!"{go t}{spaced gives} {w}" else s!"node_{p}_{t} c'{spaced (reach[t]!.map go)}{spaced gives} {w}"
    for i in nodes do
      let m := made[i]!
      let on (d w : String) := s!"on{m.outs.length} {d}{String.join (m.outs.map fun o => s!" (fun e' => {to (s!"go'_{·}") o w (vars ctxs[i]!) (fields "e'" o.names)})")}"
      let params := String.join (reach[i]!.map fun h => s!" (go'_{h} : {arrows ctxs[h]!}Around P → {ret})")
      let code := match m.kind with
        | .fn f slots shared =>
          if shared then s!"Tsunagi.Fun.owning (P := P) ({f}) {slots} {tupleS m.args} w' fun d' w' => {on "d'" "w'"}"
          else on s!"(({f}).run {tupleS m.args} ()).1" "w'"
        | .call k => s!"(part_{k} c'{spaced m.args} w').andThen fun x' => {on s!"(x'.2 : Did tsuTypes sig_{k})" "x'.1"}"
        | .apart k => s!"(Tsunagi.Fun.apart (P := P) ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl {tupleS m.args} (fun w' => part_{k} c'{spaced m.args} w') w').andThen fun x' => {on s!"(x'.2 : Did tsuTypes sig_{k})" "x'.1"}"
        | .act => s!"(Tsunagi.Fun.act (P := P) {m.sigName} {tupleS m.args} w').andThen fun x' => {on "x'.2" "x'.1"}"
        | .other => s!"(Tsunagi.Fun.does (P := P) (base 0) (home := {q (homeOf bodies[p]!.name)}) ({m.op} : Op P.world _ {m.sigName}) {tupleS m.args} w').andThen fun x' => {on s!"(x'.2 : Did tsuTypes {m.sigName})" "x'.1"}"
      run s!"{if ways i ≤ 1 then "@[inline] " else ""}def node_{p}_{i} (c' : Nat){params}{binders ctxs[i]!} (w' : Around P) : {ret} :=\n  {code}"
    let loop (h : Nat) := s!"def loop_{p}_{h} (c' : Nat) : Nat → {arrows ctxs[h]!}Around P → {ret}
  | 0{String.join (ctxs[h]!.map fun _ => ", _")}, w' => .done (.error w')
  | j' + 1{String.join ((vars ctxs[h]!).map (", " ++ ·))}, w' => node_{p}_{h} c'{loops "j'" h}{spaced (vars ctxs[h]!)} w'"
    match heads with
    | [] => pure ()
    | [h] => run (loop h)
    | _ =>
      -- All circles of a part as one recursion. Definitions that are mutual would not unfold in the proofs.
      let type (h : Nat) := s!"({arrows ctxs[h]!}Around P → {ret})"
      let from_ (h : Nat) := spaced (reach[h]!.map fun g => s!"(loops_{p} c' j'){at_ heads.length (heads.idxOf g)}")
      let binds (h : Nat) := spaced (vars ctxs[h]!)
      run s!"def loops_{p} (c' : Nat) : Nat → {" × ".intercalate (heads.map type)}
  | 0 => ({", ".intercalate (heads.map fun h => s!"fun{String.join (ctxs[h]!.map fun _ => " _")} w' => .done (.error w')")})
  | j' + 1 => ({", ".intercalate (heads.map fun h => s!"fun{binds h} w' => node_{p}_{h} c'{from_ h}{binds h} w'")})"
      for h in heads do run s!"abbrev loop_{p}_{h} (c' j' : Nat) : {type h} := (loops_{p} c' j'){at_ heads.length (heads.idxOf h)}"
    let start (t : Nat) (j : String) (args : List String) (w : String) := if isHead t then s!"loop_{p}_{t} c' {j}{spaced args} {w}" else s!"node_{p}_{t} c'{loops j t}{spaced args} {w}"
    let needs := bodies[p]!.sig.needs
    let gives := entry.gives [] (vars needs)
    run s!"def part_{p} (c' : Nat){binders needs} (w' : Around P) : {ret} := {match entry.target with | .inr e => s!".done (.ok (w', ⟨⟨{e}, (Nat.le_of_ble_eq_true rfl)⟩, {tupleS gives}⟩))" | .inl t => start t "c'" gives "w'"}"
    -- The proof.
    let _P' := s!"(P := P) ⟨{p}, (Nat.le_of_ble_eq_true rfl)⟩"
    let P'' := s!"(P := P) (p := ⟨{p}, (Nat.le_of_ble_eq_true rfl)⟩)"
    let here := s!"(⟨{p}, (Nat.le_of_ble_eq_true rfl)⟩ : Fin P.world.sigs.size)"
    run s!"noncomputable abbrev table_{p} (c' : Nat) : Tab (n := ctxs_{p}.size) fun i => Nat → Env tsuTypes (there ctxs_{p} sig_{p}.outs (.node i)) → Around P → {ret} := {table ((List.range made.size).map fun i => s!"as% fun (j' : Nat) (e' : Env tsuTypes ctx_{p}_{i}) (w' : Around P) => {start i "j'" (fields "e'" ctxs[i]!) "w'"}")}"
    run s!"noncomputable abbrev fs_{p} (c' : Nat) : (i : Fin ctxs_{p}.size) → Nat → Env tsuTypes (there ctxs_{p} sig_{p}.outs (.node i)) → Around P → {ret} := fun i => (table_{p} c').get i"
    let one (k : Nat) := s!"(p := ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩) (f := fun n (e' : Env tsuTypes sig_{k}.needs) w' => part_{k} n{spaced (fields "e'" bodies[k]!.sig.needs)} w')"
    run s!"noncomputable def calls_{p} : Nat → Calls P := {(calls p).foldl (fun c k => s!"also ({c}) {one k}") "base"}"
    run s!"theorem calls_{p}_same : ∀ p', Same p' fun n => calls_{p} n p' := {(calls p).foldl (fun c k => s!"also_same ({c}) (part_{k}_same)") "base_same"}"
    let head := s!"(fun i : Nat => [{", ".intercalate (heads.map toString)}].contains i)"
    let rank := s!"(fun i : Nat => [{", ".intercalate ((List.range made.size).map fun i => toString ((nodes.idxOf? i).getD 0))}].getD i 0)"
    for (m, i) in made.zipIdx do
      let k := m.outs.length
      let old := fields "e'" ctxs[i]!
      let args := tupleS (m.argsOf old)
      let there_ := s!"(follow (P := P) block_{p}_{i} (goOf (P := P) (fs_{p} c') j') e')"
      let sig := match m.kind with | .act | .fn .. => s!"({sigText m.sig} : Sig)" | _ => m.sigName
      let cases (d w : String) := if k == 0 then s!"on0_eq (α := {ret}) {d} (g := as% ({there_} (as% ({w}, {d}))))" else
        s!"on{k}_eq (α := {ret}) {d} (g := as% fun (d : Did tsuTypes {sig}) => {there_} (as% ({w}, d))){String.join (m.outs.zipIdx.map fun (o, n) => s!" (f{n} := fun e'' => {to (s!"(loop_{p}_{·} c' j')") o w old (fields "e''" o.names)})")}{String.join (List.replicate k " (fun _ => same%)")}"
      let then_ (t s : String) := s!"Task.andThen_congr (t := {t}) (g := as% {there_}) fun x' => {cases s!"(x'.2 : Did tsuTypes {s})" "x'.1"}"
      run s!"theorem step_{p}_{i} (c' j' : Nat) (e' : Env tsuTypes ctx_{p}_{i}) (w' : Around P) : {start i (if isHead i then "(j' + 1)" else "j'") old "w'"} = nodeOf (P := P) (calls_{p} c') block_{p}_{i} (goOf (P := P) (fs_{p} c') j') e' w' :=
  as% ({match m.kind with
    | .fn f slots shared =>
      let (d, w) := if shared then fnCode f slots (m.argsOf old) else (s!"(({f}).run {args} ()).1", "w'")
      cases s!"({d} : Did tsuTypes {sigText m.sig})" w
    | .act => then_ s!"Tsunagi.Fun.act (P := P) {m.sigName} {args} w'" sig
    | .call k => then_ s!"part_{k} c'{spaced (m.argsOf old)} w'" sig
    | .apart k => then_ s!"Tsunagi.Fun.apart (P := P) ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl {args} (fun w' => part_{k} c'{spaced (m.argsOf old)} w') w'" sig
    | .other => then_ s!"Tsunagi.Fun.does (P := P) (base 0) (home := {q (homeOf bodies[p]!.name)}) ({m.op} : Op P.world _ {m.sigName}) {args} w'" sig})"
    let each (l : List String) := l.foldr (fun x r => s!"(Each.cons (Nat.le_of_ble_eq_true rfl) {x} {r})") "Each.nil"
    run s!"theorem zeros_{p} (c : Nat) : Each (fun i : Fin (P.body {here}).ctxs.size => {head} i = true → ∀ env w, fs_{p} c i 0 env w = .done (.error w)) 0 := {each ((List.range made.size).map fun i => if isHead i then "(fun _ _ _ => same%)" else "(no same%)")}"
    run s!"theorem steps_{p} (c : Nat) : Each (fun i : Fin (P.body {here}).ctxs.size => ∀ j env w, fs_{p} c i (j + ({head} i).toNat) env w = node {P''} (calls_{p} c) (goOf (P := P) (fs_{p} c) j) i env w) 0 := {each ((List.range made.size).map fun i => s!"(as% (step_{p}_{i} c))")}"
    run s!"theorem part_{p}_same : Same {here} (as% fun n (e' : Env tsuTypes sig_{p}.needs) (w' : Around P) => part_{p} n{spaced (fields "e'" needs)} w') :=
  as% (same_of {P''} (calls_{p}) (calls_{p}_same) (fs_{p}) {head} {rank} (fun c i => (zeros_{p} c).all i (Nat.zero_le _)) (fun c i => (steps_{p} c).all i (Nat.zero_le _)) (by decide +kernel))"
  let init := s!"({String.join (l.filterMap fun | .cell _ l _ => some s!"_root_.{underDot l `init}, " | _ => none)}())"
  run s!"def cells0 : Env tsuTypes W.cells := {init}"
  let needs := bodies[main]!.sig.needs
  run s!"/-- `main` as a function. So often it goes round before it gives up: that is never. -/
def start : Live P := live P (as% fun n (e' : Env tsuTypes sig_{main}.needs) (w' : Around P) => part_{main} n{spaced (fields "e'" needs)} w') (as% part_{main}_same) 4611686018427387904"
  run "theorem start_at : start.at = P.start := live_at .."
  run "def runs : IO Unit := P.run cells0 start"
  run "end"
  for (k, n, t) in ← times.get do logInfo m!"{t} ms, {n} times: {(k.take 40).toString}"
  if let some file ← IO.getEnv "TSU_DUMP" then
    let types := s!"abbrev tsuTypes : Tsunagi.Core.Types := [{", ".intercalate (names.types.map ("_root_." ++ written ·))}]"
    let written_ ← texts.get
    IO.FS.writeFile file ("\n".intercalate (written_[0]! :: types :: (written_.toList.drop 1).dropLast ++ ["end"]) ++ "\n")
  logInfo m!"{order.size} parts of {bodies.size}, {(all.toList.map (·.1.size)).sum} nodes"
end Tsunagi.Fun
end
