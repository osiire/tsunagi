module
public import Tsunagi.Run.Once
public meta import Tsunagi.Syntax
public meta import Lean.Elab.Command
/-! `tsu functions`, after `tsu main`: writes the program as a typed graph, each part as plain functions, and for each part the proof that both do the same.
`tsu once A B`: the same for the parts of these libraries, once for all programs. `tsu once` alone: for all parts that were not made yet, for the files of an application. `tsu once 1 of 3`: for a third of those.

A part is always written without the program around it. The numbers that a program gives to types, parts, states and cells are not known there. They come from one function `N`, which finds
the number by the name. `Keys` says for a library, and `Needs` for one part, that there is at each number what the name says. Only at the end the parts are joined to a program, which gives its own `N`.
So nothing but that looks at the whole program, and the parts of a library are the same for all.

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

/-- What an operation is about, for a library that does not know its number. -/
inductive About
  | state (k : Nat) (opens : Bool) | duty (k : Nat) (opens : Bool) | pool (k : Nat) (takes : Bool) | queue (k : Nat) (word : String) | later (word : String) (part : Nat)
  deriving Inhabited
inductive Kind | act | fn (name slots : String) (cells : Bool) | when_ (name slots : String) | call (part : Nat) | apart (part : Nat) | other (about : About)
structure Out where
  /-- What there is on the way: the results by their names here, and what was left. -/
  there : Ctx
  target : Nat ⊕ Nat
  names : Ctx
  fits : String
  /-- What the target gets, from the names of what comes and what was there. -/
  gives : List String → List String → List String
instance : Inhabited Out := ⟨⟨[], .inl 0, [], "", fun _ => id⟩⟩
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
instance : Inhabited Made := ⟨⟨"", .act, false, false, ⟨[], []⟩, "", "", [], [], [], id, []⟩⟩

/-- One of `n` in a tuple. -/
def at_ (n i : Nat) : String := String.join (List.replicate i ".2") ++ (if i + 1 == n then "" else ".1")
def vars (Γ : Ctx) : List String := Γ.zipIdx.map fun ((x, _), i) => if (Γ.take i).any (·.1 == x) then s!"«{x}»{i}" else s!"«{x}»"
def binders (Γ : Ctx) : String := String.join (((vars Γ).zip Γ).map fun (x, _, t) => s!" ({x.replace "»" "»"} : Ty.den tsuTypes ({reprStr t}))")
def arrows (Γ : Ctx) : String := String.join (Γ.map fun (_, t) => s!"Ty.den tsuTypes ({reprStr t}) → ")
def spaced (l : List String) : String := String.join (l.map (" " ++ ·))

/-- With `TSU_TIMES` in the environment, that file gets how long each took. -/
def run (text : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok s =>
    let a ← IO.monoMsNow
    -- What an editor wants to know of each word would be far too much here, and nobody looks at this text there.
    withEnableInfoTree false (elabCommand s)
    if let some f ← IO.getEnv "TSU_TIMES" then
      let b ← IO.monoMsNow
      (← IO.FS.Handle.mk f .append).putStrLn s!"{b} {b - a} {text.length} {(((text.replace "\n" " ").take 60).toString)}"
  | .error e => throwError "{e}\n{text}"

/-! ## Parts that were made once -/

/-- What a program must say of itself. The first five are for a library, the others for one part. -/
inductive Key
  | type (name : String) | state (name : String) | duty (name : String) | pool (name : String) | queue (name : String)
  | part (name : String) | goes (name : String) | slots (cells : List String) | needs (name : String)
  deriving Inhabited, BEq
/-- Parts that were made once. They stand in the namespace `space`, with their place in `parts` as their number. -/
structure Made' where
  space : String
  keys : List Key
  parts : List (String × List Key)
  deriving Inhabited
initialize madeOnce : SimplePersistentEnvExtension Made' (Array Made') ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun all => all.foldl (init := #[]) fun out l => out ++ l }
def spaceOf (home : String) : String := "Once_" ++ home.replace "." "_"
/-- The number by which `N` knows a name. Two names with the same one would only be an error. -/
def idOf (kind name : String) : Nat := (hash (kind ++ " " ++ name)).toNat % 4611686018427387904

/-- Where a text is written, and so what the names and numbers in it become. -/
structure Place where
  names : Names := {}
  /-- The parts, by number, and where each of them was made: the namespace and the number in it. -/
  parts : Array String := #[]
  made : Array (String × Nat) := #[]
  /-- The namespace that is written now, or nothing if it is the program that joins them. -/
  here : Option String := none
  /-- The part that is written now, and in which field it has what another part needs. -/
  part : Nat := 0
  field : Nat → String := fun _ => ""

def kindsN := ["sig", "ctx", "ctxs"]
def kindsF := ["fn", "run"]
def kindsW := ["op", "block", "body"]
def kindsP := ["node", "loop", "loops", "part", "table", "fs", "step", "zeros", "steps", "falls", "Knows", "doeszero", "doesstep", "doessame", "does"]
def digits (s : String) : Option Nat := if s.isEmpty then none else s.toNat?
/-- `node_3_1` as its kind and its numbers. -/
def tokenOf (x : String) : Option (String × List Nat) := match x.splitOn "_" with
  | [k, a] => (digits a).map fun a => (k, [a])
  | [k, a, b] => (digits a).bind fun a => (digits b).map fun b => (k, [a, b])
  | _ => none

/-- One name in a text. `def_`: it is defined here. `inside`: the kind of what is defined around it. -/
def Place.name (c : Place) (def_ : Bool) (inside x : String) : String := Id.run do
  let parts := x.splitOn "."
  let head := parts.headD ""; let tail := String.join ((parts.drop 1).map ("." ++ ·))
  if c.here.isSome then
    if head == "tsuTypes" then return "T" ++ tail
    if head == "W" then return (if kindsP.contains inside then "P.world" else "W") ++ tail
  let some (kind, numbers) := tokenOf head | return x
  let isN := kindsN.contains kind; let isF := kindsF.contains kind; let isP := kindsP.contains kind
  unless isN || isF || isP || kindsW.contains kind do return x
  let some here := c.here |
    if isN || def_ || isF then return x
    let (space, n) := c.made[numbers[0]!]!
    return s!"({space}.{"_".intercalate (kind :: toString n :: (numbers.drop 1).map toString)}{if isP then " (P := P)" else ""} needs_{numbers[0]!}){tail}"
  -- Functions and operations have numbers of their own.
  let own := isF || kind == "op"
  let (space, n) := if own then (here, numbers[0]!) else c.made[numbers[0]!]!
  let named := "_".intercalate (kind :: toString n :: (numbers.drop 1).map toString)
  if def_ then return named ++ (if isN then " (N : Nat → Nat)" else if isF then " (k : Keys W N)" else s!" (k : Needs_{(c.made[c.part]!).2} {if isP then "P.world" else "W"} N)")
  let named := if space == here then named else space ++ "." ++ named
  return s!"({named} {if isN then "N" else if isF then (if kindsF.contains inside then "k" else "k.k") else if own || numbers[0]! == c.part then "k" else "k." ++ c.field numbers[0]!}){tail}"

/-- The number after `Val.own` and the like, as the name behind it. -/
def Place.number (c : Place) (word : String) (n : Nat) : String :=
  if c.here.isNone then toString n else
    let id (kind : String) (x : Option String) := s!"(N {idOf kind (x.getD "")})"
    if word.endsWith "Val.own" then id "type" c.names.types[n]?
    else if word.endsWith "Res.own" then id "state" (c.names.states[n]?.map (·.name))
    else if word.endsWith "Val.to" || word.endsWith "Thing.inbox" then id "queue" (c.names.queues[n]?.map (·.name))
    else if word.endsWith "Ty.duty" then id "duty" (c.names.duties[n]?.map (·.name))
    else id "part" c.parts[n]?

/-- Goes through a text and leaves alone what is in quotes. -/
def Place.text (c : Place) (s : String) : String := Id.run do
  let l := s.toList.toArray
  let letter (x : Char) := x.isAlphanum || x == '_' || x == '.' || x == '\''
  let mut out := ""; let mut i := 0; let mut last := ""; let mut inside := ""
  for _ in [0:l.size] do
    if i ≥ l.size then break
    let x := l[i]!
    if x == '"' || x == '«' then
      let close := if x == '"' then '"' else '»'
      let mut j := i + 1
      for _ in [0:l.size] do
        if j ≥ l.size || l[j]! == close then break
        j := if x == '"' && l[j]! == '\\' then j + 2 else j + 1
      out := out ++ String.ofList (l.extract i (j + 1)).toList; i := j + 1; last := ""
    else if letter x then
      let mut j := i
      for _ in [0:l.size] do if j < l.size && letter l[j]! then j := j + 1 else break
      let word := String.ofList (l.extract i j).toList
      let defines := ["def", "abbrev", "theorem", "structure"].contains last
      if defines then inside := ((tokenOf word).map (·.1)).getD inside
      let isNumber := word.toNat?.isSome && ["Val.own", "Res.own", "Ty.later", "Ty.duty", "Val.to", "Thing.inbox"].any fun e => last.endsWith e
      out := out ++ (if isNumber then c.number last word.toNat! else c.name defines inside word)
      last := word; i := j
    else
      out := out.push x; i := i + 1
      unless x == ' ' do last := ""
  return out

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
      todo := nodes.flatMap (fun n => n.op :: (ofFuture ["spawn", "begin", "await", "forget", "orRead"] n.op).toList) ++ types ++ todo
    | some (.fn _ _ _ _ r w _) => todo := r ++ w ++ todo
    | _ => pure ()
  return usedQueues (l.filter fun i => match i with | .part .. | .fn .. | .cell .. => have_.contains i.name | _ => true)

/-- The functions that may wait. -/
def whensIn (l : List Item) : List String := l.filterMap fun | .fn n _ _ _ _ _ m => if m.waits? then some n else none | _ => none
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
  let whens := whensIn l
  let (_, found) := p.problems fnSigs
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
        cands := cands ++ [if whens.contains n.op then (s!".when_ fn_{k} {slotsS slots}", .when_ s!"fn_{k}" (slotsS slots), s, s!"(fn_{k}).sig")
          else (s!".fn fn_{k} {slotsS slots}", .fn s!"fn_{k}" (slotsS slots) (!used.isEmpty), s, s!"(fn_{k}).sig")]
      if let some k := index n.op then
        let s := bodies[k]!.sig
        cands := cands ++ [if apart.contains n.op && !s.outs.isEmpty then (s!".apart ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl rfl", .apart k, s, s!"sig_{k}") else (s!".call ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩", .call k, s, s!"sig_{k}")]
      for (word, f) in [(".begin", fun (s : Sig) k => s.beginning k), (".await", fun s k => s.awaiting k), (".forget", fun _ k => forgetting k), (".spawn", fun s _ => s.spawning)] do
        let part := (n.op.dropEnd word.length).toString
        if n.op.endsWith word && (word == ".spawn" || apart.contains part) then if let some k := index part then
          let s := f bodies[k]!.sig k
          cands := cands ++ [(s!"{word} ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl{if word == ".forget" || word == ".spawn" then "" else " rfl"}", .other (.later word k), s, s!"({sigText s} : Sig)")]
      for (s, k) in p.names.states.zipIdx do if let some t := s.state then
        if n.op == s.name ++ ".make" then cands := cands ++ [(s!".make ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other (.state k false), t.making k, s!"({sigText (t.making k)} : Sig)")]
        if n.op == s.name ++ ".open" then cands := cands ++ [(s!".open_ ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other (.state k true), t.opening k, s!"({sigText (t.opening k)} : Sig)")]
      for (s, k) in p.names.duties.zipIdx do
        let t := s.duty
        if n.op == s.name ++ ".make" then cands := cands ++ [(s!".owe ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other (.duty k false), t.making k, s!"({sigText (t.making k)} : Sig)")]
        if n.op == s.name ++ ".open" then cands := cands ++ [(s!".settle ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩ rfl", .other (.duty k true), t.opening k, s!"({sigText (t.opening k)} : Sig)")]
      for (s, k) in p.names.queues.zipIdx do
        let t := s.queue
        for (word, op, sig) in [(".open", "openBox", Queue.opening k), (".close", "closeBox", Queue.closing k), (".send", "post", t.sending k), (".receive", "receive", t.receiving k), (".receiveBy", "receiveBy", t.receivingBy k)] do
          if n.op == s.name ++ word then cands := cands ++ [(s!".{op} ⟨{k}, (Nat.le_of_ble_eq_true rfl)⟩", .other (.queue k op), sig, s!"({sigText sig} : Sig)")]
      for (s, k) in p.names.pools.zipIdx do
        let t := s.pool
        let pool := s!"(p := ⟨{q t.home}, {reprStr t.res}, {t.most}⟩)"
        let seat := String.join (List.replicate k "(.skip ") ++ ".here" ++ String.join (List.replicate k ")")
        if n.op == s.name ++ ".put" then cands := cands ++ [(s!".put {pool} {seat} rfl", .other (.pool k false), t.putting, s!"({sigText t.putting} : Sig)")]
        if n.op == s.name ++ ".take" then cands := cands ++ [(s!".take {pool} {seat} rfl", .other (.pool k true), t.taking, s!"({sigText t.taking} : Sig)")]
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
          outs := outs ++ [{ there := Ρ.rename name ++ rest, target, names := Ρ, fits := fitsS f, gives := fun old new => fitsV any f (new ++ (takeV any take old).2) }]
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
    all := all.push (made, ctxs, { there := b.needs, target, names := [], fits := fitsS f, gives := fun _ new => fitsV any f new })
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

/-- A function of a library where the numbers of the types are not known: at each value that has a type of its own the equation of `Keys` is used, which costs nothing when it runs. -/
def wrappedOnce (type : Nat → String) (cells : Ctx) (sig : Sig) (lean : String) (reads writes : List String) (manner : Manner) : String :=
  let vars (p : String) (n : Nat) := (List.range n).map (s!"{p}{·}")
  let (a, outs) := manner.own sig; let r := vars "r" reads.length; let w := vars "w" writes.length; let n := vars "n" writes.length
  let tyOf (c : String) : Ty := (cells.lookup c).getD (.val .nat)
  let cast (way : String) (t : Ty) (x : String) := match t with | .val (.own i) => s!"({type i}.{way} {x})" | _ => x
  let into (Γ : List Ty) (l : List String) := (Γ.zip l).map fun (t, x) => cast "mp" t x
  let call := " ".intercalate (s!"_root_.{(underDot lean `run)}" :: into (sig.needs.map (·.2)) a ++ into (reads.map tyOf) r ++ into (writes.map tyOf) w)
  let after := tupleS (r ++ (writes.zip n).map fun (c, x) => cast "mpr" (tyOf c) x)
  let arms := manner.arms outs (new := tuple' n ++ ", ()") (after := after) fun i =>
    let Γ := (sig.outs[i]?.map (·.2)).getD []
    let g := if Γ.any fun | (_, .val (.own _)) => true | _ => false then tupleS ((Γ.zip (fields "g" Γ)).map fun ((_, t), x) => cast "mpr" t x) else "g"
    (manner.inject outs i "g", s!"⟨{i}, {g}⟩")
  let arms := arms.map (·.replace ", ()) => " ", _) => ")
  s!"fun {tuple' (a ++ vars "_d" (sig.needs.length - a.length))} {tuple' (r ++ w)} => match {call} with{String.join arms}"

/-- What there is for each number, as a tree, so that it is found with few comparisons. -/
partial def treeS (none_ : String) (l : Array (Nat × String)) : String :=
  if l.size == 0 then none_ else if l.size == 1 then l[0]!.2 else
    let m := l.size / 2
    s!"(bif Nat.ble {l[m]!.1} h then {treeS none_ (l.extract m l.size)} else {treeS none_ (l.extract 0 m)})"
def tableS (l : List String) : String := s!"⟨#[{", ".intercalate (l.zipIdx.map fun (x, i) => s!"⟨⟨{i}, (Nat.le_of_ble_eq_true rfl)⟩, {x}⟩")}], rfl, right_of rfl⟩"
def targetS : Nat ⊕ Nat → String | .inl i => s!".node ⟨{i}, (Nat.le_of_ble_eq_true rfl)⟩" | .inr i => s!".exit ⟨{i}, (Nat.le_of_ble_eq_true rfl)⟩"
def fieldS : Option (String × Val) → String | none => "none" | some (x, v) => s!"some ({q x}, {reprStr v})"
def startsS : List String := ["@[expose] public section", "open Tsunagi.Core Tsunagi.Fun", "set_option maxRecDepth 10000", "set_option linter.all false", "set_option linter.defProp false"]

/-- The parts that a part asks for, by number. -/
def callsOf (made : Array Made) : List Nat := (made.toList.filterMap fun m => match m.kind with | .call k | .apart k => some k | _ => none).eraseDups
/-- All parts, callees first. -/
def orderOf (all : Array (Array Made × Array Ctx × Out)) : Array Nat := Id.run do
  let calls := all.map fun a => callsOf a.1
  let mut done : Array Bool := .replicate all.size false
  let mut order : Array Nat := #[]
  for _ in [0:all.size] do
    let before := order.size
    for i in [0:all.size] do if !done[i]! && calls[i]!.all (done[·]!) then order := order.push i; done := done.set! i true
    if order.size == before then break
  return order

/-- `on25` and so on, as `on24` in `Tsunagi/Run/Functions.lean`. So many outcomes are rare, so each file makes those that it needs. -/
def onS (n : Nat) : List String :=
  let each (sep : String) (f : Nat → String) := sep.intercalate ((List.range n).map f)
  let rest (f : Nat → String) := String.join ((List.range (n - 1)).map fun i => " " ++ f (i + 1))
  let sig := "{α : Type 1} {needs : Ctx} {" ++ each " " (s!"a{·}") ++ "} (d : Did T ⟨needs, [" ++ each ", " (s!"a{·}") ++ "]⟩)"
  [s!"@[inline] def on{n} {sig} {each " " fun i => s!"(f{i} : Env T a{i}.2 → α)"} : α := onFirst d f0 fun d => on{n - 1} d{rest (s!"f{·}")}",
   s!"theorem on{n}_eq {sig} {each " " fun i => "{f" ++ toString i ++ " : Env T a" ++ toString i ++ ".2 → α}"} \{g : Did T ⟨needs, [{each ", " (s!"a{·}")}]⟩ → α} {each " " fun i => s!"(h{i} : ∀ e, f{i} e = g ⟨⟨{i}, Nat.le_of_ble_eq_true rfl⟩, e⟩)"} : on{n} d {each " " (s!"f{·}")} = g d := onFirst_eq d h0 fun d => on{n - 1}_eq d (g := fun d => g (onUp d)){rest (s!"h{·}")}"]

/-- Writes these parts in a namespace. All others that they ask for are already there. -/
def writeParts (space : String) (mine : List String) (l : List Item) (c : Collected) (order : Array Nat) (places : Array (String × Nat)) : CommandElabM Made' := do
  let { names, fns, cells, p, fnSigs, fnCells, usedFns, usedActs, all } := c
  let bodies := p.bodies.toArray
  let here := order.toList.filter fun i => mine.contains bodies[i]!.name
  let place : Place := { names, parts := bodies.map (·.name), made := places, here := some space }
  let write (text : String) := run (place.text text)
  let plain (text : String) := run text
  for t in startsS do plain t
  -- Inside of `Tsunagi.Core`, so that no name of the program comes before one of ours.
  plain s!"namespace Tsunagi.Core.{space}"
  plain "variable {T : Types} {W : World T} {P : Prog T} {N : Nat → Nat}"
  for i in here do write s!"@[reducible] def sig_{i} : Sig := {sigText bodies[i]!.sig}"
  let most := here.foldl (fun n i => all[i]!.1.foldl (fun n m => max n m.outs.length) n) 0
  for n in [25:most + 1] do for t in onS n do plain t
  -- What the library must be told.
  let nameOf (i : Nat) := bodies[i]!.name
  let stateName (k : Nat) := (names.states[k]?.map (·.name)).getD ""
  let dutyName (k : Nat) := (names.duties[k]?.map (·.name)).getD ""
  let poolName (k : Nat) := (names.pools[k]?.map (·.name)).getD ""
  let queueName (k : Nat) := (names.queues[k]?.map (·.name)).getD ""
  let typeName (k : Nat) := names.types[k]?.getD ""
  let stateText (k : Nat) := match names.states[k]?.bind (·.state) with | some s => s!"(⟨{q s.home}, {reprStr s.base}, {fieldS s.field}, rfl⟩ : State)" | none => "UNKNOWN"
  let dutyText (k : Nat) := match names.duties[k]? with | some d => let d := d.duty; s!"(⟨{q d.home}, {fieldS d.field}⟩ : Owed)" | none => "UNKNOWN"
  let poolText (k : Nat) := match names.pools[k]? with | some d => let d := d.pool; s!"(⟨{q d.home}, {reprStr d.res}, {d.most}⟩ : Pool)" | none => "UNKNOWN"
  let queueText (k : Nat) := match names.queues[k]? with | some d => s!"(⟨{reprStr d.val}, {d.most}⟩ : Queue)" | none => "UNKNOWN"
  let cellsOf (f : String) : List String := (fnCells.lookup f).getD []
  let cellCtx (l : List String) : Ctx := l.map fun x => (x, (cells.lookup x).getD (.val .nat))
  let fnName (f : String) : String := (usedFns[((f.drop 3).toString.toNat?).getD 0]?).getD ""
  let kinds (i : Nat) := all[i]!.1.toList.map (·.kind)
  let mut keys : List Key := []
  let fnsHere := (here.flatMap fun i => (kinds i).filterMap fun | .fn f .. | .when_ f _ => some f | _ => none).eraseDups
  for f in fnsHere do
    let sig := (fnSigs.lookup (fnName f)).getD ⟨[], []⟩
    let own (Γ : Ctx) := Γ.filterMap fun | (_, .val (.own i)) => some (Key.type (typeName i)) | _ => none
    keys := keys ++ own sig.needs ++ sig.outs.flatMap (fun o => own o.2) ++ own (cellCtx (cellsOf (fnName f)))
  for i in here do keys := keys ++ (kinds i).filterMap fun
    | .other (.state k _) => some (.state (stateName k)) | .other (.duty k _) => some (.duty (dutyName k)) | .other (.pool k _) => some (.pool (poolName k)) | .other (.queue k _) => some (.queue (queueName k)) | _ => none
  keys := keys.eraseDups
  let no_ (x : Key) := (keys.idxOf? x).getD 0
  let line (x : Key) (j : Nat) : String := match x with
    | .type n => s!"\n  t{j} : T.getD (N {idOf "type" n}) Unit = _root_.{written n}"
    | .state n => s!"\n  q{j} : N {idOf "state" n} < W.states.length\n  e{j} : W.states[(⟨N {idOf "state" n}, q{j}⟩ : Fin W.states.length)] = {stateText (names.states.findIdx (·.name == n))}"
    | .duty n => s!"\n  q{j} : N {idOf "duty" n} < W.duties.length\n  e{j} : W.duties[(⟨N {idOf "duty" n}, q{j}⟩ : Fin W.duties.length)] = {dutyText (names.duties.findIdx (·.name == n))}"
    | .pool n => s!"\n  l{j} : Seat W.pools {poolText (names.pools.findIdx (·.name == n))}"
    | .queue n => s!"\n  q{j} : N {idOf "queue" n} < W.queues.length\n  e{j} : W.queues[(⟨N {idOf "queue" n}, q{j}⟩ : Fin W.queues.length)] = {queueText (names.queues.findIdx (·.name == n))}"
    | .part n => s!"\n  p{j} : N {idOf "part" n} < W.sigs.size\n  s{j} : W.sigs[(⟨N {idOf "part" n}, p{j}⟩ : Fin W.sigs.size)] = sig_{p.bodies.findIdx (·.name == n)}"
    | .goes n => s!"\n  g{j} : Sig.goes W.bases sig_{p.bodies.findIdx (·.name == n)} = true"
    | .slots c => s!"\n  c{j} : Slots W.cells {ctxText (cellCtx c)}"
    | .needs n => let (s, i) := places[p.bodies.findIdx (·.name == n)]!; s!"\n  y{j} : {if s == space then "" else s ++ "."}Needs_{i} W N"
  let lines (l : List Key) := String.join (l.zipIdx.map fun (x, j) => line x j)
  write s!"/-- What a program must say of itself to have these parts. -/\nstructure Keys (W : World T) (N : Nat → Nat) where\n  one : True := trivial{lines keys}"
  -- What each part needs beside that.
  let needsOf (i : Nat) : List Key := ((kinds i).flatMap fun
    | .call c => [.part (nameOf c), .needs (nameOf c)] | .apart c => [.part (nameOf c), .goes (nameOf c), .needs (nameOf c)]
    | .other (.later w c) => if w == ".forget" || w == ".spawn" then [.part (nameOf c)] else [.part (nameOf c), .goes (nameOf c)]
    | .fn f _ true | .when_ f _ => [.slots (cellsOf (fnName f))] | _ => []).eraseDups
  for i in here do write s!"structure Needs_{places[i]!.2} (W : World T) (N : Nat → Nat) where\n  k : Keys W N{lines (needsOf i)}"
  for f in fnsHere do
    let k := (f.drop 3).toString; let name := fnName f
    let sig := (fnSigs.lookup name).getD ⟨[], []⟩
    let (text, manner, more) := (l.findSome? fun
      | .fn n lean _ _ r w m => if n == name && (fns.lookup name).isSome then some (wrappedOnce (fun i => s!"k.t{no_ (.type (typeName i))}") cells sig lean r w m, m, m.more sig r w) else none
      | _ => none).getD (s!"Fn.run (fnOf% {q name} T)", .plain, "0")
    let used := ctxText (cellCtx (cellsOf name))
    -- What it calculates is nobody's business in the proofs. Without this Lean would try to run it there.
    write s!"@[inline, irreducible] def run_{k} : Env tsuTypes {ctxText sig.needs} → Env tsuTypes {used} → {if manner.waits? then s!"Option (Did tsuTypes {sigText sig})" else s!"Did tsuTypes {sigText sig}"} × Env tsuTypes {used} := {text}"
    write s!"abbrev fn_{k} : {manner.kind} tsuTypes := ⟨{sigText sig}, {used}, run_{k}, rfl, {more}⟩"
  let actsHere := here.flatMap fun i => all[i]!.1.toList.map (·.op)
  for k in usedActs do if actsHere.contains s!".act act_{k}" then plain s!"abbrev act_{k} := actOf% {k}"
  let mut opsSoFar := 0
  for p in here do
    let needed := needsOf p
    let at' (x : Key) := (needed.idxOf? x).getD 0
    let place := { place with part := p, field := fun i => s!"y{at' (.needs (nameOf i))}" }
    let write (text : String) := run (place.text text)
    let (made, ctxs, entry) := all[p]!
    let home := q (homeOf (nameOf p))
    let calls := callsOf made
    -- How the things of the program are written here.
    let partKey (c : Nat) : String × String × String := let n := nameOf c; let j := at' (.part n); (s!"(⟨N {idOf "part" n}, k.p{j}⟩ : Fin W.sigs.size)", s!"k.s{j}", s!"k.g{at' (.goes n)}")
    let stateKey (k : Nat) : String × String := let j := no_ (.state (stateName k)); (s!"(⟨N {idOf "state" (stateName k)}, k.k.q{j}⟩ : Fin W.states.length)", s!"k.k.e{j}")
    let dutyKey (k : Nat) : String × String := let j := no_ (.duty (dutyName k)); (s!"(⟨N {idOf "duty" (dutyName k)}, k.k.q{j}⟩ : Fin W.duties.length)", s!"k.k.e{j}")
    let queueKey (k : Nat) : String × String := let j := no_ (.queue (queueName k)); (s!"(⟨N {idOf "queue" (queueName k)}, k.k.q{j}⟩ : Fin W.queues.length)", s!"k.k.e{j}")
    let word : About → String | .queue _ w => w | .state _ o => if o then "open" else "make" | .duty _ o => if o then "settle" else "owe" | .later w _ => (w.drop 1).toString | .pool _ o => if o then "take" else "put"
    let with_ (kind : Kind) (rfl_ : String) : String := match kind with
      | .call c => let (i, s, _) := partKey c; s!"{i} {s}"
      | .apart c => let (i, s, g) := partKey c; s!"{i} {s} {g}{rfl_}"
      | .other (.later w c) => let (i, s, g) := partKey c; if w == ".forget" || w == ".spawn" then s!"{i} {s} rfl" else s!"{i} {s} {g}{rfl_}"
      | .other (.state k _) => let (i, e) := stateKey k; s!"{i} {e}"
      | .other (.duty k _) => let (i, e) := dutyKey k; s!"{i} {e}"
      | .other (.queue k _) => let (i, e) := queueKey k; s!"{i} {e}"
      | _ => ""
    let homed : About → String | .later .. | .queue .. => s!"(home := {home}) " | _ => ""
    let opText (m : Made) : String := match m.kind with
      | .call _ => s!"opCall {with_ m.kind " rfl"}"
      | .apart _ => s!"opApart {with_ m.kind " rfl"}"
      | .other (.pool k t) => s!".{if t then "take" else "put"} (p := {poolText k}) k.k.l{no_ (.pool (poolName k))} rfl"
      | .other a => s!"as% (op{(word a).capitalize} {homed a}{with_ m.kind " rfl"})"
      | _ => m.op
    -- The graph.
    let mut ops : Std.HashMap String String := {}
    let mut made' := made
    for (m, i) in made.zipIdx do
      match m.kind with
      | .act => pure ()
      | .fn f slots cells_ =>
        let slots := if cells_ then s!"k.c{at' (.slots (cellsOf (fnName f)))}" else slots
        made' := made'.set! i { m with kind := .fn f slots cells_, op := s!".fn {f} {slots}" }
      | .when_ f _ =>
        let slots := s!"k.c{at' (.slots (cellsOf (fnName f)))}"
        made' := made'.set! i { m with kind := .when_ f slots, op := s!".when_ {f} {slots}" }
      | _ =>
        unless ops.contains m.op do
          write s!"@[reducible] def op_{opsSoFar} : Op W {home} {m.sigName} := {opText m}"
          ops := ops.insert m.op s!"op_{opsSoFar}"; opsSoFar := opsSoFar + 1
        made' := made'.set! i { m with op := ops[m.op]! }
    let made := made'
    let unsure (t : String) := t.replace "(.res rfl)" "(.res (by first | rfl | exact le_refl _))"
    for (Γ, i) in ctxs.zipIdx do write s!"@[reducible] def ctx_{p}_{i} : Ctx := {ctxText Γ}"
    write s!"@[reducible] def ctxs_{p} : Array Ctx := #[{", ".intercalate ((List.range ctxs.size).map (s!"ctx_{p}_{·}"))}]"
    for (m, i) in made.zipIdx do
      let name := "fun " ++ String.join (m.name.map fun (a, b) => s!"| {q a} => {q b} ") ++ (if m.name.isEmpty then "x => x" else "| x => x")
      -- All types are written out. Lean knows them too, but needs longer to find them than to look at them.
      let ends : Nat ⊕ Nat → String | .inl t => s!"ctx_{p}_{t}" | .inr e => ctxText ((bodies[p]!.sig.outs[e]?.map (·.2)).getD [])
      let edges := ", ".intercalate (m.outs.zipIdx.map fun (o, j) => s!"⟨⟨{j}, (Nat.le_of_ble_eq_true rfl)⟩, ⟨{targetS o.target}, as% ({unsure o.fits} : Fits {ctxText o.there} {ends o.target})⟩⟩")
      let sig := match m.kind with | .act | .fn .. | .when_ .. => s!"({sigText m.sig} : Sig)" | _ => m.sigName
      let (closed, whole) := match m.kind with
        | .call _ => ("no (by rw [forks_call]; rfl)", "no (whole_call _ _ rfl)")
        | .apart _ => ("no (forks_apart ..)", "no (whole_apart ..)")
        | .act | .fn .. | .when_ .. | .other (.pool ..) | .other (.later ".forget" _) => ("no rfl", "no rfl")
        | .other a => (s!"no (forks_{word a} {homed a}{with_ m.kind " rfl"})", s!"no (whole_{word a} {homed a}{with_ m.kind " rfl"})")
      write s!"def block_{p}_{i} : Block W {home} ctxs_{p} sig_{p}.outs ctx_{p}_{i} :=
  blockOf (s := {sig}) (rest := {ctxText m.rest}) ({m.op}) (as% ({unsure m.take} : Take ctx_{p}_{i} {ctxText m.sig.needs} {ctxText m.rest})) ({name}) [{edges}] same% ({if m.closed then "fun _ => rfl" else closed}) ({if m.whole then "fun _ => rfl" else whole})"
    write s!"def body_{p} : Body W {home} sig_{p} := \{ ctxs := ctxs_{p}, block := {tableS ((List.range ctxs.size).map (s!"block_{p}_{·}"))}, entry := ⟨{targetS entry.target}, {unsure entry.fits}⟩, start := Fits.plan _ }"
    -- The functions.
    let apartText (k : Nat) (m : Made) (args : List String) := s!"apartAt (P := P) {with_ m.kind ""} {tupleS args} (fun w' => part_{k} c'{spaced args} w') w'"
    let otherText (m : Made) (args : String) := match m.kind with
      | .other (.state k o) => s!"{if o then "openAt" else "makeAt"} (P := P) {(stateKey k).1} {stateText k} {args} w'"
      | .other (.duty k o) => s!"{if o then "settleAt" else "oweAt"} (P := P) {(dutyKey k).1} {dutyText k} {args} w'"
      | .other (.later w c) => let (i, s, g) := partKey c; s!"{(w.drop 1).toString}At (P := P) {i}{if w == ".forget" then "" else " " ++ s}{if w == ".begin" then " " ++ g else if w == ".spawn" then " rfl" else ""} {args} w'"
      | .other (.queue k w) => let (i, e) := queueKey k; s!"{w}At (P := P) {i} {e} {args} w'"
      | _ => s!"Tsunagi.Fun.does (P := P) (base 0) (home := {home}) ({m.op} : Op P.world _ {m.sigName}) {args} w'"
    let partOf (k : Nat) := s!"fun n (e' : Env tsuTypes sig_{k}.needs) (w' : Around P) => part_{k} n{spaced (fields "e'" bodies[k]!.sig.needs)} w'"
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
        | .apart k => s!"({apartText k m m.args}).andThen fun x' => {on s!"(x'.2 : Did tsuTypes sig_{k})" "x'.1"}"
        | .when_ f slots => s!"(Tsunagi.Fun.waits (P := P) ({f}) {slots} {tupleS m.args} w').andThen fun x' => {on "x'.2" "x'.1"}"
        | .act => s!"(Tsunagi.Fun.act (P := P) {m.sigName} {tupleS m.args} w').andThen fun x' => {on "x'.2" "x'.1"}"
        | .other _ => s!"({otherText m (tupleS m.args)}).andThen fun x' => {on s!"(x'.2 : Did tsuTypes {m.sigName})" "x'.1"}"
      -- A head is only used by its loop. Inside of it a loop calls itself at once, and C goes round without using up the stack.
      write s!"{if isHead i || ways i ≤ 1 then "@[inline] " else ""}def node_{p}_{i} (c' : Nat){params}{binders ctxs[i]!} (w' : Around P) : {ret} :=\n  {code}"
    match heads with
    | [] => pure ()
    | [h] => write s!"def loop_{p}_{h} (c' : Nat) : Nat → {arrows ctxs[h]!}Around P → {ret}
  | 0{String.join (ctxs[h]!.map fun _ => ", _")}, w' => .done (.error w')
  | j' + 1{String.join ((vars ctxs[h]!).map (", " ++ ·))}, w' => node_{p}_{h} c'{loops "j'" h}{spaced (vars ctxs[h]!)} w'"
    | _ =>
      -- All circles of a part as one recursion. Definitions that are mutual would not unfold in the proofs.
      let type (h : Nat) := s!"({arrows ctxs[h]!}Around P → {ret})"
      let from_ (h : Nat) := spaced (reach[h]!.map fun g => s!"(loops_{p} c' j'){at_ heads.length (heads.idxOf g)}")
      let binds (h : Nat) := spaced (vars ctxs[h]!)
      write s!"def loops_{p} (c' : Nat) : Nat → {" × ".intercalate (heads.map type)}
  | 0 => ({", ".intercalate (heads.map fun h => s!"fun{String.join (ctxs[h]!.map fun _ => " _")} w' => .done (.error w')")})
  | j' + 1 => ({", ".intercalate (heads.map fun h => s!"fun{binds h} w' => node_{p}_{h} c'{from_ h}{binds h} w'")})"
      for h in heads do write s!"abbrev loop_{p}_{h} (c' j' : Nat) : {type h} := (loops_{p} c' j'){at_ heads.length (heads.idxOf h)}"
    let start (t : Nat) (j : String) (args : List String) (w : String) := if isHead t then s!"loop_{p}_{t} c' {j}{spaced args} {w}" else s!"node_{p}_{t} c'{loops j t}{spaced args} {w}"
    let needs := bodies[p]!.sig.needs
    let gives := entry.gives [] (vars needs)
    write s!"def part_{p} (c' : Nat){binders needs} (w' : Around P) : {ret} := {match entry.target with | .inr e => s!".done (.ok (w', ⟨⟨{e}, (Nat.le_of_ble_eq_true rfl)⟩, {tupleS gives}⟩))" | .inl t => start t "c'" gives "w'"}"
    -- The proof.
    write s!"noncomputable abbrev table_{p} (c' : Nat) : Tab (n := ctxs_{p}.size) fun i => Nat → Env tsuTypes (there ctxs_{p} sig_{p}.outs (.node i)) → Around P → {ret} := {tableS ((List.range made.size).map fun i => s!"as% fun (j' : Nat) (e' : Env tsuTypes ctx_{p}_{i}) (w' : Around P) => {start i "j'" (fields "e'" ctxs[i]!) "w'"}")}"
    write s!"noncomputable abbrev fs_{p} (c' : Nat) : (i : Fin ctxs_{p}.size) → Nat → Env tsuTypes (there ctxs_{p} sig_{p}.outs (.node i)) → Around P → {ret} := fun i => (table_{p} c').get i"
    let head := s!"(fun i : Nat => [{", ".intercalate (heads.map toString)}].contains i)"
    let rank := s!"(fun i : Nat => [{", ".intercalate ((List.range made.size).map fun i => toString ((nodes.idxOf? i).getD 0))}].getD i 0)"
    -- Not a structure: Lean takes much longer for one.
    write s!"abbrev Knows_{p} (C : Nat → Calls P) : Prop := {if calls.isEmpty then "True" else " ∧ ".intercalate (calls.map fun c => let (i, s, _) := partKey c; s!"(∀ (n : Nat) (e' : Env tsuTypes sig_{c}.needs) (w' : Around P), callAt (C n) {i} {s} e' w' = part_{c} n{spaced (fields "e'" bodies[c]!.sig.needs)} w')")}"
    let knows := s!" (C : Nat → Calls P) (hC : Knows_{p} C)"
    for (m, i) in made.zipIdx do
      let k := m.outs.length
      let old := fields "e'" ctxs[i]!
      let args := tupleS (m.argsOf old)
      let there_ := s!"(follow (P := P) block_{p}_{i} (goOf (P := P) (fs_{p} c') j') e')"
      let sig := match m.kind with | .act | .fn .. | .when_ .. => s!"({sigText m.sig} : Sig)" | _ => m.sigName
      let cases (d w : String) := if k == 0 then s!"on0_eq (α := {ret}) {d} (g := as% ({there_} (as% ({w}, {d}))))" else
        s!"on{k}_eq (α := {ret}) {d} (g := as% fun (d : Did tsuTypes {sig}) => {there_} (as% ({w}, d))){String.join (m.outs.zipIdx.map fun (o, n) => s!" (f{n} := fun e'' => {to (s!"(loop_{p}_{·} c' j')") o w old (fields "e''" o.names)})")}{String.join (List.replicate k " (fun _ => same%)")}"
      let then_ (t : String) :=
        let b := s!"Task.andThen_congr (t := {t}) (g := as% {there_}) fun x' => {cases s!"(x'.2 : Did tsuTypes {sig})" "x'.1"}"
        let hC (c : Nat) := "hC" ++ at_ calls.length (calls.idxOf c)
        let all_ := with_ m.kind " rfl"
        let eq := match m.kind with
          | .call c => s!"(does_call (home := {home}) (C c') {all_} {args} w').trans ({hC c} c' {args} w')"
          | .apart c => s!"(does_apart (home := {home}) (C c') {all_} {args} w').trans (congrArg (fun f => apartAt (P := P) {with_ m.kind ""} {args} f w') (funext fun w' => {hC c} c' {args} w'))"
          | .other (.later w _) => s!"does_{(w.drop 1).toString} (home := {home}) (C c') {all_} {args} w'"
          | .other (.pool ..) | .act | .fn .. | .when_ .. => ""
          | .other a => s!"does_{word a} {homed a}(C c') {all_} {args} w'"
        if eq.isEmpty then s!"as% ({b})" else
          s!"Eq.trans (b := Tsunagi.Fun.Task.andThen ({t}) {there_}) (as% ({b})) (congrArg (fun t => Tsunagi.Fun.Task.andThen t {there_}) (as% ({eq}) : Tsunagi.Fun.does (P := P) (home := {home}) (C c') {m.op} {args} w' = {t}).symm)"
      write s!"theorem step_{p}_{i}{knows} (c' j' : Nat) (e' : Env tsuTypes ctx_{p}_{i}) (w' : Around P) : {start i (if isHead i then "(j' + 1)" else "j'") old "w'"} = nodeOf (P := P) (C c') block_{p}_{i} (goOf (P := P) (fs_{p} c') j') e' w' :=
  {match m.kind with
    | .fn f slots shared =>
      -- With what comes then written out, as Lean would not find it below a loop.
      let next := s!"fun d' w' => on{k} d'{String.join (m.outs.map fun o => s!" (fun e'' => {to (s!"(loop_{p}_{·} c' j')") o "w'" old (fields "e''" o.names)})")}"
      if shared then s!"as% (Eq.trans (c := Tsunagi.Fun.Task.andThen (Tsunagi.Fun.owns (P := P) ({f}) {slots} {args} w') (as% {there_})) (Tsunagi.Fun.owning_eq (P := P) ({f}) {slots} {args} w' (α := Around P × Did tsuTypes sig_{p}) ({next})) ({then_ s!"Tsunagi.Fun.owns (P := P) ({f}) {slots} {args} w'"}))"
      else "as% (" ++ cases s!"((({f}).run {args} ()).1 : Did tsuTypes {sigText m.sig})" "w'" ++ ")"
    | .when_ f slots => then_ s!"Tsunagi.Fun.waits (P := P) ({f}) {slots} {args} w'"
    | .act => then_ s!"Tsunagi.Fun.act (P := P) {m.sigName} {args} w'"
    | .call k => then_ s!"part_{k} c'{spaced (m.argsOf old)} w'"
    | .apart k => then_ (apartText k m (m.argsOf old))
    | .other _ => then_ (otherText m args)}"
    let each (l : List String) := l.foldr (fun x r => s!"(Each.cons (Nat.le_of_ble_eq_true rfl) {x} {r})") "Each.nil"
    write s!"theorem zeros_{p} (c : Nat) : Each (fun i : Fin body_{p}.ctxs.size => {head} i = true → ∀ env w, fs_{p} c i 0 env w = .done (.error w)) 0 := {each ((List.range made.size).map fun i => if isHead i then "(fun _ _ _ => same%)" else "(no same%)")}"
    write s!"theorem steps_{p}{knows} (c : Nat) : Each (fun i : Fin body_{p}.ctxs.size => ∀ j env w, fs_{p} c i (j + ({head} i).toNat) env w = nodeOf (P := P) (C c) (body_{p}.block i) (goOf (P := P) (fs_{p} c) j) env w) 0 := {each ((List.range made.size).map fun i => s!"(as% (step_{p}_{i} C hC c))")}"
    -- One after the other: as one term the kernel would look at far too much at once.
    write s!"theorem falls_{p} : fallsIn (P := P) body_{p} {head} {rank} = true := same%"
    write s!"theorem doeszero_{p} : ∀ c (i : Fin body_{p}.ctxs.size), {head} i = true → ∀ env w, fs_{p} c i 0 env w = .done (.error w) := fun c i => (zeros_{p} c).all i (Nat.zero_le _)"
    write s!"theorem doesstep_{p}{knows} : ∀ c i j env w, fs_{p} c i (j + ({head} i).toNat) env w = nodeOf (C c) (body_{p}.block i) (goOf (fs_{p} c) j) env w := fun c i => (steps_{p} C hC c).all i (Nat.zero_le _)"
    write s!"theorem doessame_{p} : ∀ (n : Nat) (e' : Env tsuTypes sig_{p}.needs) (w' : Around P), part_{p} n{spaced (fields "e'" needs)} w' = goOf (fs_{p} n) n body_{p}.entry.target (body_{p}.entry.fits.run e') w' := fun _ _ _ => same%"
    write s!"theorem does_{p}{knows} : Does body_{p} C ({partOf p}) := ⟨fs_{p}, {head}, {rank}, doeszero_{p}, doesstep_{p} C hC, falls_{p}, doessame_{p}⟩"
  plain s!"end Tsunagi.Core.{space}"
  plain "end"
  return { space, keys, parts := mine.map fun n => (n, needsOf (p.bodies.findIdx (·.name == n))) }

/-- What is written is public, so what it is made of has to be that too. -/
def canWrite (ref : Syntax) : CommandElabM Unit := do
  unless ((← getEnv).setExporting true).contains ``Does do throwErrorAt ref "write `public import Tsunagi.Run.Once` at the top of the file"

/-- Where each part was made, or will be under `space`. -/
def placesOf (ref : Syntax) (made : List Made') (space : String) (mine : List String) (names : List String) : CommandElabM (Array (String × Nat)) :=
  names.toArray.mapM fun n => do
    if let some i := mine.idxOf? n then return (space, i)
    let some x := made.findSome? fun m => (m.parts.findIdx? (·.1 == n)).map (m.space, ·) | throwErrorAt ref "this needs {n}, so write `tsu once {written (homeOf n)}` before"
    return x

def makeOnce (ref : Syntax) (space : String) (mine : List String) : CommandElabM Unit := do
  let known_ ← known
  let l := reachedFrom mine known_
  let c ← collect ref l false
  let places ← placesOf ref (madeOnce.getState (← getEnv)).toList space mine (c.p.bodies.map (·.name))
  let m ← writeParts space mine l c (orderOf c.all) places
  modifyEnv (madeOnce.addEntry · m)

def once (ref : Syntax) (home : String) : CommandElabM Unit := do
  canWrite ref
  let mine := (← known).filterMap fun | .part n .. => if written (homeOf n) == home then some n else none | _ => none
  if mine.isEmpty then throwErrorAt ref "there is no part of {home}"
  makeOnce ref (spaceOf home) mine

/-- All that nobody made yet, for the files of an application: their parts call each other without regard to the namespace. -/
def onceRest (ref : Syntax) : CommandElabM Unit := do
  canWrite ref
  let before := (madeOnce.getState (← getEnv)).toList
  let mine := (← known).filterMap fun | .part n .. => if n == "main" || before.any (·.parts.any (·.1 == n)) then none else some n | _ => none
  if mine.isEmpty then throwErrorAt ref "all parts were made already"
  makeOnce ref (spaceOf ("of." ++ (← getEnv).mainModule.toString (escape := false))) mine

/-- The parts that nobody made yet in `n` groups of about the same size, so that Lean can make them side by side. No group needs a part of another. A part that would need several of them, or make one too large, is in none: it is left for a file that takes these groups. Every file that says this must come to the same groups, so nothing here depends on more than the parts. -/
def groupsOf (n : Nat) (l : List Item) (made : String → Bool) : Array (List String) := Id.run do
  let parts := l.filterMap fun | .part x _ _ _ nodes _ => some (x, nodes.flatMap fun n => n.op :: (ofFuture ["spawn", "begin", "await", "forget", "orRead"] n.op).toList, nodes.length) | _ => none
  let names := parts.map (·.1)
  -- Even a part with one node takes Lean as long as some nodes.
  let mut left := parts.filterMap fun (x, ops, size) => if x == "main" || made x then none else some (x, (ops.filter fun o => names.contains o && !made o).eraseDups, size + 4)
  let most := left.foldl (fun k x => k + x.2.2) 0 / n
  -- What belongs together, as one that needs the other. Callees come first, and what is not `placed` when nothing changes any more is left.
  let mut together : List (List String × Nat) := []
  for _ in [0:left.length] do
    let placed := together.flatMap (·.1)
    let (ready, later) := left.partition fun x => x.2.1.all placed.contains
    if ready.isEmpty then break
    left := later
    for (x, calls, size) in ready do
      let (needed, others) := together.partition fun g => calls.any g.1.contains
      let size := needed.foldl (fun k g => k + g.2) size
      if needed.isEmpty || size ≤ most then together := others ++ [(needed.flatMap (·.1) ++ [x], size)]
  -- The largest first, each to the group that has least.
  let mut groups : Array (List String × Nat) := .replicate n ([], 0)
  for g in (together.toArray.qsort fun a b => b.2 < a.2 || a.2 == b.2 && a.1.headD "" < b.1.headD "") do
    let least := (List.range n).foldl (fun k i => if groups[i]!.2 < groups[k]!.2 then i else k) 0
    groups := groups.modify least fun h => (h.1 ++ g.1, h.2 + g.2)
  return groups.map (·.1)
/-- Group `i` of `n`. If there are fewer groups, there is nothing to make, and that is no mistake: the program may have become smaller. -/
def onceGroup (ref i n : Syntax) : CommandElabM Unit := do
  canWrite ref
  let some i' := i.isNatLit? | throwUnsupportedSyntax
  let some n' := n.isNatLit? | throwUnsupportedSyntax
  unless 1 ≤ i' && i' ≤ n' do throwErrorAt i "write a number from 1 to {n'}"
  let l ← known
  let l := if l.any (·.name == "main") then reached l else l
  let before := (madeOnce.getState (← getEnv)).toList
  let mine := (groupsOf n' l fun x => before.any (·.parts.any (·.1 == x)))[i' - 1]!
  -- In the order in which they are known, as for all others.
  let mine := l.filterMap fun | .part x .. => if mine.contains x then some x else none | _ => none
  unless mine.isEmpty do makeOnce ref (spaceOf ("of." ++ (← getEnv).mainModule.toString (escape := false))) mine

/-- The parts of the program, and then all of them joined. Only this knows the numbers. -/
def functions (ref : Syntax) : CommandElabM Unit := do
  canMakeMain ref; canWrite ref
  let l := reached (← known)
  let before := (madeOnce.getState (← getEnv)).toList
  let c ← collect ref l false
  let { names, cells, p, all, .. } := c
  let bodies := p.bodies.toArray
  let mine := (p.bodies.map (·.name)).filter fun n => !before.any fun m => m.parts.any (·.1 == n)
  let order := orderOf all
  let places ← placesOf ref before "Once_" mine (p.bodies.map (·.name))
  let ownParts ← writeParts "Once_" mine l c order places
  let made := (ownParts :: before).filter fun m => places.any (·.1 == m.space)
  -- The list that `tsu main` made may be shorter: files that came after it have types too.
  let run (text : String) := run (text.replace "tsuTypes" "allTypes")
  let write (text : String) := run (({ names, parts := bodies.map (·.name), made := places } : Place).text text)
  for t in startsS do run t
  run "namespace Tsunagi.Core.Released"
  run s!"abbrev allTypes : Tsunagi.Core.Types := [{", ".intercalate (names.types.map ("_root_." ++ written ·))}]"
  for (b, i) in bodies.zipIdx do run s!"@[reducible] def sig_{i} : Sig := {sigText b.sig}"
  let states := names.states.filterMap (·.state); let duties := names.duties.map (·.duty); let pools := names.pools.map (·.pool)
  let homes := treeS "\"\"" (bodies.zipIdx.map fun (b, i) => (i, q (homeOf b.name)))
  run s!"@[reducible] def W : World tsuTypes := \{ states := [{", ".intercalate (states.map fun s => s!"⟨{q s.home}, {reprStr s.base}, {fieldS s.field}, rfl⟩")}], queues := [{", ".intercalate (names.queues.map fun d => s!"⟨{reprStr d.val}, {d.most}⟩")}], duties := [{", ".intercalate (duties.map fun d => s!"⟨{q d.home}, {fieldS d.field}⟩")}], pools := [{", ".intercalate (pools.map fun d => s!"⟨{q d.home}, {reprStr d.res}, {d.most}⟩")}], homes := fun h => {homes}, cells := {ctxText cells}, sigs := #[{", ".intercalate ((List.range bodies.size).map (s!"sig_{·}"))}] }"
  let ids := names.types.zipIdx.map (fun (n, i) => (idOf "type" n, i)) ++ names.states.zipIdx.map (fun (n, i) => (idOf "state" n.name, i))
    ++ names.duties.zipIdx.map (fun (n, i) => (idOf "duty" n.name, i)) ++ names.queues.zipIdx.map (fun (n, i) => (idOf "queue" n.name, i)) ++ p.bodies.zipIdx.map fun (n, i) => (idOf "part" n.name, i)
  run s!"/-- The numbers by which the parts find what they need. -/\n@[reducible] def N : Nat → Nat := fun h => {treeS "0" ((ids.toArray.qsort fun a b => a.1 < b.1).map fun (a, b) => (a, toString b))}"
  let lt := "Nat.le_of_ble_eq_true rfl"
  let value (x : Key) (j : Nat) : CommandElabM String := match x with
    | .type _ => pure s!"\n  t{j} := same%"
    | .state _ | .duty _ | .queue _ | .part _ => pure s!"\n  {if x matches .part _ then "p" else "q"}{j} := {lt}\n  {if x matches .part _ then "s" else "e"}{j} := same%"
    | .goes _ => pure s!"\n  g{j} := same%"
    | .slots c => return s!"\n  c{j} := {slotsS (← say ref (slotsIn cells (c.map fun x => (x, (cells.lookup x).getD (.val .nat)))))}"
    | .pool n => let k := names.pools.findIdx (·.name == n); pure s!"\n  l{j} := {String.join (List.replicate k "(.skip ")}.here{String.join (List.replicate k ")")}"
    | .needs n => pure s!"\n  y{j} := needs_{p.bodies.findIdx (·.name == n)}"
  for m in made do
    run s!"def keys_{m.space} : {m.space}.Keys W N where\n  one := trivial{String.join (← m.keys.zipIdx.mapM fun (x, j) => value x j)}"
  for i in order do
    let (space, n) := places[i]!
    let needs := ((made.findSome? fun m => if m.space == space then m.parts[n]? else none).map (·.2)).getD []
    run s!"def needs_{i} : {space}.Needs_{n} W N where\n  k := keys_{space}{String.join (← needs.zipIdx.mapM fun (x, j) => value x j)}"
  let shared := p.common (l.filterMap fun | .fn n _ _ _ r w _ => some (n, r ++ w) | _ => none) (whensIn l)
  let main := p.bodies.findIdx (·.name == "main")
  let far := bodies[main]!.sig == mainSig true
  write s!"def P : Prog tsuTypes := \{ world := W, body := {tableS ((List.range bodies.size).map (s!"as% body_{·}"))}, main := ⟨{main}, ({lt})⟩, far := {far}, plain := rfl, threads := {p.hired !(whensIn l).isEmpty}, common := {cells.map (shared.contains ·.1)}, stays := #{p.stays.toList} }"
  let partOf (k : Nat) := s!"fun n (e' : Env tsuTypes sig_{k}.needs) (w' : Around P) => part_{k} n{spaced (fields "e'" bodies[k]!.sig.needs)} w'"
  for i in order do
    let calls := callsOf all[i]!.1
    let (space, n) := places[i]!
    write s!"noncomputable def calls_{i} : Nat → Calls P := {calls.foldl (fun c k => s!"also ({c}) (p := ⟨{k}, ({lt})⟩) (f := as% {partOf k})") "base"}"
    write s!"theorem calls_{i}_same : ∀ p', Same p' fun n => calls_{i} n p' := {calls.foldl (fun c k => s!"also_same ({c}) (part_{k}_same)") "base_same"}"
    let knows := match calls.length with | 0 => "trivial" | 1 => "(fun _ _ _ => same%)" | _ => s!"⟨{", ".intercalate (calls.map fun _ => "fun _ _ _ => same%")}⟩"
    write s!"theorem part_{i}_same : Same (⟨{i}, ({lt})⟩ : Fin P.world.sigs.size) (as% {partOf i}) :=\n  Does.same (as% ({space}.does_{n} (P := P) needs_{i} calls_{i} {knows})) (calls_{i}_same)"
  let init := s!"({String.join (l.filterMap fun | .cell _ l _ => some s!"_root_.{underDot l `init}, " | _ => none)}())"
  run s!"def cells0 : Env tsuTypes W.cells := {init}"
  write s!"/-- `main` as a function. So often it goes round before it gives up: that is never. -/
def start : Live P := live P (as% {partOf main}) (as% part_{main}_same) 4611686018427387904"
  run "theorem start_at : start.at = P.start := live_at .."
  run "def runs : IO Unit := P.run cells0 start"
  run "public def _root_.main : IO UInt32 := do runs; return 0"
  run "end Tsunagi.Core.Released"
  run "end"
  withoutLibuv

elab "tsu " &"functions" : command => do functions (← getRef)
elab "tsu " &"once" i:(ppSpace num) &" of " n:num : command => do onceGroup (← getRef) i n
elab "tsu " &"once" : command => do onceRest (← getRef)
elab "tsu " &"once" homes:(ppSpace ident)+ : command => do for h in homes do once h (h.getId.toString (escape := false))
end Tsunagi.Fun
end
