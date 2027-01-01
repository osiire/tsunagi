import Emit
import Tsunagi.Syntax
open Lean Compiler LCNF
/-! Who owns what, found without a word in the source: for each function and each way in which its inputs are owned, whether a change of an array can be made in its place. A trial, to see how far it goes. Not proved. -/
namespace Owners
/-- `all`: nobody else has any of it. `node`: nobody else has this object, and the fields are as they say; what is not named is shared. -/
inductive Sh | all | sh | node (f : List Sh) deriving BEq, Hashable, Inhabited, Repr
partial def Sh.at : Sh → Nat → Sh | .all, _ => .all | .sh, _ => .sh | .node f, i => f.getD i .sh
partial def Sh.meet : Sh → Sh → Sh
  | .all, x | x, .all => x
  | .sh, _ | _, .sh => .sh
  | .node a, .node b => .node ((List.range (min a.length b.length)).map fun i => (a.getD i .sh).meet (b.getD i .sh))
/-- No deeper than this, so that there are not without end many. -/
partial def Sh.cut : Nat → Sh → Sh | 0, .node _ => .node [] | n + 1, .node f => .node (f.map (Sh.cut n)) | _, x => x
partial def Sh.put : Sh → List Nat → (width : Nat := 12) → Sh
  | _, [], _ => .sh
  | .sh, _, _ => .sh
  | s, i :: p, w => .node ((List.range (max w (i + 1))).map fun j => if j == i then (s.at j).put p w else s.at j)
abbrev Key := Name × List Sh
structure Res where
  out : Sh := .all
  keeps : List Nat := []
  deriving BEq, Inhabited
structure G where
  decls : Std.HashMap Name (Option (Decl .impure)) := {}
  res : Std.HashMap Key Res := {}
  seen : Std.HashSet Key := {}
  sites : Std.HashMap (Key × Name × Nat) Bool := {}
  /-- Who calls whom, in which way. -/
  calls : Std.HashMap Key (List Key) := {}
abbrev M := StateRefT G CoreM
def declOf (n : Name) : M (Option (Decl .impure)) := do
  if let some d := (← get).decls[n]? then return d
  if ← bottom n then modify fun g => { g with decls := g.decls.insert n none }; return none
  let ds ← try impureOf n catch _ => pure #[]
  for d in ds do modify fun g => { g with decls := g.decls.insertIfNew d.name (match d.value with | .code _ => some d | _ => none) }
  return ((← get).decls[n]?).getD none

abbrev Uses := Std.HashSet (FVarId × Nat)
/-- What is used from here on. `(x, 0)`: all of it, `(x, i + 1)`: field `i`. Looking which one it is does not count. -/
partial def uses (jps : Std.HashMap FVarId Uses) (c : Code .impure) (u : Uses := {}) : Uses := match c with
  | .let d k => uses jps k (vals d.value u)
  | .jp d k => let b := uses jps d.value; uses (jps.insert d.fvarId b) k u
  | .jmp f l => (jps.getD f {}).fold (·.insert ·) (args l u)
  | .cases c => c.alts.foldl (fun u a => uses jps a.getCode u) u
  | .return f => u.insert (f, 0)
  | .sset x _ _ y _ k _ | .uset x _ y k _ => uses jps k ((u.insert (x, 0)).insert (y, 0))
  | .oset x _ y k _ => uses jps k (args #[y] (u.insert (x, 0)))
  | _ => u
where
  args (l : Array (Arg .impure)) (u : Uses) : Uses := l.foldl (fun u a => match a with | .fvar f => u.insert (f, 0) | _ => u) u
  vals (v : LetValue .impure) (u : Uses) : Uses := match v with
    | .oproj i x _ => u.insert (x, i + 1)
    | .fvar f l => args l (u.insert (f, 0))
    | .ctor _ l _ | .fap _ l _ | .pap _ l _ => args l u
    | .uproj .. | .sproj .. => u   -- a number out of it
    | .box _ x _ | .unbox x _ => u.insert (x, 0)
    | _ => u

structure Env where
  path : Std.HashMap FVarId (FVarId × List Nat) := {}
  shape : Std.HashMap FVarId Sh := {}
  taint : Std.HashMap FVarId (List Nat) := {}
  deriving Inhabited
def Env.pathOf (e : Env) (x : FVarId) := (e.path[x]?).getD (x, [])
def Env.shapeOf (e : Env) (x : FVarId) : Sh := let (r, p) := e.pathOf x; p.foldl (·.at ·) ((e.shape[r]?).getD .sh)
def Env.share (e : Env) (x : FVarId) : Env := let (r, p) := e.pathOf x; { e with shape := e.shape.insert r (((e.shape[r]?).getD .sh).put p) }
def Env.add (e : Env) (x : FVarId) (s : Sh) (t : List Nat := []) : Env := { e with shape := e.shape.insert x (s.cut 12), taint := e.taint.insert x t }
def Env.taintOf (e : Env) (x : FVarId) : List Nat := (e.taint[x]?).getD []
def Env.meet (a b : Env) : Env := { a with shape := b.shape.fold (fun m x s => m.insert x (match a.shape[x]? with | some t => t.meet s | none => s)) a.shape }
/-- Whether somebody looks at `x`, at what holds it or at what is in it, after this. -/
def Env.needed (e : Env) (x : FVarId) (later : Uses) : Bool :=
  let (r, p) := e.pathOf x
  later.any fun (z, i) => let (q, l) := e.pathOf z; let l := if i == 0 then l else l ++ [i - 1]; q == r && (l.isPrefixOf p || p.isPrefixOf l)
/-- Hands `x` on: how the one who gets it has it. -/
def Env.give (e : Env) (x : FVarId) (later : Uses) : Sh × Env := let s := if e.needed x later then .sh else e.shapeOf x; (s, e.share x)

def changes : List Name := [``Array.set, ``Array.set!, ``Array.uset, ``Array.swap, ``Array.setIfInBounds]
def grows : List Name := [``Array.push, ``Array.pop]
def makes : List Name := [``Array.replicate, ``Array.mk, ``Array.mkEmpty, ``Array.emptyWithCapacity]

mutual
partial def call (n : Name) (shapes : List Sh) : M Res := do
  let key : Key := (n, shapes)
  if (← get).seen.contains key then return ((← get).res[key]?).getD {}
  modify fun g => { g with seen := g.seen.insert key }
  let some d ← declOf n | return { out := .sh }
  let .code c := d.value | return { out := .sh }
  let mut e : Env := {}
  for (p, i) in d.params.zipIdx do e := e.add p.fvarId (shapes.getD i .sh) [i]
  let r ← code key c e
  modify fun g => { g with res := g.res.insert key r }
  return r
partial def code (key : Key) (c : Code .impure) (e : Env) : M Res := do
  let jumps ← IO.mkRef ({} : Std.HashMap FVarId (Env × Array Sh × Array (List Nat)))
  go key jumps {} c e
partial def go (key : Key) (jumps : IO.Ref (Std.HashMap FVarId (Env × Array Sh × Array (List Nat)))) (jps : Std.HashMap FVarId Uses) (c : Code .impure) (e : Env) : M Res := do
  match c with
  | .let d k =>
    let x := d.fvarId
    let fs (l : Array (Arg .impure)) := l.toList.map fun | .fvar f => some f | _ => none
    match d.value with
    | .oproj i y _ => let (r, p) := e.pathOf y; go key jumps jps k { e with path := e.path.insert x (r, p ++ [i]), taint := e.taint.insert x (e.taintOf y) }
    | .ctor i l _ =>
      if !i.isRef then return ← go key jumps jps k (e.add x .all)
      let later := uses jps k; let mut e := e; let mut out := []; let mut t := []
      for (a, j) in (fs l).zipIdx do match a with
        | none => out := .all :: out
        | some f =>
          let others := ((fs l).zipIdx.filterMap fun (b, m) => if m != j then b else none).foldl (fun u f => u.insert (f, 0)) later
          t := t ++ e.taintOf f; let (s, e') := e.give f others; e := e'; out := s :: out
      go key jumps jps k (e.add x (.node out.reverse) t.eraseDups)
    | .fap n l _ =>
      let args := fs l
      let later := uses jps k
      if changes.contains n || grows.contains n then
        let arr := args.getD 1 none
        let mut e := e; let mut ok := false; let mut t := []
        if let some a := arr then
          let others := (args.zipIdx.filterMap fun (b, m) => if m != 1 then b else none).foldl (fun u f => u.insert (f, 0)) later
          ok := !e.needed a others && e.shapeOf a != .sh; t := e.taintOf a; e := (e.give a others).2
        for b in args.drop 2 do if let some f := b then if changes.contains n && n != ``Array.swap || n == ``Array.push then e := (e.give f later).2; t := t ++ e.taintOf f
        if changes.contains n then modify fun g => { g with sites := g.sites.insert (key, n, g.sites.size) ok }
        return ← go key jumps jps k (e.add x (.node []) t.eraseDups)
      if makes.contains n then
        let mut e := e
        for b in args do if let some f := b then e := (e.give f later).2
        return ← go key jumps jps k (e.add x (.node []))
      let some _ ← declOf n | go key jumps jps k (e.add x (if d.type == ImpureType.tagged || (cType d.type) != "V" || n.getPrefix == ``Nat || n.getPrefix == ``Int then .all else .sh))
      if l.isEmpty then discard <| call n []; return ← go key jumps jps k (e.add x .sh)
      let mut given := []
      for (a, j) in args.zipIdx do match a with
        | none => given := .all :: given
        | some f =>
          let others := (args.zipIdx.filterMap fun (b, m) => if m != j then b else none).foldl (fun u f => u.insert (f, 0)) later
          given := (if e.needed f others then .sh else e.shapeOf f) :: given
      let shapes := given.reverse
      modify fun g => { g with calls := g.calls.insert key ((n, shapes) :: (g.calls.getD key [])) }
      let r ← call n shapes
      let mut e := e; let mut t := []
      for (a, j) in args.zipIdx do if let some f := a then
        if shapes.getD j .sh != .sh then e := e.share f   -- moved
        if r.keeps.contains j then t := t ++ e.taintOf f; e := e.share f
      go key jumps jps k (e.add x r.out t.eraseDups)
    | .pap n l _ =>
      if let some dd ← declOf (unboxed n) then discard <| call (unboxed n) (dd.params.toList.map fun _ => .sh)
      let mut e := e; let mut t := []
      for a in fs l do if let some f := a then t := t ++ e.taintOf f; e := e.share f
      go key jumps jps k (e.add x .sh t.eraseDups)
    | .fvar f l =>
      let mut e := e; let mut t := e.taintOf f
      for a in fs l do if let some f := a then t := t ++ e.taintOf f; e := e.share f
      go key jumps jps k (e.add x .sh t.eraseDups)
    | .box _ y _ | .unbox y _ => go key jumps jps k { e with path := e.path.insert x (e.pathOf y), taint := e.taint.insert x (e.taintOf y) }
    | .lit (.str _) => go key jumps jps k (e.add x .sh)
    | _ => go key jumps jps k (e.add x .all)
  | .jp d k =>
    let r ← go key jumps (jps.insert d.fvarId (uses jps d.value)) k e
    let some (e', shapes, taints) := (← jumps.get)[d.fvarId]? | return r
    let mut e' := e'
    for (p, i) in d.params.zipIdx do e' := e'.add p.fvarId (shapes.getD i .sh) (taints.getD i [])
    let r' ← go key jumps jps d.value e'
    return { out := r.out.meet r'.out, keeps := (r.keeps ++ r'.keeps).eraseDups }
  | .jmp f l =>
    let later := jps.getD f {}; let mut e := e; let mut shapes := #[]; let mut taints := #[]
    for a in l do match a with
      | .fvar x => taints := taints.push (e.taintOf x); let (s, e') := e.give x later; shapes := shapes.push s; e := e'
      | _ => shapes := shapes.push .all; taints := taints.push []
    jumps.modify fun m => match m[f]? with
      | none => m.insert f (e, shapes, taints)
      | some (e', s', t') => m.insert f (e.meet e', (shapes.zip s').map fun (a, b) => a.meet b, (taints.zip t').map fun (a, b) => (a ++ b).eraseDups)
    return {}
  | .cases c =>
    let mut r : Res := {}
    for a in c.alts do let r' ← go key jumps jps a.getCode e; r := { out := r.out.meet r'.out, keeps := (r.keeps ++ r'.keeps).eraseDups }
    return r
  | .return f => return { out := (e.shapeOf f).cut 12, keeps := e.taintOf f }
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ => go key jumps jps k e
  | .oset x _ _ k _ => go key jumps jps k (e.share x)
  | _ => return {}
end
partial def solve (roots : List Key) : M Nat := do
  let mut n := 0
  repeat
    let old := (← get).res
    modify fun g => { g with seen := {}, sites := {}, calls := {} }
    for (r, s) in roots do discard <| call r s
    n := n + 1
    let new := (← get).res
    if n > 40 || (old.size == new.size && new.all fun k v => old[k]? == some v) then break
  return n
def report (roots : List Key) (show_ : Bool := true) : CoreM Unit := do
  let t ← IO.monoMsNow
  let (n, g) ← (solve roots).run {}
  let l := g.sites.toList
  let good := l.filter (·.2)
  IO.println s!"{(g.seen.toList.map (·.1)).eraseDups.length} functions, {g.seen.size} with their ways, {n} rounds, {(← IO.monoMsNow) - t} ms: {good.length} of {l.length} changes in place"
  let again (k : Key) : Bool := Id.run do
    let mut seen : Std.HashSet Key := {}; let mut todo := g.calls.getD k []
    while !todo.isEmpty do
      let x := todo.head!; todo := todo.tail!
      if x == k then return true
      if seen.contains x then continue
      seen := seen.insert x; todo := g.calls.getD x [] ++ todo
    return false
  let bad := l.filter (!·.2)
  IO.println s!"  of the others, {(bad.filter fun ((k, _), _) => !again k).length} copy once and go on in place, {(bad.filter fun ((k, _), _) => again k).length} copy again and again"
  if show_ then for (((f, s), op, _), ok) in l do if !ok && again (f, s) then IO.println s!"  copies: {op} in {f} {repr s |>.pretty 1000}"
/-- A whole program: its functions get what is in their cells as owned as it comes back from all of them. -/
def program : CoreM Unit := do
  let l := (Tsunagi.Core.reached (Tsunagi.Core.items.getState (← getEnv)).toList)
  let fns := l.filterMap fun | .fn n lean needs _ r w _ => some (n, lean.toName ++ `run, r, w) | _ => none
  let mut cells : Std.HashMap String Sh := {}
  let g ← IO.mkRef ({} : G)
  let mut roots := []
  for _ in [0 : 8] do
    roots := []
    let mut new := cells
    for (_, f, r, w) in fns do
      let (some d, g') ← (declOf f).run (← g.get) | continue
      g.set g'
      let k := d.params.size - r.length - w.length
      let key : Key := (f, (List.replicate k .sh) ++ r.map (fun _ => .sh) ++ w.map fun c => cells.getD c .all)
      roots := key :: roots
      let (_, g'') ← (solve [key]).run (← g.get)
      g.set g''
      let out := ((g''.res[key]?).getD {}).out
      let mut s := (out.at 1).at 0
      for c in w do new := new.insert c ((new.getD c .all).meet (s.at 0)); s := s.at 1
    if new.all fun c s => cells[c]? == some s then break
    cells := new
  for (c, s) in cells.toList do IO.println s!"  cell {c}: {(repr s).pretty 1000 |>.replace "Owners.Sh." ""}"
  report roots
/-- The same for loops inside of `of_`, if who calls them gives them all as their own. -/
def loops (of_ : Name) (words : List String) : CoreM Unit := do
  let (_, g) ← (solve [(of_, [.sh])]).run {}
  for w in words do for (n, d) in g.decls.toList do if let some d := d then if (toString n).endsWith w then
    let key : Key := (n, d.params.toList.map fun _ => .all)
    let (_, h) ← (solve [key]).run { g with res := {} }
    let l := h.sites.toList.filter (·.1.1.1 == n)
    IO.println s!"  {n}: {(l.filter (·.2)).length} of {l.length} in place"
/-- What is not owned in there, though it could be changed in place: an object of this kind would be copied on its way into a cell. -/
def Sh.isOwn : Sh → Bool | .sh => false | _ => true
/-- Cells always have one owner. Which functions keep that by themselves, and which would have to copy? Only cells of more than a number. -/
def cellsKept : CoreM Unit := do
  let l := (Tsunagi.Core.reached (Tsunagi.Core.items.getState (← getEnv)).toList)
  let big := l.filterMap fun | .cell n _ t => if ["nat", "Bool", "text", "bytes", "time"].contains t then none else some n | _ => none
  let g ← IO.mkRef ({} : G); let mut good := 0; let mut n := 0
  for i in l do if let .fn _ lean _ _ r w _ := i then if w.any big.contains then
    let f := lean.toName ++ `run
    let (some d, g') ← (declOf f).run (← g.get) | continue
    let key : Key := (f, (List.replicate (d.params.size - r.length - w.length) .sh) ++ r.map (fun _ => .sh) ++ w.map fun _ => .all)
    let (_, g'') ← (solve [key]).run { g' with res := {} }
    g.set { g'' with res := {}, seen := {}, sites := {}, calls := {} }
    let out := ((g''.res[key]?).getD {}).out
    let mut s := (out.at 1).at 0
    for c in w do
      if big.contains c then
        n := n + 1; if (s.at 0).isOwn then good := good + 1
        IO.println s!"  {lean} -> {c}: {(repr (s.at 0)).pretty 1000 |>.replace "Owners.Sh." ""}"
      s := s.at 1
  IO.println s!"{good} of {n} keep it"
end Owners
