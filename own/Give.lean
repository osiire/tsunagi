import Lean
open Lean Compiler LCNF
/-! Who owns an array, so that it can be changed in its place. A function that changes what it gets wants to own it: whoever calls it hands it over, and copies it before only if somebody still needs it or may. Nothing of that is in the source. Not proved: if this is wrong, a program has wrong values. -/
namespace Give
/-- `node`: nobody else has this object, and the fields are as they say. What is not named is shared. -/
inductive Sh | sh | node (f : List Sh) | all deriving BEq, Inhabited, Repr
abbrev Path := List Nat
def Sh.at : Sh → Nat → Sh | .all, _ => .all | .sh, _ => .sh | .node f, i => f.getD i .sh
def Sh.follow (s : Sh) (p : Path) : Sh := p.foldl (·.at ·) s
partial def Sh.meet : Sh → Sh → Sh
  | .all, x | x, .all => x
  | .sh, _ | _, .sh => .sh
  | .node a, .node b => .node ((List.range (min a.length b.length)).map fun i => (a.getD i .sh).meet (b.getD i .sh))
partial def Sh.cut : Nat → Sh → Sh | 0, .node _ => .node [] | n + 1, .node f => .node (f.map (Sh.cut n)) | _, x => x
partial def Sh.put : Sh → Path → (width : Nat := 12) → Sh
  | _, [], _ | .sh, _, _ => .sh
  | s, i :: p, w => .node ((List.range (max w (i + 1))).map fun j => if j == i then (s.at j).put p w else s.at j)
/-- After what was shared there has been copied. -/
def Sh.grant : Sh → Path → (width : Nat := 12) → Sh
  | .sh, [], _ => .node []
  | s, [], _ => s
  | .all, _, _ => .all
  | s, i :: q, w => .node ((List.range (max w (i + 1))).map fun j => if j == i then (s.at j).grant q w else s.at j)
/-- Owned along these ways, and the rest is shared. -/
partial def Sh.along (ps : List Path) : Sh := if ps.isEmpty then .sh else
  .node ((List.range ((ps.filterMap (·.head?)).foldl (fun n i => max n (i + 1)) 0)).map fun i => along (ps.filterMap fun | j :: q => if i == j then some q else none | _ => none))

structure Info where
  /-- What it wants to own: the input, and where in it. -/
  want : List (Nat × Path) := []
  /-- What others want to own of its result. -/
  asked : List Path := []
  out : Sh := .all
  /-- Inputs of which something may be in the result. -/
  keeps : List Nat := []
  deriving BEq, Inhabited
/-- Where a value comes from, so that who wants it can ask there. -/
inductive From | input (i : Nat) | made (fields : List (Option (FVarId × Path))) | same (x : FVarId × Path) | oneOf (l : List (FVarId × Path)) | result (f : Name) | other
inductive Choice
  /-- A change in its place. -/
  | inPlace
  /-- What has to be copied before a call: the input, and where in it. -/
  | copies (l : List (Nat × Path))
  deriving Inhabited
structure G where
  decls : Std.HashMap Name (Decl .impure) := {}
  info : Std.HashMap Name Info := {}
  from_ : Std.HashMap FVarId From := {}
  choices : Std.HashMap FVarId Choice := {}
  /-- What others want to own of the inputs of a place where ways meet. -/
  meets : Std.HashMap FVarId (List Path) := {}
  /-- What is copied at the end of a way: a jump or a return, by its number in the function. -/
  ends : Std.HashMap (Name × Nat) (List (Nat × Path)) := {}
  /-- The number of the next one. -/
  at_ : Nat := 0
  /-- Changes that copy. -/
  copying : List (Name × Name) := []
  inPlace : Nat := 0
  changed : Bool := false
  /-- What the functions want to own in each cell. Whoever puts something in there sees to that. -/
  cells : Std.HashMap Nat (List Path) := {}
  /-- Inputs are taken as owned, to see what is wanted. -/
  dream : Bool := true
abbrev M := StateM G
def infoOf (n : Name) : M Info := return ((← get).info[n]?).getD {}
def setInfo (n : Name) (i : Info) : M Unit := do if (← infoOf n) != i then modify fun g => { g with info := g.info.insert n i, changed := true }
partial def ask (me : Name) (x : FVarId × Path) : M Unit := do
  let (r, p) := x
  if p.length > 16 then return
  match ((← get).from_[r]?).getD .other with
  | .input i => let t ← infoOf me; unless t.want.contains (i, p) do setInfo me { t with want := (i, p) :: t.want }
  | .made l => match p with | i :: q => if let some (some (y, o)) := l[i]? then ask me (y, o ++ q) | [] => pure ()
  | .same (y, o) => ask me (y, o ++ p)
  | .oneOf l =>
    let have_ := ((← get).meets[r]?).getD []
    unless have_.contains p do modify fun g => { g with meets := g.meets.insert r (p :: have_), changed := true }
    for (y, o) in l do ask me (y, o ++ p)
  | .result f => if (← get).decls.contains f then let t ← infoOf f; unless t.asked.contains p do setInfo f { t with asked := p :: t.asked }
  | .other => pure ()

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
    | .box _ x _ | .unbox x _ => u.insert (x, 0)
    | _ => u

structure Env where
  path : Std.HashMap FVarId (FVarId × Path) := {}
  shape : Std.HashMap FVarId Sh := {}
  taint : Std.HashMap FVarId (List Nat) := {}
  deriving Inhabited
def Env.pathOf (e : Env) (x : FVarId) := (e.path[x]?).getD (x, [])
def Env.shapeOf (e : Env) (x : FVarId) : Sh := let (r, p) := e.pathOf x; ((e.shape[r]?).getD .sh).follow p
def Env.share (e : Env) (x : FVarId) : Env := let (r, p) := e.pathOf x; { e with shape := e.shape.insert r (((e.shape[r]?).getD .sh).put p) }
def Env.taintOf (e : Env) (x : FVarId) : List Nat := (e.taint[e.pathOf x |>.1]?).getD []
def Env.meet (a b : Env) : Env := { a with shape := b.shape.fold (fun m x s => m.insert x (match a.shape[x]? with | some t => t.meet s | none => s)) a.shape }
/-- Whether somebody looks at `x`, at what holds it or at what is in it, after this. -/
def Env.needed (e : Env) (x : FVarId) (later : Uses) : Bool :=
  let (r, p) := e.pathOf x
  later.any fun (z, i) => let (q, l) := e.pathOf z; let l := if i == 0 then l else l ++ [i - 1]; q == r && (l.isPrefixOf p || p.isPrefixOf l)
def Env.give (e : Env) (x : FVarId) (later : Uses) : Sh × Env := (if e.needed x later then .sh else e.shapeOf x, e.share x)
def add (e : Env) (x : FVarId) (s : Sh) (o : From := .other) (t : List Nat := []) : M Env := do
  modify fun g => { g with from_ := g.from_.insert x o }
  return { e with shape := e.shape.insert x (s.cut 16), taint := e.taint.insert x t.eraseDups }

def changes : List Name := [``Array.set, ``Array.set!, ``Array.uset, ``Array.swap]
def grows : List Name := [``Array.push, ``Array.pop]
def makes : List Name := [``Array.replicate, ``Array.mk, ``Array.mkEmpty, ``Array.emptyWithCapacity]
/-- These only look at the array. What they take out of one is shared from then on. -/
def reads : List Name := [``Array.size, ``Array.usize, ``Array.getInternal, ``Array.get!Internal, ``Array.uget, ``Array.toList, ``Array.toListImpl]
def but (l : List (Option FVarId)) (j : Nat) (u : Uses) : Uses := l.zipIdx.foldl (fun u (a, i) => match a with | some f => if i == j then u else u.insert (f, 0) | none => u) u
def varsOf (l : Array (Arg .impure)) : List (Option FVarId) := l.toList.map fun | .fvar f => some f | _ => none

structure Jump where
  env : Env
  shapes : List Sh
  taints : List (List Nat)
  from_ : List (List (FVarId × Path))
abbrev R := Sh × List Nat
partial def endsIn (c : Code .impure) : Nat := match c with
  | .let _ k | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ => endsIn k
  | .jp d k => endsIn d.value + endsIn k
  | .cases c => c.alts.foldl (fun n a => n + endsIn a.getCode) 0
  | .jmp .. | .return _ => 1
  | _ => 0
/-- The next end of a way, and what is copied there. -/
def ending (me : Name) (l : List (Nat × Path)) : M Unit := modify fun g => { g with at_ := g.at_ + 1, ends := if l.isEmpty then g.ends.erase (me, g.at_) else g.ends.insert (me, g.at_) l }
def R.meet (a b : R) : R := (a.1.meet b.1, (a.2 ++ b.2).eraseDups)
partial def go (me : Name) (jumps : Std.HashMap FVarId Jump) (jps : Std.HashMap FVarId Uses) (c : Code .impure) (e : Env) : M (R × Std.HashMap FVarId Jump) := do
  match c with
  | .let d k =>
    let x := d.fvarId; let next := go me jumps jps k
    match d.value with
    | .oproj i y _ => let (r, p) := e.pathOf y; next { e with path := e.path.insert x (r, p ++ [i]) }
    | .box _ y _ | .unbox y _ => next { e with path := e.path.insert x (e.pathOf y) }
    | .ctor i l _ =>
      if !i.isRef then return ← next (← add e x .all)
      let later := uses jps k; let l := varsOf l; let mut e := e; let mut out := []; let mut t := []; let mut fs := []
      for (a, j) in l.zipIdx do match a with
        | none => out := .all :: out; fs := none :: fs
        | some f =>
          t := t ++ e.taintOf f; let busy := e.needed f (but l j later)
          fs := (if busy then none else some (e.pathOf f)) :: fs
          let (s, e') := e.give f (but l j later); e := e'; out := s :: out
      next (← add e x (.node out.reverse) (.made fs.reverse) t)
    | .fap n l _ =>
      let l := varsOf l; let later := uses jps k
      -- It gives back the second array as it is.
      if n == `Array.propagateMark then if let some (some y) := l[3]? then return ← next { e with path := e.path.insert x (e.pathOf y) }
      if changes.contains n || grows.contains n then
        let some (some a) := l[1]? | return ← next (← add e x .sh)
        let free := !e.needed a (but l 1 later); let own := free && e.shapeOf a != .sh
        let mut t := e.taintOf a; let old := e.pathOf a; let mut e := (e.give a later).2
        for (b, j) in l.zipIdx do if j ≥ 2 then if let some f := b then t := t ++ e.taintOf f; e := e.share f
        if changes.contains n then
          if free then ask me old
          modify fun g => if own then { g with choices := g.choices.insert x .inPlace, inPlace := g.inPlace + 1 } else { g with choices := g.choices.erase x, copying := (me, n) :: g.copying }
          return ← next (← add e x (.node []) .other t)
        -- One that grew sees the same places as the one before.
        return ← next (← add e x (if own then .node [] else .sh) (if free then .same old else .other) t)
      if makes.contains n then
        let mut e := e
        for b in l do if let some f := b then e := e.share f
        return ← next (← add e x (.node []))
      unless (← get).decls.contains n do
        let mut e := e; let mut t := []
        for (b, j) in l.zipIdx do if let some f := b then if !(reads.contains n && (j != 1 || n != ``Array.get!Internal)) || (n == ``Array.get!Internal && j == 1) then t := t ++ e.taintOf f; e := e.share f
        return ← next (← add e x .sh .other t)
      if l.isEmpty then return ← next (← add e x .sh)
      let i ← infoOf n
      let mut copies := []; let mut moved := []
      for (a, j) in l.zipIdx do if let some f := a then
        let ws := i.want.filter (·.1 == j)
        if !ws.isEmpty then
          let busy := e.needed f (but l j later)
          let s := if busy then .sh else e.shapeOf f
          for (_, p) in ws do
            if !busy then ask me (let (r, q) := e.pathOf f; (r, q ++ p))
            if s.follow p == .sh then copies := (j, p) :: copies
          moved := f :: moved
      modify fun g => if copies.isEmpty then { g with choices := g.choices.erase x } else { g with choices := g.choices.insert x (.copies copies) }
      let mut e := e; let mut t := []
      for (a, j) in l.zipIdx do if let some f := a then
        if i.keeps.contains j then t := t ++ e.taintOf f; e := e.share f
      for f in moved do e := e.share f
      next (← add e x i.out (.result n) t)
    | .pap _ l _ =>
      let mut e := e; let mut t := []
      for a in varsOf l do if let some f := a then t := t ++ e.taintOf f; e := e.share f
      next (← add e x .sh .other t)
    | .fvar f l =>
      let mut t := e.taintOf f; let mut e := e.share f
      for a in varsOf l do if let some f := a then t := t ++ e.taintOf f; e := e.share f
      next (← add e x .sh .other t)
    | .lit (.str _) => next (← add e x .sh)
    | _ => next (← add e x .all)
  | .jp d k =>
    -- So that a jump finds the inputs.
    modify fun g => { g with from_ := g.from_.insert d.fvarId (.made (d.params.toList.map fun p => some (p.fvarId, []))) }
    let (r, jumps) ← go me jumps (jps.insert d.fvarId (uses jps d.value)) k e
    let some j := jumps[d.fvarId]? | modify (fun g => { g with at_ := g.at_ + endsIn d.value }); return (r, jumps)
    let mut e' := j.env
    for (p, i) in d.params.zipIdx do e' ← add e' p.fvarId (j.shapes.getD i .sh) (.oneOf (j.from_.getD i [])) (j.taints.getD i [])
    let (r', jumps) ← go me jumps jps d.value e'
    return (r.meet r', jumps)
  | .jmp f l =>
    let g ← get
    let ps : List FVarId := match g.from_[f]? with | some (.made l) => l.filterMap (fun o => o.map (fun x => x.1)) | _ => []
    let mut copies := []
    let later := jps.getD f {}; let l := varsOf l; let mut e := e; let mut shapes := []; let mut taints := []; let mut from_ := []
    for (a, i) in l.zipIdx do match a with
      | some x =>
        taints := e.taintOf x :: taints; from_ := (if e.needed x (but l i later) then [] else [e.pathOf x]) :: from_
        let (s, e') := e.give x (but l i later); let mut s := s
        for q in (ps[i]?.bind fun p => g.meets[p]?).getD [] do if s.follow q == .sh then copies := (i, q) :: copies; s := s.grant q
        shapes := s :: shapes; e := e'
      | none => shapes := .all :: shapes; taints := [] :: taints; from_ := [] :: from_
    let j : Jump := ⟨e, shapes.reverse, taints.reverse, from_.reverse⟩
    let j := match jumps[f]? with
      | none => j
      | some o => ⟨o.env.meet j.env, (o.shapes.zip j.shapes).map fun (a, b) => a.meet b, (o.taints.zip j.taints).map fun (a, b) => (a ++ b).eraseDups, (o.from_.zip j.from_).map fun (a, b) => a ++ b⟩
    ending me copies
    return ((.all, []), jumps.insert f j)
  | .cases c =>
    let mut r : R := (.all, []); let mut jumps := jumps
    for a in c.alts do let (r', j) ← go me jumps jps a.getCode e; r := r.meet r'; jumps := j
    return (r, jumps)
  | .return f =>
    let mut s := e.shapeOf f; let mut copies := []
    for p in (← infoOf me).asked do
      let (r, q) := e.pathOf f; ask me (r, q ++ p)
      if s.follow p == .sh then copies := (0, p) :: copies; s := s.grant p
    ending me copies
    return ((s, e.taintOf f), jumps)
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ => go me jumps jps k e
  | .oset x _ y k _ => let mut e := e.share x; if let .fvar f := y then e := e.share f
                       go me jumps jps k e
  | _ => return ((.all, []), jumps)
def one (n : Name) : M Unit := do
  let some d := (← get).decls[n]? | return
  let .code c := d.value | return
  let i ← infoOf n; let dream := (← get).dream
  let mut e : Env := {}
  for (p, j) in d.params.zipIdx do e ← add e p.fvarId (if dream then .all else .along (i.want.filterMap fun (k, p) => if k == j then some p else none)) (.input j) [j]
  modify fun g => { g with at_ := 0 }
  let ((out, keeps), _) ← go n {} {} c e
  let i ← infoOf n
  setInfo n { i with out := if dream then i.out else i.out.meet out |>.cut 16, keeps := (i.keeps ++ keeps).eraseDups.mergeSort }
/-- Where in the result of a function its cell number `j` is. -/
def cellAt (j : Nat) : Path := [1, 0] ++ List.replicate j 1 ++ [0]
/-- Functions that change cells: the inputs that are cells, in their order, and which cell each is. -/
abbrev Cells := List (Name × List (Nat × Nat))
def through (cells : Cells) : M Unit := do
  for (f, l) in cells do
    let i ← infoOf f
    for (p, c) in l do for (k, q) in i.want do if k == p then
      let have_ := ((← get).cells[c]?).getD []
      unless have_.contains q do modify fun g => { g with cells := g.cells.insert c (q :: have_), changed := true }
  for (f, l) in cells do for ((_, c), j) in l.zipIdx do for q in ((← get).cells[c]?).getD [] do
    let i ← infoOf f; let p := cellAt j ++ q
    unless i.asked.contains p do setInfo f { i with asked := p :: i.asked }
def rounds (order : List Name) (cells : Cells) : M Nat := do
  let mut n := 0
  repeat
    modify fun g => { g with changed := false, copying := [], inPlace := 0 }
    for f in order do one f
    through cells
    n := n + 1
    if !(← get).changed then break
    if n > 200 then panic! "no end"
  return n
/-- First who wants what, and then what each really gets. Wishes can come in the second part too, and only grow. -/
def solve (ds : Array (Decl .impure)) (cells : Cells := []) : G × Nat := Id.run do
  let order := ds.toList.map (·.name)
  let g : G := { decls := .ofList (ds.toList.filterMap fun d => match d.value with | .code _ => some (d.name, d) | _ => none) }
  let (n, g) := (rounds order cells).run g
  let mut g := g; let mut n := n
  -- With more wishes on the way more comes back as owned, so that is looked at anew until there are no more.
  for _ in [0 : 20] do
    let wishes (g : G) := (g.info.fold (fun n _ i => n + i.want.length + i.asked.length) 0, g.meets.fold (fun n _ l => n + l.length) 0)
    let old := wishes g
    let (m, h) := (rounds order cells).run { g with dream := false, info := g.info.map fun _ i => { i with out := .all } }
    g := h; n := n + m
    if wishes g == old then break
  return (g, n)
end Give
