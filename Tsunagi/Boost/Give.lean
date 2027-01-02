import Lean
open Lean Compiler LCNF
/-! Who owns an array, so that it can be changed in its place. A function that changes what it gets wants to own it: whoever calls it hands it over, and copies it before only if somebody still needs it or may. Nothing of that is in the source. Not proved: if this is wrong, a program has wrong values. -/
namespace Tsunagi.Boost.Give
/-- `node`: nobody else has this object, and the fields are as they say. What is not named is shared. Of an array, field 0 stands for all that is in it. `all`: every array in there is in one place only, however deep. -/
inductive Sh | sh | node (f : List Sh) | all deriving BEq, Inhabited, Repr
abbrev Path := List Nat
/-- At the end of a path: all arrays from there on, however deep. What is wanted in an array is always wanted so. -/
def deep : Nat := 1000
def isDeep (p : Path) : Bool := p.getLast? == some deep
/-- Adds a wish, and leaves out what a deep one says already. -/
def wish (l : List Path) (p : Path) : List Path :=
  if l.any fun q => q == p || (isDeep q && q.dropLast.isPrefixOf p) then l
  else p :: if isDeep p then l.filter fun q => !(p.dropLast.isPrefixOf q) else l
def Sh.array (elements : Sh) : Sh := if elements == .all then .all else .node [elements]
def Sh.at : Sh → Nat → Sh | .all, _ => .all | .sh, _ => .sh | .node f, i => f.getD i .sh
def Sh.follow (s : Sh) (p : Path) : Sh := p.foldl (·.at ·) s
partial def Sh.meet : Sh → Sh → Sh
  | .all, x | x, .all => x
  | .sh, _ | _, .sh => .sh
  | .node a, .node b => .node ((List.range (min a.length b.length)).map fun i => (a.getD i .sh).meet (b.getD i .sh))
partial def Sh.cut : Nat → Sh → Sh | 0, .node _ => .node [] | n + 1, .node f => .node (f.map (Sh.cut n)) | _, x => x
partial def Sh.put : Sh → Path → (width : Nat := 40) → Sh
  | _, [], _ | .sh, _, _ => .sh
  | s, i :: p, w => .node ((List.range (max w (i + 1))).map fun j => if j == i then (s.at j).put p w else s.at j)
/-- After what was shared there has been copied. -/
def Sh.grant : Sh → Path → (width : Nat := 40) → Sh
  | _, [1000], _ => .all
  | .sh, [], _ => .node []
  | s, [], _ => s
  | .all, _, _ => .all
  | s, i :: q, w => .node ((List.range (max w (i + 1))).map fun j => if j == i then (s.at j).grant q w else s.at j)
/-- Owned along these ways, and the rest is shared. -/
partial def Sh.along (ps : List Path) : Sh := if ps.isEmpty then .sh else if ps.contains [deep] then .all else
  .node ((List.range ((ps.filterMap (·.head?)).foldl (fun n i => max n (i + 1)) 0)).map fun i => along (ps.filterMap fun | j :: q => if i == j then some q else none | _ => none))

structure Info where
  /-- What it wants to own: the input, and where in it. -/
  want : List (Nat × Path) := []
  /-- What others want to own of its result. -/
  asked : List Path := []
  out : Sh := .all
  /-- What of the inputs may be in the result: the input, and where in it. 0 after the place of an array stands for what is in the array. -/
  keeps : List (Nat × Path) := []
  deriving BEq, Inhabited
/-- Where a value comes from, so that who wants it can ask there. -/
inductive From | input (i : Nat) | made (fields : List (Option (FVarId × Path))) | same (x : FVarId × Path) | oneOf (l : List (FVarId × Path)) | result (f : Name)
  /-- An array after a change: the one before, and what came in. -/
  | change (set : Bool) (a v : Option (FVarId × Path))
  /-- Out of this array, which has it no longer. -/
  | taken (a : FVarId × Path)
  | other
inductive Choice
  /-- A change in its place. -/
  | inPlace
  /-- What has to be copied before a call: the input, and where in it. -/
  | copies (l : List (Nat × Path))
  deriving Inhabited
/-- What something was made from, also where it has to be copied. Only for messages. -/
inductive Holds
  | fields (l : List (Option (FVarId × Path)))
  /-- The same array, changed, and what came in. -/
  | changed (x : FVarId × Path) (v : Option (FVarId × Path))
  /-- Taken out of this array. -/
  | element (x : FVarId × Path)
  | call (owner f : Name) (l : List (Option (FVarId × Path)))
  deriving Inhabited
structure G where
  holds : Std.HashMap FVarId Holds := {}
  /-- What comes to a place where ways meet, and what functions give back: for each end of a way. -/
  arrives : Std.HashMap FVarId (Std.HashMap Nat (FVarId × Path)) := {}
  returns : Std.HashMap Name (Std.HashMap Nat (FVarId × Path)) := {}
  endArgs : Std.HashMap (Name × Nat) (List (Option (FVarId × Path))) := {}
  /-- Changes that copy: in which function, which array, and whether it is still used afterwards. -/
  changesCopy : Std.HashMap FVarId (Name × (FVarId × Path) × Bool) := {}
  decls : Std.HashMap Name (Decl .impure) := {}
  info : Std.HashMap Name Info := {}
  from_ : Std.HashMap FVarId From := {}
  choices : Std.HashMap FVarId Choice := {}
  /-- The function in which something is made. -/
  whose : Std.HashMap FVarId Name := {}
  /-- What is copied before it goes into an object or an array: the input, and where in it. -/
  also : Std.HashMap FVarId (List (Nat × Path)) := {}
  /-- Objects of which somebody wants all that is in them. -/
  deepAt : Std.HashSet FVarId := {}
  /-- Of each function, by its types: the inputs in which there can be no array, and whether the result is such a one. -/
  plain : Std.HashMap Name (Array Bool × Bool) := {}
  jpCode : Std.HashMap FVarId (Code .impure) := {}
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
  /-- Who calls a function, and the functions that have to be looked at again, as something changed that they stand on. -/
  callers : Std.HashMap Name (List Name) := {}
  dirty : Std.HashSet Name := {}
  /-- What the functions want to own in each cell. Whoever puts something in there sees to that. -/
  cells : Std.HashMap Nat (List Path) := {}
  /-- Inputs are taken as owned, to see what is wanted. -/
  dream : Bool := true
abbrev M := StateM G
def infoOf (n : Name) : M Info := return ((← get).info[n]?).getD {}
def soil (n : Name) : M Unit := modify fun g => { g with changed := true, dirty := g.dirty.insert n }
def setInfo (n : Name) (i : Info) : M Unit := do if (← infoOf n) != i then
  modify fun g => { g with info := g.info.insert n i }
  soil n
  for f in ((← get).callers[n]?).getD [] do soil f
def G.plainInput (g : G) (f : Name) (i : Nat) : Bool := ((g.plain[f]?).map fun p => p.1.getD i false).getD false
def G.plainResult (g : G) (f : Name) : Bool := ((g.plain[f]?).map (·.2)).getD false
def common : Path → Path → Path | a :: l, b :: r => if a == b then a :: common l r else [] | _, _ => []
def markDeep (me : Name) (x : FVarId) : M Unit := do unless (← get).deepAt.contains x do
  modify fun g => { g with deepAt := g.deepAt.insert x }
  soil me
/-- `again`: the wish comes from a call of the same function, and is the one that it has for this input. If it grows on its way, it would do so without an end, so it is made deep. -/
partial def ask (me : Name) (x : FVarId × Path) (again : Option (Nat × Path) := none) : M Unit := do
  let (r, p) := x
  let p := if p.length > 14 then p.take 7 ++ [deep] else p
  let to (y : FVarId × Path) (q : Path) := ask me (y.1, y.2 ++ q) again
  match ((← get).from_[r]?).getD .other with
  | .input i =>
    if (← get).plainInput me i then return
    let p := match again with | some (j, q) => if i == j && p != q && q.isSuffixOf p then common p q ++ [deep] else p | none => p
    let t ← infoOf me; let mine := t.want.filterMap fun (k, q) => if k == i then some q else none
    let new := wish mine p
    unless new == mine do setInfo me { t with want := new.map ((i, ·)) ++ t.want.filter (·.1 != i) }
  | .made l => match p with
    | [] => pure ()
    | i :: q =>
      if i == deep then
        markDeep me r
        for y in l do if let some y := y then to y [deep]
      else if let some (some y) := l[i]? then to y q
  | .change set a v =>
    if p == [] then if !set then if let some a := a then to a []
    if p == [deep] then
      markDeep me r
      for y in [a, v] do if let some y := y then to y [deep]
  | .taken a => markDeep me r; to a [deep]
  | .same y => to y p
  | .oneOf l =>
    let have_ := ((← get).meets[r]?).getD []; let new := wish have_ p
    unless new == have_ do
      modify fun g => { g with meets := g.meets.insert r new }
      soil me
    for y in l do to y p
  | .result f => if (← get).decls.contains f && !(← get).plainResult f then
    let t ← infoOf f; let new := wish t.asked p; unless new == t.asked do setInfo f { t with asked := new }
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

def note (x : FVarId) (h : Holds) : M Unit := modify fun g => { g with holds := g.holds.insert x h }
structure Env where
  path : Std.HashMap FVarId (FVarId × Path) := {}
  shape : Std.HashMap FVarId Sh := {}
  taint : Std.HashMap FVarId (List (Nat × Path)) := {}
  /-- What lies somewhere else as well: where that is, and for what was read out of an array, where this is and the variable with the number of the place. Nobody may change such a one, and while somebody looks at it, nobody may change what is there. -/
  views : Std.HashMap FVarId (List (FVarId × Path) × Option ((FVarId × Path) × FVarId)) := {}
  inputs : Std.HashMap FVarId Nat := {}
  /-- In these there is no array. -/
  plain : Std.HashSet FVarId := {}
  /-- Arrays with nothing in them. Lean takes one for all of them. -/
  empty : Std.HashSet FVarId := {}
  deriving Inhabited
def Env.pathOf (e : Env) (x : FVarId) := (e.path[x]?).getD (x, [])
def Env.isPlain (e : Env) (x : FVarId) : Bool := e.plain.contains (e.pathOf x).1
def Env.shapeAt (e : Env) (x : FVarId × Path) : Sh := if e.plain.contains x.1 then .all else if e.views.contains x.1 then .sh else ((e.shape[x.1]?).getD .sh).follow x.2
def Env.shapeOf (e : Env) (x : FVarId) : Sh := e.shapeAt (e.pathOf x)
partial def Env.shareAt (e : Env) (x : FVarId × Path) : Env :=
  if e.plain.contains x.1 then e else
  let e := { e with shape := e.shape.insert x.1 (((e.shape[x.1]?).getD .sh).put x.2) }
  match e.views[x.1]? with | some (l, _) => l.foldl (·.shareAt ·) e | none => e
def Env.share (e : Env) (x : FVarId) : Env := e.shareAt (e.pathOf x)
/-- A shorter path says more, so what comes after it goes. -/
def smaller (l : List (Nat × Path)) : List (Nat × Path) :=
  let l := (l.map fun (j, p) => (j, if p.length > 8 then p.take 3 else p)).eraseDups
  l.filter fun (j, p) => !l.any fun (k, q) => j == k && q != p && q.isPrefixOf p
def Env.taintAt (e : Env) (x : FVarId × Path) : List (Nat × Path) := match e.inputs[x.1]? with | some j => [(j, x.2)] | none => (e.taint[x.1]?).getD []
def Env.taintOf (e : Env) (x : FVarId) : List (Nat × Path) := if e.isPlain x then [] else e.taintAt (e.pathOf x)
def Env.meet (a b : Env) : Env := { a with shape := b.shape.fold (fun m x s => m.insert x (match a.shape[x]? with | some t => t.meet s | none => s)) a.shape, views := b.views.fold (·.insert · ·) a.views, plain := b.plain.fold (·.insert ·) a.plain, empty := b.empty.fold (·.insert ·) a.empty }
/-- All places where what `x` is lies as well, but for those that it has by way of `but`. -/
partial def Env.places (e : Env) (x : FVarId) (but : List FVarId := []) : List (FVarId × Path) :=
  if but.contains x then [] else match e.views[x]? with | some (l, _) => l.flatMap fun y => y :: e.places y.1 but | none => []
/-- Whether who looks at this looks at `x`, at what holds it or at what is in it. -/
def Env.meets (e : Env) (x : FVarId × Path) (z : FVarId × Nat) : Bool :=
  let (r, p) := x; let (q, l) := e.pathOf z.1; let l := if z.2 == 0 then l else l ++ [z.2 - 1]
  q == r && (l.isPrefixOf p || p.isPrefixOf l) || (e.places q).any fun (o, l) => o == r && l.isPrefixOf p
/-- Whether somebody looks at `x`, at what holds it or at what is in it, after this. -/
def Env.needed (e : Env) (x : FVarId) (later : Uses) : Bool := later.any (e.meets (e.pathOf x))
/-- Places of which something is looked at later, but for what comes from `but`. -/
def Env.seen (e : Env) (later : Uses) (but : List FVarId := []) : List (FVarId × Path) :=
  if e.views.isEmpty then [] else later.fold (fun l (z, _) => e.places (e.pathOf z).1 but ++ l) []
/-- What one who gets it can rely on, if `later` is looked at afterwards. -/
def Env.shapeFor (e : Env) (x : FVarId) (later : Uses) : Sh := if e.isPlain x then .all else Id.run do
  let (r, p) := e.pathOf x; let mut s := e.shapeOf x
  -- Who looks only at a part of it does not mind what becomes of the other parts.
  for z in later do if e.meets (r, p) z then
    let (q, l) := e.pathOf z.1; let l := if z.2 == 0 then l else l ++ [z.2 - 1]
    if q == r && p.length < l.length && p.isPrefixOf l && !(e.places q).any (fun (o, m) => o == r && m.isPrefixOf p) then s := s.put (l.drop p.length) else return .sh
  for (o, q) in e.seen later do if o == r then
    if p.isPrefixOf q then s := s.put (q.drop p.length) else if q.isPrefixOf p then s := .sh
  return s
def Env.give (e : Env) (x : FVarId) (later : Uses) : Sh × Env := (e.shapeFor x later, e.share x)
/-- After something got `x`, or a copy of these parts of it. Of what was copied whole nothing went away, and of a copied array only what is in it is in two places. -/
def Env.gone (e : Env) (x : FVarId) (copies : List Path) : Env :=
  let (r, p) := e.pathOf x; if copies.contains [deep] then e else if copies.contains [] then e.shareAt (r, p ++ [0]) else e.share x
def add (e : Env) (x : FVarId) (s : Sh) (o : From := .other) (t : List (Nat × Path) := []) : M Env := do
  modify fun g => { g with from_ := g.from_.insert x o }
  return { e with shape := e.shape.insert x (s.cut 16), taint := e.taint.insert x (smaller t) }
def addPlain (e : Env) (x : FVarId) : M Env := do return { ← add e x .all with plain := e.plain.insert x }

/-- Lean also makes one of these without the type. -/
def lineOf (n : Name) : Option Nat := match (match n with | .str p "_redArg" => p | n => n) with | .str `Tsunagi s => if s.startsWith "atLine" then (s.drop 6).toNat? else none | _ => none
def isLine (n : Name) : Bool := (lineOf n).isSome
def isCopy (n : Name) : Bool := n == `Tsunagi.copy || n == `Tsunagi.copy._redArg
def changes : List Name := [``Array.set, ``Array.set!, ``Array.uset, ``Array.swap]
def grows : List Name := [``Array.push, ``Array.pop]
def makes : List Name := [``Array.replicate, ``Array.mk, ``Array.mkEmpty, ``Array.emptyWithCapacity]
/-- These only look at the array. What they take out of one is shared from then on. -/
def reads : List Name := [``Array.size, ``Array.usize, ``Array.getInternal, ``Array.get!Internal, ``Array.uget, ``Array.toList, ``Array.toListImpl]
/-- Takes something out of an array: where its inputs have the array, the place, and what comes if there is no such place. -/
def takes : List (Name × Nat × Nat × Option Nat) := [(``Array.getInternal, 1, 2, none), (``Array.uget, 1, 2, none), (``Array.get!Internal, 2, 3, some 1)]
def but (l : List (Option FVarId)) (j : Nat) (u : Uses) : Uses := l.zipIdx.foldl (fun u (a, i) => match a with | some f => if i == j then u else u.insert (f, 0) | none => u) u
def varsOf (l : Array (Arg .impure)) : List (Option FVarId) := l.toList.map fun | .fvar f => some f | _ => none

structure Jump where
  env : Env
  shapes : List Sh
  taints : List (List (Nat × Path))
  from_ : List (List (FVarId × Path))
  plains : List Bool
  /-- For those that nobody may change: of what each is only one more name. -/
  names : List (List (FVarId × Path))
abbrev R := Sh × List (Nat × Path)
partial def endsIn (c : Code .impure) : Nat := match c with
  | .let _ k | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ => endsIn k
  | .jp d k => endsIn d.value + endsIn k
  | .cases c => c.alts.foldl (fun n a => n + endsIn a.getCode) 0
  | .jmp .. | .return _ => 1
  | _ => 0
/-- The next end of a way, and what is copied there. -/
def ending (me : Name) (l : List (Nat × Path)) : M Unit := modify fun g => { g with at_ := g.at_ + 1, ends := if l.isEmpty then g.ends.erase (me, g.at_) else g.ends.insert (me, g.at_) l }
/-- Whether from here on nobody looks at this array, other than that the same place gets something new, and that first. So what was in that place is as good as out of it. -/
partial def onlySet (e : Env) (a : FVarId × Path) (i : FVarId) (code : Std.HashMap FVarId (Code .impure)) (jps : Std.HashMap FVarId Uses) (c : Code .impure) : Bool :=
  let none_ (u : Uses) := !u.any (e.meets a)
  match c with
  | .let d k =>
    let go (e : Env) := onlySet e a i code jps k
    if none_ (uses.vals d.value {}) then go e else match d.value with
    | .fap n l =>
      if isLine n then match l.back? with | some (.fvar y) => go { e with path := e.path.insert d.fvarId (e.pathOf y) } | _ => false
      else if [``Array.set, ``Array.set!, ``Array.uset].contains n then match varsOf l with
        | _ :: some b :: some j :: rest => e.pathOf b == a && j == i && none_ (rest.foldl (fun u x => match x with | some x => u.insert (x, 0) | none => u) {}) && none_ (uses jps k)
        | _ => false
      else false
    | _ => false
  | .jp d k => onlySet e a i (code.insert d.fvarId d.value) (jps.insert d.fvarId (uses jps d.value)) k
  | .jmp f l => none_ (uses.args l {}) && match code[f]? with | some c => onlySet e a i code jps c | none => false
  | .cases c => c.alts.all fun b => onlySet e a i code jps b.getCode
  | .return f => none_ (({} : Uses).insert (f, 0))
  | .unreach _ => true
  | _ => false
def R.meet (a b : R) : R := (a.1.meet b.1, (a.2 ++ b.2).eraseDups)
partial def go (me : Name) (jumps : Std.HashMap FVarId Jump) (jps : Std.HashMap FVarId Uses) (c : Code .impure) (e : Env) : M (R × Std.HashMap FVarId Jump) := do
  match c with
  | .let d k =>
    let x := d.fvarId; let next := go me jumps jps k
    let also (l : List (Nat × Path)) : M Unit := modify fun g => if l.isEmpty then { g with also := g.also.erase x } else { g with also := g.also.insert x l, whose := g.whose.insert x me }
    let small := match d.type with | ImpureType.uint8 | ImpureType.uint16 | ImpureType.uint32 | ImpureType.uint64 | ImpureType.usize | ImpureType.tagged => true | _ => false
    match d.value with
    | .oproj i y _ => let (r, p) := e.pathOf y; next { e with path := e.path.insert x (r, p ++ [i]) }
    | .box _ y _ | .unbox y _ => next { e with path := e.path.insert x (e.pathOf y) }
    | .ctor i l _ =>
      if !i.isRef then return ← next (← addPlain e x)
      let later := uses jps k; let l := varsOf l; let mut e := e; let mut out := []; let mut t := []; let mut fs := []; let mut copies := []
      if l.all fun | none => true | some f => e.isPlain f then return ← next (← addPlain e x)
      let wanted := (← get).deepAt.contains x; let before := e; let mut names := []; let mut mixed := false
      for (a, j) in l.zipIdx do match a with
        | none => out := .all :: out; fs := none :: fs
        | some f =>
          let busy := e.needed f (but l j later); let mine := e.taintOf f
          fs := (if busy then none else some (e.pathOf f)) :: fs
          let (s, e') := e.give f (but l j later)
          if s == .sh && !wanted then names := e.pathOf f :: names else if !e.isPlain f then mixed := true
          if wanted && s != .all then copies := (j, [deep]) :: copies; out := .all :: out else e := e'; out := s :: out; t := t ++ mine
      also copies
      note x (.fields (l.map (·.map e.pathOf)))
      -- Only around what nobody may change: so the same holds for all of it, and nothing was put away for good.
      if !names.isEmpty && !mixed then
        e ← add before x .sh (.made fs.reverse) t
        return ← next { e with views := e.views.insert x (names, none) }
      next (← add e x (if out.all (· == .all) then .all else .node out.reverse) (.made fs.reverse) t)
    | .fap n l _ =>
      let l := varsOf l; let later := uses jps k
      -- It gives back the second array as it is.
      if n == `Array.propagateMark then if let some (some y) := l[3]? then return ← next { e with path := e.path.insert x (e.pathOf y) }
      if isLine n then if let some (some y) := l.getLast? then return ← next { e with path := e.path.insert x (e.pathOf y) }
      -- A copy on purpose is new, and who wrote it knows.
      if isCopy n then return ← next (← add e x .all)
      if changes.contains n || grows.contains n then
        let some (some a) := l[1]? | return ← next (← add e x .sh)
        let set := changes.contains n; let old := e.pathOf a; let free := !e.needed a (but l 1 later); let wanted := (← get).deepAt.contains x
        let came : Option (FVarId × Nat) := if n == ``Array.push then (l[2]?.join).map (·, 2) else if n == ``Array.swap || n == ``Array.pop then none else (l[3]?.join).map (·, 3)
        -- What was read at this place before is not in there any more.
        let here := if n == ``Array.swap || !set then [] else e.views.toList.filter fun (_, _, i) => i.any fun (o, i) => o == old && some i == l[2]?.join
        -- So the array after the change has nothing in common with these, and if there is only one, nobody else has it.
        let here := here.map (·.1)
        let whole := e.shapeOf a
        -- What is added to an empty one has no place in common with anything.
        let first := n == ``Array.push && e.empty.contains old.1
        let own := first || free && whole != .sh
        let el := if first then .all else if free && !(e.seen later here).any (fun o => o.1 == old.1 && (old.2 ++ [0]).isPrefixOf o.2) then whole.at 0 else .sh
        let mut t := e.taintOf a; let mut copies := []; let mut whence := none; let mut sv := .all
        let mut e := e
        if let some (f, j) := came then
          let busy := e.needed f (but l j later)
          unless busy do whence := some (e.pathOf f)
          sv := e.shapeFor f (but l j later)
          if wanted && sv != .all then copies := (j, [deep]) :: copies; sv := .all else t := t ++ e.taintOf f
        note x (.changed old (came.map (e.pathOf ·.1)))
        e := (e.give a later).2
        if let some (f, j) := came then unless copies.contains (j, [deep]) do e := e.share f
        if free then for y in here do
          e := { e with views := e.views.erase y, shape := e.shape.insert y (if here.length == 1 then ((e.shape[y]?).getD .sh).meet el else .sh) }
          if here.length == 1 then modify fun g => { g with from_ := g.from_.insert y (.taken old) }
        let all_ := wanted && el != .all
        if all_ then copies := (1, [deep]) :: copies
        also copies
        let own := own || all_
        let from_ : From := .change set (if free then some old else none) whence
        if set then
          if free then ask me old
          modify fun g => { g with changesCopy := if own then g.changesCopy.erase x else g.changesCopy.insert x (me, old, !free) }
          modify fun g => if own then { g with choices := g.choices.insert x .inPlace, inPlace := g.inPlace + 1 } else { g with choices := g.choices.erase x, copying := (me, n) :: g.copying }
        -- One that grew sees the same places as the one before. A copy has places of its own, but what is in them is the same.
        let el := if all_ then .all else if own then el else .sh
        return ← next (← add e x (if own || set then .array (el.meet sv) else .sh) from_ t)
      if let some (_, ia, ii, none_) := takes.find? (·.1 == n) then if let some (some a) := l[ia]? then
        if e.isPlain a && (none_.bind (l[·]?.join)).all e.isPlain then return ← next (← addPlain e x)
        let old := e.pathOf a; note x (.element old)
        let at_ := l[ii]?.join; let t := e.taintAt (old.1, old.2 ++ [0])
        let seen := (e.seen later).any fun o => o.1 == old.1 && (old.2 ++ [0]).isPrefixOf o.2
        let mut s := if seen then .sh else (e.shapeOf a).at 0
        let mut e := e; let mut copies := []
        -- Nobody else has it, if it is out of there, or the array is of no use any more. What was read before and is still looked at may be the same one.
        let code := (← get).jpCode
        let out_ := match at_ with | some i => !seen && onlySet e old i code jps k | none => false
        if let some j := none_ then if let some (some f) := l[j]? then
          let sf := e.shapeFor f (but l j later)
          if (← get).deepAt.contains x && sf != .all then copies := [(j, [deep])] else s := s.meet sf
          e := e.share f
        also copies
        -- Only if the array goes on is it worth to want all of it. To take one thing out of it and no more, a copy of that one is enough.
        if out_ then return ← next (← add e x s (if later.any (e.meets old) then .taken old else .other) t)
        e ← add e x s .other t
        return ← next { e with views := e.views.insert x ([(old.1, old.2 ++ [0])], at_.map (old, ·)) }
      if makes.contains n then
        let some_ := l.filterMap id; let mut e := e
        if some_.all e.isPlain then
          e ← add e x .all
          return ← next (if n == ``Array.mkEmpty || n == ``Array.emptyWithCapacity then { e with empty := e.empty.insert x } else e)
        for f in some_ do e := e.share f
        return ← next (← add e x (.node []))
      if small || (← get).plainResult n && !(← get).decls.contains n then return ← next (← addPlain e x)
      unless (← get).decls.contains n do
        if reads.contains n then if let some (some a) := l[1]? then
          note x (.element (e.pathOf a))
          let e ← add e x ((e.shapeOf a).at 0) .other (let (r, p) := e.pathOf a; e.taintAt (r, p ++ [0]))
          return ← next { e with views := e.views.insert x ([let (r, p) := e.pathOf a; (r, p ++ [0])], none) }
        let mut e := e; let mut t := []
        for b in l do if let some f := b then t := t ++ e.taintOf f; e := e.share f
        return ← next (← add e x .sh .other t)
      let plain := (← get).plainResult n
      if l.isEmpty then return ← next (← if plain then addPlain e x else add e x .sh)
      note x (.call me n (l.map (·.map e.pathOf)))
      let i ← infoOf n
      let mut copies := []; let mut moved := []
      for (a, j) in l.zipIdx do if let some f := a then
        let ws := i.want.filter (·.1 == j)
        if !ws.isEmpty then
          let s := e.shapeFor f (but l j later)
          for (_, p) in ws do
            let (r, q) := e.pathOf f
            unless (but l j later).any (e.meets (r, q ++ if isDeep p then p.dropLast else p)) do ask me (r, q ++ p) (if n == me then some (j, p) else none)
            if s.follow p == .sh then copies := (j, p) :: copies
          moved := (f, copies.filterMap fun (k, p) => if k == j then some p else none) :: moved
      modify fun g => if copies.isEmpty then { g with choices := g.choices.erase x } else { g with choices := g.choices.insert x (.copies copies) }
      let mut e := e; let mut t := []; let mut kept := []
      -- Of what was copied whole only the copy went in.
      if !plain then for (j, p) in i.keeps do if let some (some f) := l[j]? then if !e.isPlain f && !copies.contains (j, [deep]) then
        let (r, q) := e.pathOf f; t := t ++ e.taintAt (r, q ++ p); kept := (r, q ++ p) :: kept
      -- What nobody may change anyway is only one more name for what is there.
      let name := i.out == .sh && !kept.isEmpty
      unless name do for y in kept do e := e.shareAt y
      for (f, c) in moved do e := e.gone f c
      if plain then return ← next (← addPlain e x)
      e ← add e x i.out (.result n) t
      next (if name then { e with views := e.views.insert x (kept, none) } else e)
    | .pap _ l _ =>
      let mut e := e; let mut t := []
      for a in varsOf l do if let some f := a then t := t ++ e.taintOf f; e := e.share f
      next (← add e x .sh .other t)
    | .fvar f l =>
      let mut t := e.taintOf f; let mut e := e.share f
      for a in varsOf l do if let some f := a then t := t ++ e.taintOf f; e := e.share f
      next (← add e x .sh .other t)
    | _ => next (← addPlain e x)
  | .jp d k =>
    -- So that a jump finds the inputs.
    modify fun g => { g with from_ := g.from_.insert d.fvarId (.made (d.params.toList.map fun p => some (p.fvarId, []))), jpCode := g.jpCode.insert d.fvarId d.value }
    let (r, jumps) ← go me jumps (jps.insert d.fvarId (uses jps d.value)) k e
    let some j := jumps[d.fvarId]? | modify (fun g => { g with at_ := g.at_ + endsIn d.value }); return (r, jumps)
    let mut e' := j.env
    for (p, i) in d.params.zipIdx do e' ← add e' p.fvarId (j.shapes.getD i .sh) (.oneOf (j.from_.getD i [])) (j.taints.getD i [])
                                       if j.plains.getD i false then e' := { e' with plain := e'.plain.insert p.fvarId } else
                                       let names := j.names.getD i []; unless names.isEmpty do e' := { e' with views := e'.views.insert p.fvarId (names, none) }
    let (r', jumps) ← go me jumps jps d.value e'
    return (r.meet r', jumps)
  | .jmp f l =>
    let g ← get
    let ps : List FVarId := match g.from_[f]? with | some (.made l) => l.filterMap (fun o => o.map (fun x => x.1)) | _ => []
    let mut copies := []
    let all : List (Option (FVarId × Path)) := (varsOf l).map (·.map e.pathOf)
    modify fun g => { g with
      endArgs := g.endArgs.insert (me, g.at_) all
      arrives := (ps.zip all).foldl (fun m (p, a) => match a with | some a => m.insert p ((m.getD p {}).insert g.at_ a) | none => m) g.arrives }
    let later := jps.getD f {}; let l := varsOf l; let mut e := e; let mut shapes := []; let mut taints := []; let mut from_ := []; let mut names := []
    for (a, i) in l.zipIdx do match a with
      | some x =>
        let before := e.taintOf x
        from_ := (if e.needed x (but l i later) then [] else [e.pathOf x]) :: from_
        let (s, e') := e.give x (but l i later); let mut s := s; let mut mine := []
        unless e.isPlain x do for q in (ps[i]?.bind fun p => g.meets[p]?).getD [] do if s.follow q == .sh then mine := q :: mine; copies := (i, q) :: copies; s := s.grant q
        shapes := s :: shapes; taints := (if mine.contains [deep] then [] else before) :: taints
        if s == .sh && !e.isPlain x then names := [e.pathOf x] :: names else names := [] :: names; e := if mine.contains [deep] then e else e'
      | none => names := [] :: names; shapes := .all :: shapes; taints := [] :: taints; from_ := [] :: from_
    let before := e; let j : Jump := ⟨e, shapes.reverse, taints.reverse, from_.reverse, l.map fun | some x => before.isPlain x | none => true, names.reverse⟩
    let j := match jumps[f]? with
      | none => j
      | some o => ⟨o.env.meet j.env, (o.shapes.zip j.shapes).map fun (a, b) => a.meet b, (o.taints.zip j.taints).map fun (a, b) => (a ++ b).eraseDups, (o.from_.zip j.from_).map fun (a, b) => a ++ b, (o.plains.zip j.plains).map fun (a, b) => a && b, (o.names.zip j.names).map fun (a, b) => (a ++ b).eraseDups⟩
    ending me copies
    return ((.all, []), jumps.insert f j)
  | .cases c =>
    let mut r : R := (.all, []); let mut jumps := jumps
    for a in c.alts do let (r', j) ← go me jumps jps a.getCode e; r := r.meet r'; jumps := j
    return (r, jumps)
  | .return f =>
    modify fun g => { g with endArgs := g.endArgs.insert (me, g.at_) [some (e.pathOf f)], returns := g.returns.insert me ((g.returns.getD me {}).insert g.at_ (e.pathOf f)) }
    let mut s := e.shapeOf f; let mut copies := []
    unless e.isPlain f do for p in (← infoOf me).asked do
      let (r, q) := e.pathOf f; ask me (r, q ++ p)
      if s.follow p == .sh then copies := (0, p) :: copies; s := s.grant p
    ending me copies
    return ((s, if copies.any (·.2 == [deep]) then [] else e.taintOf f), jumps)
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ => go me jumps jps k e
  | .oset x _ y k _ => let mut e := e.share x; if let .fvar f := y then e := e.share f
                       go me jumps jps k e
  | _ => return ((.all, []), jumps)
def one (n : Name) : M Unit := do
  let some d := (← get).decls[n]? | return
  let .code c := d.value | return
  let i ← infoOf n; let dream := (← get).dream
  let mut e : Env := {}
  for (p, j) in d.params.zipIdx do if (← get).plainInput n j then e ← addPlain e p.fvarId else e ← add e p.fvarId (if dream then .all else .along (i.want.filterMap fun (k, p) => if k == j then some p else none)) (.input j) [(j, [])]
  e := { e with inputs := .ofList (d.params.toList.zipIdx.map fun (p, j) => (p.fvarId, j)) }
  modify fun g => { g with at_ := 0 }
  let ((out, keeps), _) ← go n {} {} c e
  let i ← infoOf n
  if (← get).plainResult n then return ← setInfo n { i with out := .all, keeps := [] }
  setInfo n { i with out := if dream then i.out else i.out.meet out |>.cut 16, keeps := (smaller (i.keeps ++ keeps)).mergeSort (toString · ≤ toString ·) }
/-- Where in the result of a function its cell number `j` is. -/
def cellAt (j : Nat) : Path := [1, 0] ++ List.replicate j 1 ++ [0]
/-- Functions that change cells: the inputs that are cells, in their order, and which cell each is. -/
abbrev Cells := List (Name × List (Nat × Nat))
def through (cells : Cells) : M Unit := do
  for (f, l) in cells do
    let i ← infoOf f
    for (p, c) in l do for (k, q) in i.want do if k == p then
      let have_ := ((← get).cells[c]?).getD []
      let new := wish have_ q; unless new == have_ do modify fun g => { g with cells := g.cells.insert c new, changed := true }
  for (f, l) in cells do for ((_, c), j) in l.zipIdx do for q in ((← get).cells[c]?).getD [] do
    let i ← infoOf f; let p := cellAt j ++ q
    let new := wish i.asked p; unless new == i.asked do setInfo f { i with asked := new }
def rounds (order : List Name) (cells : Cells) : M Nat := do
  let mut n := 0
  repeat
    modify fun g => { g with changed := false, copying := [], inPlace := 0, dirty := {} }
    for f in order do one f
    through cells
    n := n + 1
    -- Then only what stands on something that changed, and at the end all once more.
    for _ in [0 : 400] do
      let d := (← get).dirty; if d.isEmpty then break
      modify fun g => { g with dirty := {} }
      for f in order do if d.contains f || (← get).dirty.contains f then
        modify fun g => { g with dirty := g.dirty.erase f }
        one f
      through cells
    if !(← get).changed then break
    if n > 200 then panic! "no end"
  return n
partial def called (c : Code .impure) (l : Std.HashSet Name := {}) : Std.HashSet Name := match c with
  | .let d k => called k (match d.value with | .fap n _ | .pap n _ => l.insert n | _ => l)
  | .jp d k => called k (called d.value l)
  | .cases c => c.alts.foldl (fun l a => called a.getCode l) l
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ => called k l
  | _ => l
/-- First who wants what, and then what each really gets. Wishes can come in the second part too, and only grow. -/
def solve (ds : Array (Decl .impure)) (cells : Cells := []) (plain : Std.HashMap Name (Array Bool × Bool) := {}) : G × Nat := Id.run do
  let order := ds.toList.map (·.name)
  let callers := ds.foldl (init := ({} : Std.HashMap Name (List Name))) fun m d => match d.value with
    | .code c => (called c).fold (fun m f => m.insert f (d.name :: m.getD f [])) m
    | _ => m
  let g : G := { plain, callers, decls := .ofList (ds.toList.filterMap fun d => match d.value with | .code _ => some (d.name, d) | _ => none) }
  let (n, g) := (rounds order cells).run g
  let mut g := g; let mut n := n
  -- With more wishes on the way more comes back as owned, so that is looked at anew until there are no more.
  for _ in [0 : 20] do
    let wishes (g : G) := (g.info.fold (fun n f i => n + hash (f, i.want, i.asked)) 0, g.meets.fold (fun n f l => n + hash (f, l)) 0, g.deepAt.size)
    let old := wishes g
    let (m, h) := (rounds order cells).run { g with dream := false, info := g.info.map fun _ i => { i with out := .all } }
    g := h; n := n + m
    if wishes g == old then break
  return (g, n)

/-! ## What is copied of a cell -/
/-- Where in the code: at a value, or at the end of a way. -/
inductive Site | value (x : FVarId) | ending (n : Nat)
  deriving BEq, Inhabited
/-- The inputs of its function from which a value may come: which one, where in it, and whether it was taken out of an array. -/
partial def trace (g : G) (x : FVarId × Path) (inside : Bool := false) : StateM (Std.HashSet (FVarId × Path)) (List (Nat × Path × Bool)) := do
  let (r, p) := x
  if (← get).contains x || p.length > 16 || (← get).size > 2000 then return []
  modify (·.insert x)
  if let some (.input i) := g.from_[r]? then return [(i, p, inside)]
  if let some l := g.arrives[r]? then return ← l.toList.flatMapM fun (_, y, o) => trace g (y, o ++ p) inside
  match g.holds[r]? with
  | some (.fields l) => match p with
    | i :: q => if i == deep then l.flatMapM fun | some (y, o) => trace g (y, o ++ p) inside | none => return [] else match l[i]? with | some (some (y, o)) => trace g (y, o ++ q) inside | _ => return []
    | [] => return []
  | some (.changed (y, o) v) => return (← trace g (y, o ++ p) inside) ++ (← match v with | some (z, u) => if p == [deep] then trace g (z, u ++ p) inside else return [] | none => return [])
  | some (.element (y, o)) => trace g (y, o ++ [deep]) true
  | some (.call _ f l) =>
    ((g.returns.getD f {}).toList).flatMapM fun (_, y, o) => do
      (← trace g (y, o ++ p) inside).flatMapM fun (j, q, b) => match l[j]? with | some (some (z, u)) => trace g (z, u ++ q) b | _ => return []
  | none => return []
def origins (g : G) (x : FVarId × Path) : List (Nat × Path × Bool) := (trace g x).run' {} |>.run
/-- The ways on which a value came here, each with the end where it set out. -/
partial def ways (g : G) (x : FVarId × Path) (s : Site) : List ((FVarId × Path) × Site) :=
  let (r, p) := x
  if let some l := g.arrives[r]? then l.toList.flatMap fun (n, y, o) => ways g (y, o ++ p) (.ending n)
  else match g.holds[r]?, p with
    | some (.fields l), i :: q => (match l[i]? with | some (some (y, o)) => ways g (y, o ++ q) s | _ => [])
    | _, _ => [(x, s)]
inductive Why
  /-- It is changed here, and what it was is used afterwards. -/
  | still
  /-- The same, and this function changes it. -/
  | handed (f : Name)
  /-- It is in two places from here on. -/
  | twice
  /-- This function only reads it, and it goes into another cell. -/
  | given
  deriving BEq, Inhabited, Repr
structure Copied where
  cell : Nat
  why : Why
  /-- The functions from the one with the cell to the one that copies, and where in each. -/
  way : List (Name × Site)
  /-- Where in the cell, and whether only what is in the array there. -/
  place : Path × Bool
  deriving Inhabited
/-- From an input of a function to the cells that may be there, over all its callers. -/
partial def climb (g : G) (callers : Std.HashMap Name (List (Name × FVarId × List (Option (FVarId × Path))))) (cells : Cells) (f : Name) (j : Nat) (q : Path) (b : Bool) (way : List (Name × Site)) :
    StateM (Std.HashSet (Name × Nat × Path)) (List (Nat × (Path × Bool) × List (Name × Site))) := do
  if (← get).contains (f, j, q) || (← get).size > 2000 then return []
  modify (·.insert (f, j, q))
  let here := match (cells.lookup f).bind (·.lookup j) with | some c => [(c, (q, b), way)] | none => []
  let more ← ((callers.getD f []).flatMapM fun (h, x, l) => match l[j]? with
    | some (some (y, o)) => (origins g (y, o ++ q)).flatMapM fun (i, q', b') => climb g callers cells h i q' (b || b') ((h, .value x) :: way)
    | _ => return [] : StateM _ _)
  return here ++ more
/-- All places where an array of a cell is copied and nobody wrote `copy`. `cells`: of each function that changes a cell, all inputs that are cells. `writes`: only those that it changes, in the order in which it gives them back. -/
def copied (g : G) (cells writes : Cells) : List Copied := Id.run do
  let mut callers : Std.HashMap Name (List (Name × FVarId × List (Option (FVarId × Path)))) := {}
  for (x, h) in g.holds do if let .call o f l := h then callers := callers.insert f ((o, x, l) :: callers.getD f [])
  let mut out := []
  let look (me : Name) (x : FVarId × Path) (why : Why) (s : Site) : List Copied :=
    (origins g x).flatMap fun (j, q, b) => ((climb g callers cells me j q b [(me, s)]).run' {} |>.run).map fun (c, place, way) => ⟨c, why, way, place⟩
  for (x, me, a, busy) in g.changesCopy do out := out ++ look me a (if busy then .still else .twice) (.value x)
  for (x, c) in g.choices do if let .copies l := c then if let some (.call me f args) := g.holds[x]? then
    for (j, p) in l do if let some (some (y, o)) := args[j]? then out := out ++ look me (y, o ++ p) (.handed f) (.value x)
  for (x, l) in g.also do if let some h := g.holds[x]? then
    let args := match h with | .fields l => l | .changed a v => [none, some a, v, v] | _ => []
    for (j, p) in l do if let some (some (y, o)) := args[j]? then if let some me := g.whose[x]? then out := out ++ look me (y, o ++ p) .twice (.value x)
  for ((me, n), l) in g.ends do for (j, p) in l do if let some (some (y, o)) := ((g.endArgs.getD (me, n) [])[j]?) then out := out ++ look me (y, o ++ p) .twice (.ending n)
  for (f, l) in writes do for ((_, c), k) in l.zipIdx do for q in (g.cells[c]?).getD [] do
    for (n, y, o) in (g.returns.getD f {}).toList do for (z, s) in ways g (y, o ++ cellAt k ++ q) (.ending n) do for (j, p, b) in origins g z do
      if (l.lookup j).isNone then if let some from_ := (cells.lookup f).bind (·.lookup j) then out := ⟨from_, .given, [(f, s)], (p, b)⟩ :: out
  return out
/-- The first line that is told from here on. -/
partial def firstLine (jps : Std.HashMap FVarId (Option Nat)) (c : Code .impure) : Option Nat := match c with
  | .let d k => (match d.value with | .fap f _ => lineOf f | _ => none) <|> firstLine jps k
  | .jp d k => firstLine (jps.insert d.fvarId (firstLine jps d.value)) k
  | .cases c => c.alts.findSome? fun a => firstLine jps a.getCode
  | .jmp f _ => (jps[f]?).join
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ => firstLine jps k
  | _ => none
/-- Where a function is called, or taken as a value. -/
partial def sitesOf (c : Code .impure) (f : Name) (l : List FVarId := []) : List FVarId := match c with
  | .let d k => sitesOf k f (match d.value with | .fap n _ | .pap n _ => if n == f || n == f ++ `_boxed then d.fvarId :: l else l | _ => l)
  | .jp d k => sitesOf k f (sitesOf d.value f l)
  | .cases c => c.alts.foldl (fun l a => sitesOf a.getCode f l) l
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ => sitesOf k f l
  | _ => l
/-- The lines on which something was written: for a value the next one that is told after it, for the end of a way the last one before. -/
partial def lines (c : Code .impure) (last : Option Nat := none) (told : Std.HashMap FVarId Nat := {}) (jps : Std.HashMap FVarId (Option Nat) := {}) : StateM Nat (Option Nat × List (Site × Option Nat)) := match c with
  | .let d k => do
    -- What is inside of something else says more than what is around it.
    let (here, told) := match d.value with
      | .fap f l => match lineOf f with
        | some n => let n := (match l.back? with | some (.fvar y) => told[y]? | _ => none).getD n; (some n, told.insert d.fvarId n)
        | none => (none, told)
      | _ => (none, told)
    let (next, l) ← lines k (here <|> last) told jps
    return (here <|> next, (.value d.fvarId, next <|> last) :: l)
  | .jp d k => do
    -- In the order of the numbers of `go`: first what comes after.
    let (a, l) ← lines k last told (jps.insert d.fvarId (firstLine jps d.value)); let (b, m) ← lines d.value last told jps
    return (a <|> b, l ++ m)
  | .cases c => do
    let mut out := []; let mut first := none
    for a in c.alts do let (n, l) ← lines a.getCode last told jps; first := first <|> n; out := out ++ l
    return (first, out)
  | .jmp f _ => do let n ← get; set (n + 1); let next := (jps[f]?).join; return (next, [(.ending n, next <|> last)])
  | .return _ => do let n ← get; set (n + 1); return (none, [(.ending n, last)])
  | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .oset _ _ _ k _ => lines k last told jps
  | _ => return (none, [])
end Tsunagi.Boost.Give
