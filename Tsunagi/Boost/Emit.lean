import Lean
import Tsunagi.Boost.Give
import Tsunagi.Boost.Known
open Lean Compiler LCNF
namespace Tsunagi.Boost.Write
/-! Writes C for functions of Lean, and nothing in it counts who uses what. -/
def skipped : List Name := [`resetReuse, `inferBorrow, `explicitRc, `expandResetReuse, `coalesceRc, `saveImpure, `saveMono, `inferVisibility, `detectSimpleGround, `toposortPass, `toposort]
/-- The same for functions that were made on the way, by the types they had last. -/
initialize typed : IO.Ref (Std.HashMap Name (Array Expr × Expr)) ← IO.mkRef {}

instance : Inhabited ((pu : Purity) × Array (Decl pu)) := ⟨⟨.pure, #[]⟩⟩
instance : Inhabited (CompilerM ((pu : Purity) × Array (Decl pu))) := ⟨throwError "no such phase"⟩
def runPasses (passes : Array Pass) (inP : Purity) (ds : Array (Decl inP)) : CompilerM ((pu : Purity) × Array (Decl pu)) := do
  let mut state : (pu : Purity) × Array (Decl pu) := ⟨inP, ds⟩
  for pass in passes do
    if skipped.contains pass.name then continue
    if pass.name == `toImpure then if let ⟨.pure, ds⟩ := state then
      for d in ds do
        let mut t := d.type
        for p in d.params do t := match t with | .forallE _ _ b _ => b.instantiate1 (.fvar p.fvarId) | t => t
        typed.modify (·.insert d.name (d.params.map (·.type), t))
    state ← withPhase pass.phase do
      state.fst.withAssertPurity pass.phase.toPurity fun h => do
        let ds := h ▸ state.snd
        -- What is worked out once gets names of its own. Lean has made some with the same names before, which may be something else, and would take their types.
        if pass.name == `extractClosed then
          let names := ds.map (·.name)
          let out ← pass.run (ds.map fun d => { d with name := `own ++ d.name })
          return ⟨_, out.map fun d => match names.find? (`own ++ · == d.name) with | some n => { d with name := n } | none => d⟩
        return ⟨_, ← pass.run ds⟩
  return state
def impureOf (n : Name) : CoreM (Array (Decl .impure)) := do
  let m ← getPassManager
  CompilerM.run do
    let ⟨p, ds⟩ ← match ← getMonoDecl? n with
      | some d => runPasses (m.monoPassesNoLambda.filter fun p => p.name == `toImpure || p.name == `extractClosed) .pure #[← d.internalize]
      | none => runPasses (m.basePasses ++ m.monoPasses ++ m.monoPassesNoLambda) .pure (markRecDecls #[← toDecl n])
    let ⟨p, ds⟩ ← withPhase .impure <| runPasses m.impurePasses p ds
    match p, ds with | .impure, ds => return ds | _, _ => throwError "still pure"

/-- Whether there can be no array in a value of this type. What is not clear is not plain. Functions may keep some, and so may what a type leaves open. -/
partial def arrayless (t : Expr) (seen : Array Expr := #[]) : MetaM Bool := do
  if seen.contains t then return true
  let t ← Meta.whnf t
  if seen.contains t then return true
  if t.isSort then return true
  let .const n _ := t.getAppFn | return false
  if [``String, ``ByteArray, ``Nat, ``Int, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Char, ``Float, ``Float32, `lcErased].contains n then return true
  if [``Array, ``Thunk, ``Task, `lcAny, ``FloatArray].contains n || seen.size > 200 then return false
  let .inductInfo i ← getConstInfo n | return false
  let args := t.getAppArgs
  if args.size < i.numParams || i.isUnsafe then return false
  for c in i.ctors do
    let some type ← observing? (Meta.instantiateForall (← Meta.inferType (.const c t.getAppFn.constLevels!)) (args.extract 0 i.numParams)) | return false
    let none_ ← Meta.forallTelescopeReducing type fun xs _ => xs.allM fun x => do
      let f := (← instantiateMVars (← Meta.inferType x)).headBeta
      if ← (try Meta.isProp f catch _ => pure false) then return true
      if f.hasFVar then return false
      arrayless f (seen.push t)
    unless none_ do return false
  return true
/-- Whether there may be an array at this place of a value, or if `inside`, in what is in the array there. What is not clear may have one. -/
partial def holdsArray (t : Expr) (p : Give.Path) (inside : Bool) : MetaM Bool := do
  let t ← Meta.whnf t
  let .const n _ := t.getAppFn | return true
  let args := t.getAppArgs
  let fields (c : Name) (i : ConstructorVal) : MetaM (Array Expr) := do
    let type ← Meta.instantiateForall (← Meta.inferType (.const c t.getAppFn.constLevels!)) (args.extract 0 i.numParams)
    Meta.forallTelescopeReducing type fun xs _ => xs.mapM fun x => return (← Meta.inferType x).headBeta
  if n == ``Array then
    if p.head?.all (· == Give.deep) then if inside then return !(← arrayless args[0]!) else return true
    return true
  let .inductInfo i ← getConstInfo n | return true
  if let some s ← hasTrivialStructure? n then
    let some f := (← fields s.ctorName (← getConstInfoCtor s.ctorName))[s.fieldIdx]? | return true
    return ← holdsArray f p inside
  let k :: q := p | return !(← arrayless t)
  if k == Give.deep then return !(← arrayless t)
  for c in i.ctors do
    let layout ← getCtorLayout c
    for (info, f) in layout.fieldInfo.zip (← fields c (← getConstInfoCtor c)) do if let .object j _ := info then if j == k then if f.hasFVar || (← holdsArray f q inside) then return true
  return false
/-- Of each function, by the types that Lean has for it before they go: the inputs without arrays, and the result. -/
def one (t : Expr) : CoreM Bool := do
  if t.hasLooseBVars || t.hasFVar then return false
  -- The compiler leaves out the universes, and without them no type is found that has one.
  let env ← getEnv
  let t := t.replace fun | .const n l => (env.find? n).bind fun c => if l.length == c.levelParams.length then none else some (.const n (c.levelParams.map fun _ => .zero)) | _ => none
  try Meta.MetaM.run' (arrayless t) catch _ => return false
def plainOf (n : Name) : CoreM (Array Bool × Bool) := do
  if let some (l, r) := (← typed.get)[n]? then return (← l.mapM one, ← one r)
  let mut t ← try getOtherDeclMonoType n catch _ => return (#[], false)
  let mut l := #[]
  while t.isForall do l := l.push (← one t.bindingDomain!); t := t.bindingBody!
  return (l, ← one t)

/-- What `own.h` has itself. -/
def bottom (n : Name) : CoreM Bool := return isExtern (← getEnv) n || [``Nat.reprFast, ``Nat.repr, `Tsunagi.Linux.Sys.arguments].contains n || Give.isCopy n

def cType (e : Expr) : String := match e with
  | ImpureType.uint8 => "uint8_t" | ImpureType.uint16 => "uint16_t" | ImpureType.uint32 => "uint32_t" | ImpureType.uint64 => "uint64_t"
  | ImpureType.usize => "size_t" | ImpureType.float => "double" | ImpureType.float32 => "float" | _ => "V"
/-- Into a word, for who takes any type, and out of it. -/
def give (type call : String) : String := match type with | "V" => call | "uint64_t" | "size_t" => s!"box64({call})" | "double" => s!"boxd({call})" | "float" => s!"boxf({call})" | _ => s!"N({call})"
def taken (type x : String) : String := match type with | "V" => x | "uint64_t" | "size_t" => s!"unbox64({x})" | "double" => s!"unboxd({x})" | "float" => s!"unboxf({x})" | t => s!"(({t})({x} >> 1))"
def simple (n : Name) : String := "p_" ++ String.join ((toString n).toList.map fun c => if c.isAlphanum then toString c else if c == '!' then "_b" else if c == '?' then "_q" else "_")
def fnName (n : Name) : String := "f" ++ n.mangle "_"
def unboxed (n : Name) : Name := match n with | .str p "_boxed" => p | n => n
def cString (s : String) : String := "\"" ++ String.join (s.toUTF8.toList.map fun b =>
  let d (n : Nat) := toString n
  "\\" ++ d (b.toNat / 64) ++ d (b.toNat / 8 % 8) ++ d (b.toNat % 8)) ++ "\""

structure St where
  out : String := ""
  strings : Array String := #[]
  ids : Std.HashMap FVarId Nat := {}
  next : Nat := 0
  used : Array Name := #[]
  papped : NameSet := {}
  jps : Std.HashMap FVarId (Array (Param .impure)) := {}
  /-- The function that is written, for calls of itself at the end. -/
  self : Name := .anonymous
  choices : Std.HashMap FVarId Give.Choice := {}
  also : Std.HashMap FVarId (List (Nat × Give.Path)) := {}
  ends : Std.HashMap (Name × Nat) (List (Nat × Give.Path)) := {}
  at_ : Nat := 0
  /-- The ways in which something is copied. -/
  copiers : Array (List Give.Path) := #[]
  ps : Array (Param .impure) := #[]
  /-- Texts that the loop has for itself, and the changes that are made in their place. -/
  mine : List FVarId := []
abbrev W := StateRefT St CoreM
def w (s : String) : W Unit := modify fun t => { t with out := t.out ++ s }
def nm (f : FVarId) : W String := do
  let s ← get
  match s.ids[f]? with
  | some i => return s!"x{i}"
  | none => set { s with ids := s.ids.insert f s.next, next := s.next + 1 }; return s!"x{s.next}"
def arg : Arg .impure → W String | .fvar f => nm f | _ => return "E"
def args (l : Array (Arg .impure)) : W String := do return ", ".intercalate (← l.toList.mapM arg)
def some0 (l : Array (Arg .impure)) : W String := if l.isEmpty then return "0" else args l
def str (s : String) : W String := do
  let k := (← get).strings.size; modify fun t => { t with strings := t.strings.push s }; return s!"((V)&s{k})"

/-- `x`, but of what lies on these ways a copy that is new. -/
def fresh (ps : List Give.Path) (x : String) : W String := do
  if ps.isEmpty then return x
  let ps := (ps.foldl Give.wish []).mergeSort (toString · ≤ toString ·)
  let k ← match (← get).copiers.idxOf? ps with
    | some k => pure k
    | none => let k := (← get).copiers.size; modify fun t => { t with copiers := t.copiers.push ps }; pure k
  return s!"fresh{k}({x})"
/-- A number as it stands in the program. A large one is there before all requests. -/
def natLit (n : Nat) : String := if n < 2 ^ 62 then s!"N({n}ull)" else
  let l := (List.range (n.log2 / 64 + 1)).map fun i => s!"{n >>> (64 * i) % 2 ^ 64}ull"
  s!"(\{ static const uint64_t l_[] = \{{", ".intercalate l}}; static const Bytes b_ = \{TEXT, 0, {8 * l.length}, (uint8_t *)l_, 0}; (V)&b_; })"
/-- The inputs of a call, with what must be copied before. -/
def given (d : LetDecl .impure) (l : Array (Arg .impure)) : W (List String) := do
  let c := (match (← get).choices[d.fvarId]? with | some (.copies c) => c | _ => []) ++ ((← get).also[d.fvarId]?).getD []
  l.toList.zipIdx.mapM fun (a, i) => do fresh (c.filterMap fun (j, p) => if i == j then some p else none) (← arg a)
def value (d : LetDecl .impure) : W String := do match d.value with
  | .lit l => match l with
    | .nat n => return natLit n
    | .str s => str s
    | .uint8 n => return toString n | .uint16 n => return toString n | .uint32 n => return s!"{n}u" | .uint64 n | .usize n => return s!"{n}ull"
  | .erased => return "E"
  | .fvar f #[] => nm f
  | .fvar f l => return s!"app({← nm f}, {l.size}, (V[])\{{← args l}})"
  | .ctor i l _ =>
    if i.isRef then let l ← if l.isEmpty then pure "0" else (", ".intercalate ·) <$> given d l
                    return s!"ctor({i.cidx}, {i.size}, {8 * i.usize + i.ssize}, (V[])\{{l}})"
    else if cType d.type == "V" then return s!"N({i.cidx})" else return toString i.cidx
  | .oproj i x _ => return s!"FIELD({← nm x}, {i})"
  | .uproj i x _ => return s!"FIELD({← nm x}, {i})"
  | .sproj n o x _ => return s!"SCALAR({cType d.type}, {← nm x}, {n}, {o})"
  | .fap n l _ =>
    modify fun t => { t with used := t.used.push n }
    if l.isEmpty && !(← bottom n) then return s!"{fnName n}()"
    if (← get).mine.contains d.fvarId then return s!"{simple n}_own({", ".intercalate (← given d l)})"
    if let some .inPlace := (← get).choices[d.fvarId]? then return s!"{simple n}_own({", ".intercalate (← given d l)})"
    return s!"{if ← bottom n then simple n else fnName n}({", ".intercalate (← given d l)})"
  | .pap n l _ =>
    let n := unboxed n
    modify fun t => { t with used := t.used.push n, papped := t.papped.insert n }
    return s!"pap(w{fnName n}, ARITY_{fnName n}, {l.size}, (V[])\{{← some0 l}})"
  | .box t x _ => return give (cType t) (← nm x)
  | .unbox x _ => return taken (cType d.type) (← nm x)
  | _ => throwError "a value of counting"

/-- What goes along at the end of a way, with what must be copied before. The ends have numbers, in the same order as in `Give.go`. -/
def atEnd (l : List String) : W (List String) := do
  let t ← get; let c := (t.ends[(t.self, t.at_)]?).getD []; set { t with at_ := t.at_ + 1 }
  l.zipIdx.mapM fun (a, i) => fresh (c.filterMap fun (j, p) => if i == j then some p else none) a
partial def code (c : Code .impure) : W Unit := do match c with
  | .let d k =>
    -- A call of itself at the end is a jump.
    if let (.fap n l _, .return r) := (d.value, k) then if n == (← get).self && r == d.fvarId then
      let ps := (← get).ps
      w "{ "
      for (p, a) in ps.toList.zip (← given d l) do w s!"{cType p.type} t{← nm p.fvarId} = {a}; "
      for p in ps do w s!"{← nm p.fvarId} = t{← nm p.fvarId}; "
      discard <| atEnd []
      let vs ← (ps.toList.filter (cType ·.type == "V")).mapM fun p => nm p.fvarId
      w s!"if (__builtin_expect(here.now != m_, 0) && full(m_)) \{ V r_[] = \{{", ".intercalate (vs ++ ["E"])}}; compact(m_, r_, {vs.length}); {String.join (vs.zipIdx.map fun (v, i) => s!"{v} = r_[{i}]; ")}} "
      w "goto start; }\n"; return
    w s!"{cType d.type} {← nm d.fvarId} = {← value d};\n"; code k
  | .jp d k =>
    modify fun t => { t with jps := t.jps.insert d.fvarId d.params }
    for p in d.params do w s!"{cType p.type} {← nm p.fvarId};\n"
    w "{\n"; code k; w "}\n"
    w s!"j{← nm d.fvarId}: ;\n\{\n"; code d.value; w "}\n"
  | .jmp f l =>
    let ps := (← get).jps.getD f #[]
    w "{ "
    for (p, a) in ps.toList.zip (← atEnd (← l.toList.mapM arg)) do w s!"{cType p.type} t{← nm p.fvarId} = {a}; "
    for p in ps do w s!"{← nm p.fvarId} = t{← nm p.fvarId}; "
    w s!"goto j{← nm f}; }\n"
  | .cases c =>
    w s!"switch (TAG({← nm c.discr})) \{\n"
    let n := c.alts.size; let mut i := 0
    for a in c.alts do
      i := i + 1
      match a with
      | .ctorAlt info k _ => w (if i == n then "default: {\n" else s!"case {info.cidx}: \{\n"); code k
      | .default k => w "default: {\n"; code k
      w "}\n"
    w "}\n"
  | .return f => w s!"return {(← atEnd [← nm f]).head!};\n"
  | .unreach _ => w "__builtin_unreachable();\n"
  | .uset x i y k _ => w s!"FIELD({← nm x}, {i}) = {← nm y};\n"; code k
  | .sset x i o y t k _ => w s!"SCALAR({cType t}, {← nm x}, {i}, {o}) = {← nm y};\n"; code k
  | .oset x i y k _ => w s!"FIELD({← nm x}, {i}) = {← arg y};\n"; code k
  | _ => throwError "a step of counting"

def protoOf (s : Signature .impure) : W String := do
  let ps ← s.params.toList.mapM fun p => return s!"{cType p.type} {← nm p.fvarId}"
  return s!"static {cType s.type} {fnName s.name}({if ps.isEmpty then "void" else ", ".intercalate ps})"

/-- Whether it calls itself at its end. -/
partial def loops (self : Name) (c : Code .impure) : Bool := match c with
  | .let d k => (match d.value, k with | .fap n .., .return r => n == self && r == d.fvarId | _, _ => false) || loops self k
  | .jp d k => loops self d.value || loops self k
  | .cases c => c.alts.any fun a => loops self a.getCode
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => loops self k
  | _ => false
def uses (c : Code .impure) (x : FVarId) : Bool := c.dependsOn (({} : FVarIdSet).insert x)
/-- What changes one place of a text, and what only looks at one and gives a number. -/
def changesText (n : Name) : Bool := [`String.Pos.set, `ByteArray.set!].contains n
def onlyLooks (n : Name) : Bool := [`String.utf8ByteSize, `String.length, `String.Pos.Raw.next, `ByteArray.size].contains n
/-- `x` is a text, and input `i` of this loop. If nobody but the loop can have it: the changes that may be made in its place. So it may only be looked at, changed once in a round,
handed to the next round as the same input, or given back at the end. `around`: what comes after this, by a jump. -/
partial def onlyOurs (self : Name) (i : Nat) (x : FVarId) (around : List (Code .impure)) (c : Code .impure) : CoreM (Option (List FVarId)) := do
  let has (l : Array (Arg .impure)) := l.any fun | .fvar f => f == x | _ => false
  match c with
  | .let d k =>
    if let .fap n l _ := d.value then if has l then
      if let .return r := k then if n == self && r == d.fvarId then
        return if l.size > i && (match l[i]! with | .fvar f => f == x | _ => false) && !has (l.eraseIdx! i) then some [] else none
      if changesText n && (match l[0]! with | .fvar f => f == x | _ => false) && !has (l.eraseIdx! 0) then
        if uses k x || around.any (uses · x) then return none
        return (← onlyOurs self i d.fvarId around k).map (d.fvarId :: ·)
      if !(← bottom n) || (cType d.type == "V" && !onlyLooks n) then return none
      return ← onlyOurs self i x around k
    if uses (.let d (.return d.fvarId)) x then return none
    onlyOurs self i x around k
  | .jp d k => let some a ← onlyOurs self i x around d.value | return none
               return (← onlyOurs self i x (d.value :: around) k).map (a ++ ·)
  | .jmp _ l => return if has l then none else some []
  | .cases c => let mut r := []
                if c.discr == x then return none
                for a in c.alts do let some l ← onlyOurs self i x around a.getCode | return none
                                   r := r ++ l
                return some r
  | .return _ | .unreach _ => return some []
  | .sset a _ _ y _ k _ | .uset a _ y k _ => if a == x || y == x then return none else onlyOurs self i x around k
  | .oset a _ y k _ => if a == x || has #[y] then return none else onlyOurs self i x around k
  | _ => return none
def ownTexts (d : Decl .impure) (c : Code .impure) : CoreM (List (FVarId × List FVarId)) := do
  if !loops d.name c then return []
  let mut r := []
  for p in d.params, i in [0:d.params.size] do if cType p.type == "V" then
    if let some (l@(_ :: _)) ← onlyOurs d.name i p.fvarId [] c then r := (p.fvarId, l) :: r
  return r

def writeOne (d : Decl .impure) (c : Code .impure) : W Unit := do
  modify fun (t : St) => { t with out := "", used := #[], at_ := 0, self := d.name, ps := d.params }
  let p ← protoOf d.toSignature
  if d.params.isEmpty then
    -- A value is worked out once, and stays.
    w s!"static {cType d.type} v{fnName d.name}(void) \{\n"; code c; w "}\n"
    w s!"{p} \{ static {cType d.type} v; static int is; if (!LOOK(is)) \{ void *o = stay(); if (!is) \{ v = v{fnName d.name}(); TELL(is, 1); } leave(o); } return v; }\n\n"
  else
    let own ← ownTexts d c; modify fun t => { t with mine := own.flatMap (·.2) }
    let copies ← own.mapM fun (p, _) => return s!"{← nm p} = ownText({← nm p}); "
    w s!"{p} \{ {if loops d.name c then "Chunk *m_ = here.now; " else ""}{String.join copies}start: ;\n"; code c; w "}\n\n"; modify fun t => { t with mine := [] }

/-- The functions that this calls or hands on. -/
partial def calls (c : Code .impure) (l : Array Name := #[]) : Array Name := match c with
  | .let d k => calls k (match d.value with | .fap n .. => l.push n | .pap n .. => l.push (unboxed n) | _ => l)
  | .jp d k => calls k (calls d.value l)
  | .cases c => c.alts.foldl (fun l a => calls a.getCode l) l
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => calls k l
  | _ => l
/-! An object that only some ways need is made on those ways. Lean makes it before they part, and may make another one out of the same things on one of them: then each thing in there would count as being in two places. -/
def mentions (l : Array (Arg .impure)) (x : FVarId) : Bool := l.any fun | .fvar f => f == x | _ => false
def usesHere (d : LetDecl .impure) (x : FVarId) : Bool := (Code.let d (.return d.fvarId)).dependsOn (({} : FVarIdSet).insert x)
/-- Whether all ways need it. `jps`: places where ways meet, from where on all do. -/
partial def always (x : FVarId) (jps : FVarIdSet) (c : Code .impure) : Bool := match c with
  | .let d k => usesHere d x || always x jps k
  | .jp d k => always x (if always x jps d.value then jps.insert d.fvarId else jps) k
  | .jmp f l => jps.contains f || mentions l x
  | .cases c => c.discr == x || c.alts.all fun a => always x jps a.getCode
  | .return f => f == x
  | .unreach _ => true
  | .sset y _ _ z _ k _ | .uset y _ z k _ => y == x || z == x || always x jps k
  | .oset y _ z k _ => y == x || mentions #[z] x || always x jps k
  | _ => true
/-- `made` puts it before some code. -/
partial def place (x : FVarId) (made : Code .impure → Code .impure) (c : Code .impure) : Code .impure :=
  if !uses c x then c else if always x {} c then made c else match c with
  | .let d k => if usesHere d x then made c else .let d (place x made k)
  | .jp d k => if uses d.value x then made c else .jp d (place x made k)
  | .cases k => if k.discr == x then made c else c.updateAlts! (k.alts.map fun a => a.updateCode (place x made a.getCode))
  | _ => made c
/-- What is written into the new object right after it was made. -/
partial def filled (x : FVarId) (made : Code .impure → Code .impure) (c : Code .impure) : (Code .impure → Code .impure) × Code .impure := match c with
  | .sset y i o z t k _ => if y == x then filled x (fun c => made (.sset y i o z t c)) k else (made, c)
  | .uset y i z k _ => if y == x then filled x (fun c => made (.uset y i z c)) k else (made, c)
  | .oset y i z k _ => if y == x then filled x (fun c => made (.oset y i z c)) k else (made, c)
  | _ => (made, c)
partial def sink (c : Code .impure) : Code .impure := match c with
  | .let d k =>
    let k := sink k
    match d.value with
    | .ctor i _ _ => if i.isRef then let (made, k) := filled d.fvarId (.let d) k; place d.fvarId made k else .let d k
    | _ => .let d k
  | .jp (.mk f n ps t v) k => .jp (.mk f n ps t (sink v)) (sink k)
  | .cases k => c.updateAlts! (k.alts.map fun a => a.updateCode (sink a.getCode))
  | .sset y i o z t k _ => .sset y i o z t (sink k)
  | .uset y i z k _ => .uset y i z (sink k)
  | .oset y i z k _ => .oset y i z (sink k)
  | c => c
/-- The same thing may now be made in two places, so each gets a name of its own. -/
def sunk (d : Decl .impure) : CoreM (Decl .impure) := do
  let .code c := d.value | return d
  CompilerM.run <| withPhase .impure <| ({ d with value := .code (sink c) } : Decl .impure).internalize

/-- All functions that these need, and what is at the bottom. -/
def gather (roots : List Name) : CoreM (Array (Decl .impure) × Array Name) := do
  let mut todo := roots; let mut seen : NameSet := {}; let mut decls : Array (Decl .impure) := #[]; let mut prims : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if ← bottom n then
      prims := prims.push n; continue
    let ds ← try impureOf n catch e => throwError "{n}: {e.toMessageData}"
    for d in ds do
      if d.name != n && seen.contains d.name then continue
      let d ← sunk d
      seen := seen.insert d.name; decls := decls.push d
      let .code c := d.value | prims := prims.push d.name; continue
      todo := (calls c).toList ++ todo
  return (decls, prims)
/-- What is at the bottom and not in the headers, so that there is no C for it. -/
def lacking (prims : Array Name) : CoreM (List Name) := do
  let env ← getEnv; let have_ := Std.HashSet.ofList known
  return prims.toList.filter fun n => let c := (getExternNameFor env `c n).getD ""
    !(have_.contains (simple n) || c.startsWith "tsunagi_" || c == "lean_io_mono_ms_now" || c == "lean_io_getenv" || n == `Tsunagi.Linux.Sys.arguments || Give.isCopy n)
def plainsOf (decls : Array (Decl .impure)) (prims : Array Name) : CoreM (Std.HashMap Name (Array Bool × Bool)) := do
  let mut m := {}
  for n in decls.map (·.name) ++ prims do m := m.insert n (← plainOf n)
  return m
/-- The same for a function at the bottom, whose types are those of Lean. -/
def cOf (e : Expr) : CoreM String := do return cType (← toImpureType (← toMonoType e))
/-- `worded`: these take and give words, so that what is written by hand can call them. `rest`: what comes after the functions. `own`: with changes in their place. -/
def writeAll (roots : List Name) (file : System.FilePath) (worded : List Name := []) (rest : Array String → (Name → Nat → String) → (Nat → Bool) → CoreM (Array String × String) := fun s _ _ => return (s, "")) (own : Bool := true) (cells : Give.Cells := []) (judge : Give.G → CoreM Unit := fun _ => pure ()) (threads : Nat := 1) (lacks : List Name → CoreM Unit := fun l => throwError "not in C: {l}") : CoreM Unit := do
  let (decls, prims) ← gather roots
  let l ← lacking prims; unless l.isEmpty do lacks l
  let mut st : St := {}; let mut bodies := ""; let mut protos := ""
  let t0 ← IO.monoMsNow
  let plain ← plainsOf decls prims
  let (g, n) := if own then Give.solve decls cells plain else ({}, 0)
  if own then
    IO.println s!"who owns what: {n} rounds, {(← IO.monoMsNow) - t0} ms. {g.inPlace} changes of arrays in place, {g.copying.length} copy, {(g.choices.toList.filter fun (_, c) => c matches .copies _).length} calls and {g.ends.size} ends of ways copy before"
    for (f, n) in g.copying do IO.println s!"  copies: {n} in {f}"
  judge g
  st := { st with choices := g.choices, ends := g.ends, also := g.also }
  for d in decls do
    let .code c := d.value | continue
    let (_, s) ← (writeOne d c).run st
    st := s; bodies := bodies ++ s.out
    let (p, s) ← (protoOf d.toSignature).run st
    st := s; protos := protos ++ p ++ ";\n"
  st := { st with papped := worded.foldl (·.insert ·) st.papped }
  -- What must be copied on its way into a cell, as others may have it too. And the same for what is in the cells at first.
  let mut into : Std.HashMap (Name × Nat) String := {}
  for (f, l) in cells do for ((_, c), j) in l.zipIdx do
    let out := ((g.info[f]?).getD {}).out
    let ps := ((g.cells[c]?).getD []).filter fun q => out.follow (Give.cellAt j ++ q) == .sh
    let (x, s) ← (fresh ps "").run st; st := s; into := into.insert (f, j) (x.takeWhile (· != '(')).toString
    if !ps.isEmpty then IO.println s!"  copies on the way into cell {c}: {f} {ps}"
  for (c, ps) in g.cells.toList do let (x, s) ← (fresh ps "").run st; st := s; into := into.insert (.anonymous, c) (x.takeWhile (· != '(')).toString
  let (all, rest) ← rest st.strings (fun n j => (into[(n, j)]?).getD "") (fun c => !((g.cells[c]?).getD []).isEmpty)
  st := { st with strings := all }
  let mut wraps := ""
  -- The calls to Linux, by their names in C. They get one input more, which says only what comes after what.
  for n in prims do
    let c := (getExternNameFor (← getEnv) `c n).getD ""
    let pure_ := c.startsWith "tsunagi_tls_" -- These take nothing more.
    let linux := pure_ || c.startsWith "tsunagi_linux_" || c == "lean_io_mono_ms_now" || c == "lean_io_getenv"
    unless linux || st.papped.contains n do continue
    let t ← CompilerM.run (toDecl n)
    let types ← t.params.toList.mapM fun p => cOf p.type; let out ← cOf (t.params.foldl (fun t _ => match t.headBeta with | .forallE _ _ b _ => b | t => t) t.type)
    let i := if pure_ then types.length else types.length - 1
    -- As a value: it takes what it gets out of its boxes.
    if st.papped.contains n then
      let un := types.zipIdx.map fun (t, k) => taken t s!"a[{k}]"
      wraps := wraps ++ s!"enum \{ ARITY_{fnName n} = {types.length} };\nstatic V w{fnName n}(const V *a) \{ return {give out s!"{simple n}({", ".intercalate un})"}; }\n"
    if linux then
      protos := protos ++ s!"INL V {simple n}({", ".intercalate (types.zipIdx.map fun (t, k) => s!"{t} x{k}")}) \{ return (V){c}({", ".intercalate ((types.take i).zipIdx.map fun (t, k) => if t == "V" then s!"O(x{k})" else s!"x{k}")}); }\n"
  for n in st.papped do
    let some d := decls.find? (·.name == n) | do
      continue -- One of those at the bottom. It has its own already.
    let wants := ((g.info[n]?).getD {}).want
    let mut un : List String := []
    for (p, i) in d.params.zipIdx do
      let x ← match cType p.type with
        | "V" => let (x, s) ← (fresh (wants.filterMap fun (j, q) => if i == j && !((cells.lookup n).getD []).any (·.1 == i) then some q else none) s!"a[{i}]").run st; st := s; pure x
        | "uint64_t" | "size_t" => pure s!"unbox64(a[{i}])" | t => pure s!"({t})(a[{i}] >> 1)"
      un := un ++ [x]
    let call := s!"{fnName n}({", ".intercalate un})"
    let r := give (cType d.type) call
    protos := protos ++ s!"enum \{ ARITY_{fnName n} = {d.params.size} };\nstatic V w{fnName n}(const V *a);\n"
    wraps := wraps ++ s!"static V w{fnName n}(const V *a) \{ return {r}; }\n"
  let mut strings := ""
  let mut copiers := ""; let mut k := 0
  while k < st.copiers.size do
    let ps := st.copiers[k]!
    if ps.contains [Give.deep] then copiers := s!"FNU V fresh{k}(V x) \{ return copiedDeep(x); }\n" ++ copiers
    else if ps.contains [] then copiers := s!"FNU V fresh{k}(V x) \{ return copied(x); }\n" ++ copiers
    else
      let mut body := ""
      for i in (ps.filterMap (·.head?)).eraseDups do
        let (x, s) ← (fresh (ps.filterMap fun | j :: q => if i == j then some q else none | _ => none) s!"o->f[{i}]").run st
        st := s; body := body ++ s!"if (o->n > {i}) o->f[{i}] = {x}; "
      copiers := s!"FNU V fresh{k}(V x) \{ if (x & 1 || ((Obj *)x)->tag >= TEXT) return x; Obj *o = again1(x); {body}return (V)o; }\n" ++ copiers
    k := k + 1
  copiers := String.join ((List.range k).map fun i => s!"static V fresh{i}(V x);\n") ++ copiers
  for (s, i) in st.strings.zipIdx do strings := strings ++ s!"static const Bytes s{i} = \{TEXT, 0, {s.utf8ByteSize}, (uint8_t *){cString s}, 0};\n"
  let env ← getEnv
  let tls := prims.any fun n => let c := (getExternNameFor env `c n).getD ""; c.startsWith "tsunagi_linux_tls_" || c.startsWith "tsunagi_tls_"
  IO.FS.writeFile file (s!"#ifndef THREADS\n#define THREADS {threads}\n#endif\n{if tls then "#define WITH_TLS\n" else ""}{if tls && env.contains `Tsunagi.tls.inside then "#define WITH_TLS_INSIDE\n" else ""}#include \"own.h\"\n" ++ strings ++ copiers ++ protos ++ wraps ++ bodies ++ rest)
  IO.println s!"{decls.size} functions, {prims.size} at the bottom"
  for n in prims.qsort Name.lt do
    if n.isInternal then continue
    let d ← CompilerM.run (toDecl n)
    IO.println s!"{simple n} : {← d.params.toList.mapM fun p => do return toString (← Meta.MetaM.run' (Meta.ppExpr p.type))} -> {← Meta.MetaM.run' (Meta.ppExpr d.type)}"
end Tsunagi.Boost.Write
