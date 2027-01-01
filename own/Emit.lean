import Lean
import Give
open Lean Compiler LCNF
namespace Own.Write
/-! Writes C for functions of Lean, and nothing in it counts who uses what. -/
def skipped : List Name := [`resetReuse, `inferBorrow, `explicitRc, `expandResetReuse, `coalesceRc, `saveImpure, `saveMono, `inferVisibility, `detectSimpleGround, `toposortPass, `toposort]
instance : Inhabited ((pu : Purity) × Array (Decl pu)) := ⟨⟨.pure, #[]⟩⟩
instance : Inhabited (CompilerM ((pu : Purity) × Array (Decl pu))) := ⟨throwError "no such phase"⟩
def runPasses (passes : Array Pass) (inP : Purity) (ds : Array (Decl inP)) : CompilerM ((pu : Purity) × Array (Decl pu)) := do
  let mut state : (pu : Purity) × Array (Decl pu) := ⟨inP, ds⟩
  for pass in passes do
    if skipped.contains pass.name then continue
    state ← withPhase pass.phase do
      state.fst.withAssertPurity pass.phase.toPurity fun h => do return ⟨_, ← pass.run (h ▸ state.snd)⟩
  return state
def impureOf (n : Name) : CoreM (Array (Decl .impure)) := do
  let m ← getPassManager
  CompilerM.run do
    let ⟨p, ds⟩ ← match ← getMonoDecl? n with
      | some d => runPasses (m.monoPassesNoLambda.filter fun p => p.name == `toImpure || p.name == `extractClosed) .pure #[← d.internalize]
      | none => runPasses (m.basePasses ++ m.monoPasses ++ m.monoPassesNoLambda) .pure (markRecDecls #[← toDecl n])
    let ⟨p, ds⟩ ← withPhase .impure <| runPasses m.impurePasses p ds
    match p, ds with | .impure, ds => return ds | _, _ => throwError "still pure"

/-- What `own.h` has itself. -/
def bottom (n : Name) : CoreM Bool := return isExtern (← getEnv) n || [``Nat.reprFast, ``Nat.repr].contains n || Give.isCopy n

def cType (e : Expr) : String := match e with
  | ImpureType.uint8 => "uint8_t" | ImpureType.uint16 => "uint16_t" | ImpureType.uint32 => "uint32_t" | ImpureType.uint64 => "uint64_t"
  | ImpureType.usize => "size_t" | ImpureType.float => "double" | ImpureType.float32 => "float" | _ => "V"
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
  ends : Std.HashMap (Name × Nat) (List (Nat × Give.Path)) := {}
  at_ : Nat := 0
  /-- The ways in which something is copied. -/
  copiers : Array (List Give.Path) := #[]
  ps : Array (Param .impure) := #[]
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
  let ps := ps.eraseDups.mergeSort (toString · ≤ toString ·)
  let k ← match (← get).copiers.idxOf? ps with
    | some k => pure k
    | none => let k := (← get).copiers.size; modify fun t => { t with copiers := t.copiers.push ps }; pure k
  return s!"fresh{k}({x})"
/-- The inputs of a call, with what must be copied before. -/
def given (d : LetDecl .impure) (l : Array (Arg .impure)) : W (List String) := do
  let c := match (← get).choices[d.fvarId]? with | some (.copies c) => c | _ => []
  l.toList.zipIdx.mapM fun (a, i) => do fresh (c.filterMap fun (j, p) => if i == j then some p else none) (← arg a)
def value (d : LetDecl .impure) : W String := do match d.value with
  | .lit l => match l with
    | .nat n => if n < 2^62 then return s!"N({n}ull)" else throwError "a number too large"
    | .str s => str s
    | .uint8 n => return toString n | .uint16 n => return toString n | .uint32 n => return s!"{n}u" | .uint64 n | .usize n => return s!"{n}ull"
  | .erased => return "E"
  | .fvar f #[] => nm f
  | .fvar f l => return s!"app({← nm f}, {l.size}, (V[])\{{← args l}})"
  | .ctor i l _ =>
    if i.isRef then return s!"ctor({i.cidx}, {i.size}, {8 * i.usize + i.ssize}, (V[])\{{← some0 l}})"
    else if cType d.type == "V" then return s!"N({i.cidx})" else return toString i.cidx
  | .oproj i x _ => return s!"FIELD({← nm x}, {i})"
  | .uproj i x _ => return s!"FIELD({← nm x}, {i})"
  | .sproj n o x _ => return s!"SCALAR({cType d.type}, {← nm x}, {n}, {o})"
  | .fap n l _ =>
    modify fun t => { t with used := t.used.push n }
    if l.isEmpty && !(← bottom n) then return s!"{fnName n}()"
    if let some .inPlace := (← get).choices[d.fvarId]? then return s!"{simple n}_own({← args l})"
    return s!"{if ← bottom n then simple n else fnName n}({", ".intercalate (← given d l)})"
  | .pap n l _ =>
    let n := unboxed n
    modify fun t => { t with used := t.used.push n, papped := t.papped.insert n }
    return s!"pap(w{fnName n}, ARITY_{fnName n}, {l.size}, (V[])\{{← some0 l}})"
  | .box t x _ => match cType t with
    | "V" => nm x | "uint64_t" | "size_t" => return s!"box64({← nm x})" | "double" | "float" => throwError "floats" | _ => return s!"N({← nm x})"
  | .unbox x _ => match cType d.type with | "V" => nm x | "uint64_t" | "size_t" => return s!"unbox64({← nm x})" | _ => return s!"(({cType d.type})({← nm x} >> 1))"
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

def writeOne (d : Decl .impure) (c : Code .impure) : W Unit := do
  modify fun (t : St) => { t with out := "", used := #[], at_ := 0, self := d.name, ps := d.params }
  let p ← protoOf d.toSignature
  if d.params.isEmpty then
    -- A value is worked out once, and stays.
    w s!"static {cType d.type} v{fnName d.name}(void) \{\n"; code c; w "}\n"
    w s!"{p} \{ static {cType d.type} v; static int is; if (!is) \{ void *o = stay(); v = v{fnName d.name}(); leave(o); is = 1; } return v; }\n\n"
  else w s!"{p} \{ start: ;\n"; code c; w "}\n\n"

/-- The functions that this calls or hands on. -/
partial def calls (c : Code .impure) (l : Array Name := #[]) : Array Name := match c with
  | .let d k => calls k (match d.value with | .fap n .. => l.push n | .pap n .. => l.push (unboxed n) | _ => l)
  | .jp d k => calls k (calls d.value l)
  | .cases c => c.alts.foldl (fun l a => calls a.getCode l) l
  | .sset (k := k) .. | .uset (k := k) .. | .oset (k := k) .. => calls k l
  | _ => l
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
      seen := seen.insert d.name; decls := decls.push d
      let .code c := d.value | prims := prims.push d.name; continue
      todo := (calls c).toList ++ todo
  return (decls, prims)
/-- `worded`: these take and give words, so that what is written by hand can call them. `rest`: what comes after the functions. `own`: with changes in their place. -/
def writeAll (roots : List Name) (file : System.FilePath) (worded : List Name := []) (rest : Array String → (Name → Nat → String) → (Nat → Bool) → CoreM (Array String × String) := fun s _ _ => return (s, "")) (own : Bool := true) (cells : Give.Cells := []) (judge : Give.G → CoreM Unit := fun _ => pure ()) : CoreM Unit := do
  let (decls, prims) ← gather roots
  let mut st : St := {}; let mut bodies := ""; let mut protos := ""
  let t0 ← IO.monoMsNow
  let (g, n) := if own then Give.solve decls cells else ({}, 0)
  if own then
    IO.println s!"who owns what: {n} rounds, {(← IO.monoMsNow) - t0} ms. {g.inPlace} changes of arrays in place, {g.copying.length} copy, {(g.choices.toList.filter fun (_, c) => c matches .copies _).length} calls and {g.ends.size} ends of ways copy before"
    for (f, n) in g.copying do IO.println s!"  copies: {n} in {f}"
  judge g
  st := { st with choices := g.choices, ends := g.ends }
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
  for n in st.papped do
    let some d := decls.find? (·.name == n) | do
      -- One of those at the bottom.
      wraps := wraps ++ s!"PRIM_{simple n}\n"; continue
    let wants := ((g.info[n]?).getD {}).want
    let mut un : List String := []
    for (p, i) in d.params.zipIdx do
      let x ← match cType p.type with
        | "V" => let (x, s) ← (fresh (wants.filterMap fun (j, q) => if i == j && !((cells.lookup n).getD []).any (·.1 == i) then some q else none) s!"a[{i}]").run st; st := s; pure x
        | "uint64_t" | "size_t" => pure s!"unbox64(a[{i}])" | t => pure s!"({t})(a[{i}] >> 1)"
      un := un ++ [x]
    let call := s!"{fnName n}({", ".intercalate un})"
    let r := match cType d.type with | "V" => call | "uint64_t" | "size_t" => s!"box64({call})" | _ => s!"N({call})"
    protos := protos ++ s!"enum \{ ARITY_{fnName n} = {d.params.size} };\nstatic V w{fnName n}(const V *a);\n"
    wraps := wraps ++ s!"static V w{fnName n}(const V *a) \{ return {r}; }\n"
  let mut strings := ""
  let mut copiers := ""; let mut k := 0
  while k < st.copiers.size do
    let ps := st.copiers[k]!
    if ps.contains [] then copiers := s!"FNU V fresh{k}(V x) \{ return copied(x); }\n" ++ copiers
    else
      let mut body := ""
      for i in (ps.filterMap (·.head?)).eraseDups do
        let (x, s) ← (fresh (ps.filterMap fun | j :: q => if i == j then some q else none | _ => none) s!"o->f[{i}]").run st
        st := s; body := body ++ s!"if (o->n > {i}) o->f[{i}] = {x}; "
      copiers := s!"FNU V fresh{k}(V x) \{ if (x & 1 || ((Obj *)x)->tag >= TEXT) return x; Obj *o = again1(x); {body}return (V)o; }\n" ++ copiers
    k := k + 1
  copiers := String.join ((List.range k).map fun i => s!"static V fresh{i}(V x);\n") ++ copiers
  for (s, i) in st.strings.zipIdx do strings := strings ++ s!"static const Bytes s{i} = \{TEXT, 0, {s.utf8ByteSize}, (uint8_t *){cString s}, 0};\n"
  IO.FS.writeFile file ("#include \"own.h\"\n" ++ strings ++ copiers ++ protos ++ wraps ++ bodies ++ rest)
  IO.println s!"{decls.size} functions, {prims.size} at the bottom"
  for n in prims.qsort Name.lt do
    if n.isInternal then continue
    let d ← CompilerM.run (toDecl n)
    IO.println s!"{simple n} : {← d.params.toList.mapM fun p => do return toString (← Meta.MetaM.run' (Meta.ppExpr p.type))} -> {← Meta.MetaM.run' (Meta.ppExpr d.type)}"
end Own.Write
