module
public import Tsunagi.Check.Text
public import Std.Data.HashMap
/-! Finds what there is at each node, and says what is wrong. Nobody has to trust this: `Tsunagi/Check/Typed.lean`
builds the typed program from what is found here, or fails. -/

@[expose] public section
namespace Tsunagi.Core

abbrev Sigs := List (String × Sig)

/-- Whether an operation has all these names. If one name stands for more than one operation, this says which is meant. -/
def Sig.knows (s : Sig) (args : List (String × Arg)) : Bool :=
  args.all fun (x, _) => s.needs.any (·.1 == x) || s.outs.any (·.2.any (·.1 == x))

/-- Says what an operation makes of a context, or why it does not fit. -/
def Sig.apply (s : Sig) (show_ : Ty → String) (args : List (String × Arg)) (Γ : Ctx) :
    Except String (Ctx × List (String × Ctx)) := do
  for (x, _) in args do
    unless s.knows [(x, .nat 0)] do
      throw s!"has no '{x}'. It needs [{", ".intercalate (s.needs.map (·.1))}]"
  let mut rest := Γ
  for (a, t) in s.needs do
    match (args.lookup a).getD (.var a) with
    | .var x => match rest.lookup x, t with
      | none, _ => throw s!"needs {a}: {show_ t}, but there is no '{x}'"
      | some (.res r), .res r' =>
        unless r.le r' do throw s!"needs {a}: {show_ t}, but '{x}' is {show_ (.res r)}"
        rest := rest.eraseP (·.1 == x)
      | some (.later i), .later j =>
        unless i == j do throw s!"needs {a}: {show_ t}, but '{x}' is {show_ (.later i)}"
        rest := rest.eraseP (·.1 == x)
      | some (.duty i v), t' =>
        unless .duty i v == t' do throw s!"needs {a}: {show_ t}, but '{x}' is {show_ (.duty i v)}"
        rest := rest.eraseP (·.1 == x)
      | some t', _ => unless t' == t do throw s!"needs {a}: {show_ t}, but '{x}' is {show_ t'}"
    | .nat n => unless t == .val .nat do throw s!"needs {a}: {show_ t}, but {n} is a number"
    | .text q => match t with
      | .val .text | .val .bytes => pure ()
      | .val .path => unless safe q.toUTF8.data.toList do throw s!"'{q}' is no file name that clients may have. For other places there is `placeOf`"
      | .val .ownFile => unless isOwnFile q do throw s!"'{q}' is no name for an own file. Such a name begins with a dot, like .data"
      | .val .place => throw s!"needs {a}: {show_ t}. `placeOf` makes one of {quote q}"
      | _ => throw s!"needs {a}: {show_ t}, but {quote q} is a text"
  let name (x : String) := match args.lookup x with | some (.var y) => y | _ => x
  let outs ← s.outs.mapM fun (o, Δ) => do
    let Δ := Δ.rename name
    for (x, _) in Δ do
      if (Δ.filter (·.1 == x)).length > 1 then throw s!"gives two things with the name '{x}'"
      if ((rest.lookup x).map (·.isOpen)).getD false then throw s!"gives a new '{x}', but the old one is still open"
    return (o, Δ ++ rest.filter fun (x, _) => !Δ.any (·.1 == x))
  return (rest, outs)

def Res.join (a b : Res) : Option Res :=
  if a.le b then some b else if b.le a then some a
  else if a.le .handle && b.le .handle then some .handle else none

/-- What there is for sure if one comes with `Γ` or with `Δ`. -/
def Ctx.meet (show_ : Ty → String) (Γ Δ : Ctx) : Except String Ctx := do
  for (x, t) in Δ do if t.isOpen then if (Γ.lookup x).isNone then throw s!"'{x}' ({show_ t}) is open only on one of the ways to it"
  Γ.filterMapM fun (x, t) => match t, Δ.lookup x with
    | .res r, some (.res r') => match r.join r' with
      | some j => return some (x, .res j)
      | none => throw s!"'{x}' is {show_ t} on one way to it and {show_ (.res r')} on another"
    | .res _, _ => throw s!"'{x}' ({show_ t}) is open only on one of the ways to it"
    | .later _, t' | .duty .., t' => if some t == t' then return some (x, t) else throw s!"'{x}' ({show_ t}) is there only on one of the ways to it"
    | .val _, t' => return if some t == t' then some (x, t) else none

def isOpen (x : String × Ty) : Bool := x.2.isOpen
/-- Whether something open can come back from this part. Then somebody has to take it. -/
def comesOpen (sigs : Sigs) (part : String) : Bool := ((sigs.lookup part).map (·.outs.any (·.2.any isOpen))).getD false
/-- What one can do with an outcome that nobody has waited for. -/
def hint (sigs : Sigs) (show_ : Ty → String) : Ty → String
  | t@(.later _) => let part := ((show_ t).dropEnd ".future".length).toString
    s!". Take `{part}.await`{if comesOpen sigs part then "" else s!", or `{part}.forget` if you do not need it"}"
  | _ => ""

structure Inferred where
  /-- What there is at each node that can be reached. -/
  ctxs : Std.HashMap String Ctx := ∅
  problems : List String := []

/-- These concern the whole task, so a part that returns cannot do them. Neither can it call a part that
never returns. -/
def wholeTask (sigs : Sigs) (op : String) : Bool :=
  acts.any (fun (n, ⟨_, a⟩) => n == op && a.forks) || (op != "exit" && ((sigs.lookup op).map (·.outs.isEmpty)).getD false)

/-- What the outcomes of a node lead to. -/
def RawNode.apply (n : RawNode) (sigs : Sigs) (show_ : Ty → String) (Γ : Ctx) :
    Except String (List (String × Ctx)) := do
  let mine := (sigs.filter (·.1 == n.op)).map (·.2)
  if mine.isEmpty then throw s!"there is no operation '{n.op}'"
  let part := (n.op.dropEnd ".spawn".length).toString
  if n.op.endsWith ".spawn" && comesOpen sigs part then
    throw s!"'{part}' can give something open, and with '{n.op}' nobody would get it. {if sigs.any (·.1 == part ++ ".begin") then s!"Take '{part}.begin' and '{part}.await'" else s!"Close it in '{part}'"}"
  let part := (n.op.dropEnd ".forget".length).toString
  if n.op.endsWith ".forget" && comesOpen sigs part && sigs.any (·.1 == part ++ ".begin") then
    throw s!"'{part}' can give something open, so nobody may forget it. Take '{part}.await'"
  let mut first : Option (String × Sig) := none
  let mut fits := []
  for s in mine do
    match s.apply show_ n.args Γ with
    | .ok (rest, outs) => fits := (s, rest, outs) :: fits
    -- What takes the names that are there is more likely meant.
    | .error e => if first.isNone || (!e.startsWith "has no" && ((first.map (·.1)).getD "").startsWith "has no") then first := some (e, s)
  match fits.reverse with
  | [(s, rest, outs)] =>
    if s.outs.isEmpty || wholeTask sigs n.op then if rest.any isOpen then
      throw s!"'{n.op}' would leave open: {", ".intercalate ((rest.filter isOpen).map (·.1))}{((rest.filter isOpen).head?.map (hint sigs show_ ·.2)).getD ""}"
    return outs
  | (s, _) :: (t, _) :: _ =>
    let names (s : Sig) := ", ".intercalate (s.needs.map (·.1))
    let only (s t : Sig) := ((s.needs.map (·.1)).filter fun x => !t.needs.any (·.1 == x)).headD "x"
    throw s!"'{n.op}' can take [{names s}] or [{names t}], and both are there. Say which: {only s t}=NAME or {only t s}=NAME"
  | [] => pure ()
  let some (e, s) := first | throw s!"'{n.op}' "
  -- If nobody said which form is meant, the one that is asked for may be the wrong one. So the others are named too.
  let own (s t : Sig) := s.needs.filter fun (x, _) => !t.needs.any (·.1 == x)
  let others := (mine.filter (· != s)).filterMap fun t =>
    if (own s t).any fun (x, _) => (n.args.lookup x).isNone && e.startsWith s!"needs {x}:" then (own t s).head? else none
  throw s!"'{n.op}' {e}{if others.isEmpty then "" else s!". In its place it can take {" or ".intercalate (others.map fun (x, t) => s!"{show_ t}, with {x}=NAME")}"}"

def RawBody.infer (b : RawBody) (sigs : Sigs) (show_ : Ty → String) : Inferred := Id.run do
  let label := if b.name == "main" then "" else s!"part {b.name}: "
  let nodes := Std.HashMap.ofList (b.nodes.map fun n => (n.name, n))
  let mut problems : List String := []
  if nodes.size != b.nodes.length then problems := [s!"{label}two nodes have the same name"]
  for n in b.nodes do unless isName n.name do problems := s!"{label}'{n.name}' is not a name" :: problems
  let mut ctxs : Std.HashMap String Ctx := ∅
  let mut todo := [(b.entry, "the entry", b.needs)]
  -- Each step makes a context smaller or an open thing less certain, so this ends.
  let mut fuel := 200 * (b.nodes.length + 10)
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let (target, from_, Γ) :: rest := todo | break
    todo := rest
    if target.startsWith "exit." then
      match b.outs.lookup (target.drop 5).toString with
      | none => problems := s!"{label}{from_} goes to '{target}', but the part has no such exit" :: problems
      | some Δ =>
        for (x, t) in Δ do
          let good := match t, Γ.lookup x with
            | .res r', some (.res r) => r.le r'
            | t, t' => some t == t'
          unless good do
            problems := s!"{label}{from_} goes to {target}, which promises {x}: {show_ t}, but there {match Γ.lookup x with | some t => s!"'{x}' is {show_ t}" | none => s!"is no '{x}'"}" :: problems
        for (x, t) in Γ do if isOpen (x, t) && (Δ.lookup x).isNone then
          problems := s!"{label}{from_} goes to {target} and leaves '{x}' ({show_ t}) open{hint sigs show_ t}" :: problems
      continue
    let some n := nodes[target]?
      | problems := s!"{label}{from_} goes to '{target}', which does not exist" :: problems; continue
    let old := ctxs[target]?
    match old with
    | some old => match old.meet show_ Γ with
      | .error e => problems := s!"{label}{from_} goes to {target}, but {e}" :: problems; continue
      | .ok new => if new == old then continue else ctxs := ctxs.insert target new
    | none => ctxs := ctxs.insert target Γ
    if wholeTask sigs n.op && !b.outs.isEmpty then
      problems := s!"{label}{n.name}: a part with exits cannot use '{n.op}', since its caller may hold open things. If nothing comes after this part, let it say `-> never`" :: problems
    match n.apply sigs show_ (ctxs.getD target []) with
    | .error e => problems := s!"{label}{n.name}: {e}" :: problems
    | .ok outs =>
      for (o, Δ) in outs do match n.next.lookup o with
        | some t => todo := (t, s!"{n.name}.{o}", Δ) :: todo
        | none => problems := s!"{label}{n.name}: missing outcome '{o}'" :: problems
      for (o, _) in n.next do unless outs.any (·.1 == o) do
        problems := s!"{label}{n.name}: '{n.op}' has no outcome '{o}', only {", ".intercalate (outs.map (·.1))}" :: problems
  if fuel == 0 then problems := s!"{label}no end was found" :: problems
  for n in b.nodes do if (ctxs[n.name]?).isNone && problems.isEmpty then
    problems := s!"{label}{n.name} cannot be reached" :: problems
  return ⟨ctxs, problems.reverse.eraseDups⟩

end Tsunagi.Core
