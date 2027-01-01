module
public import Std.Data.HashSet
public import Tsunagi.Check.Infer
/-! Builds the typed program. What comes out here is right by its type, whatever `Tsunagi/Check/Infer.lean` did. -/

@[expose] public section
namespace Tsunagi.Core

variable {T : Types}
abbrev Try := Except String

def getIn : (Γ : Ctx) → (x : String) → (t : Ty) → Try (Sigma (Get Γ x t))
  | [], x, _ => throw s!"there is no '{x}'"
  | (y, s) :: Γ, x, t =>
    if h : y = x then match s, t with
      | .val v, .val w => if h' : v = w then return ⟨(y, .val v) :: Γ, by subst h h'; exact .val⟩ else throw s!"'{x}' has another type"
      | .res r, .res r' => if le : r.le r' = true then return ⟨Γ, by subst h; exact .res le⟩ else throw s!"'{x}' has another type"
      | .duty i v, .duty j w => if h' : i = j ∧ v = w then return ⟨Γ, by obtain ⟨rfl, rfl⟩ := h'; subst h; exact .duty⟩ else throw s!"'{x}' has another type"
      | _, _ => throw s!"'{x}' has another type"
    else do let ⟨_, g⟩ ← getIn Γ x t; return ⟨_, .skip h g⟩

def litIn : (v : Val) → Arg → Try v.Lit
  | .nat, .nat n => return n
  | .text, .text s => return s
  | .bytes, .text s => return s.toUTF8
  | .path, .text s => if h : safe s.toUTF8.data.toList = true then return ⟨s.toUTF8, h⟩ else throw "no file name"
  | .ownFile, .text s => if h : isOwnFile s = true then return ⟨s, h⟩ else throw "no own file"
  | _, _ => throw "a value of another type"

def takeIn (args : List (String × Arg)) : (Γ needs : Ctx) → Try (Sigma (Take Γ needs))
  | Γ, [] => return ⟨Γ, .done⟩
  | Γ, (a, t) :: needs => match (args.lookup a).getD (.var a), t with
    | .var x, t => do
      let ⟨_, g⟩ ← getIn Γ x t
      let ⟨_, more⟩ ← takeIn args _ needs
      return ⟨_, .var x g more⟩
    | l, .val v => do
      let l ← litIn v l
      let ⟨_, more⟩ ← takeIn args _ needs
      return ⟨_, .lit l more⟩
    | _, _ => throw s!"'{a}' cannot be a value"

/-- What needs no change is not taken apart. -/
def Fits.kept {x : String} {t : Ty} : {Γ needs : Ctx} → Fits Γ needs → Fits ((x, t) :: Γ) ((x, t) :: needs)
  | _, _, .same => .same
  | _, _, f => .keep f

/-- The nearest one with a name counts. So of two with the same name, the second is never kept. -/
def fitsIn (Γ needs : Ctx) : Try (Fits Γ needs) :=
  match Γ, needs with
  | [], [] => return .same
  | Γ, [] => if h : Γ.noRes = true then return .done h else throw "something is left open"
  | [], (x, _) :: _ => throw s!"there is no '{x}'"
  | (y, .val v) :: Γ, (x, t) :: needs =>
    if h : y = x ∧ .val v = t ∧ needs.all (·.1 != x) then return h.1 ▸ h.2.1 ▸ Fits.kept (← fitsIn Γ needs)
    else if y != x && needs.all (·.1 != y) then return .drop (← fitsIn Γ ((x, t) :: needs))
    else do let ⟨_, g⟩ ← getIn ((y, .val v) :: Γ) x t; return .more g (← fitsIn _ needs)
  | (y, s) :: Γ, (x, t) :: needs =>
    if h : y = x ∧ s = t ∧ needs.all (·.1 != x) then return h.1 ▸ h.2.1 ▸ Fits.kept (← fitsIn Γ needs)
    else do let ⟨_, g⟩ ← getIn ((y, s) :: Γ) x t; return .more g (← fitsIn _ needs)
termination_by (needs.length, Γ.length)

def slotIn : (all : Ctx) → (x : String) → (t : Ty) → Try (Slot all t)
  | [], x, _ => throw s!"there is no cell '{x}'"
  | (y, s) :: all, x, t =>
    if y = x then if h : s = t then return (by subst h; exact .here) else throw s!"the cell '{x}' has another type"
    else return .skip (← slotIn all x t)
def slotsIn (all : Ctx) : (Γ : Ctx) → Try (Slots all Γ)
  | [] => return .done
  | (x, t) :: Γ => do let s ← slotIn all x t; return .more s (← slotsIn s.rest Γ)

/-- Computes a function on `Fin n` once for all. -/
def tabulate {β : Fin n → Type} (f : (i : Fin n) → Try (β i)) : Try (Table β) := do
  let rec go (k : Nat) (a : Array (Sigma β)) (size : a.size = k) (le : k ≤ n)
      (right : ∀ i (h : i < a.size), ((a[i]'h).1 : Nat) = i) :
      Try { a : Array (Sigma β) // a.size = n ∧ ∀ i (h : i < a.size), ((a[i]'h).1 : Nat) = i } :=
    if h : k = n then return ⟨a, size.trans h, right⟩ else do
      let b ← f ⟨k, by omega⟩
      go (k + 1) (a.push ⟨⟨k, by omega⟩, b⟩) (by simp [size]) (by omega) (by
        intro i h
        rw [Array.getElem_push]
        split
        · exact right i _
        · simp at h ⊢; omega)
  termination_by n - k
  let ⟨a, size, right⟩ ← go 0 (Array.mkEmpty n) rfl (Nat.zero_le _) (by simp)
  return ⟨a, size, right⟩

/-- Everything that has a name in a program. -/
structure Named (T : Types) where
  fns : List (String × Fn T)
  whens : List (String × When T)
  cells : Ctx
  index : Std.HashMap String Nat
  /-- The parts that another thread does. -/
  apart : List String
  states : List String
  duties : List String
  queues : List String

def opsIn (named : Named T) (W : World T) (cells : W.cells = named.cells) (home name : String) :
    Try (List (Sigma (Op W home))) := do
  let mut found := (acts.filter (·.1 == name)).map fun (_, ⟨s, a⟩) => (⟨s, .act a⟩ : Sigma (Op W home))
  if let some f := named.fns.lookup name then
    found := ⟨_, .fn f (cells ▸ (← slotsIn named.cells f.cells))⟩ :: found
  if let some f := named.whens.lookup name then
    found := ⟨_, .when_ f (cells ▸ (← slotsIn named.cells f.cells))⟩ :: found
  if name.endsWith ".orRead" then if let some f := named.whens.lookup (name.dropEnd ".orRead".length).toString then
    let slots : Slots W.cells f.cells := cells ▸ (← slotsIn named.cells f.cells)
    let all : List Res := Thing.names.map (fun (_, t) => .base t) ++ W.states.zipIdx.map fun (s, i) => s.res i
    found := (all.filterMap fun r => if can : r.waits W.bases = true then some ⟨_, .whenRead f slots r can⟩ else none) ++ found
  if let some i := named.index[name]? then
    if h : i < W.sigs.size then
      -- What never comes back is not asked of another thread. Called like this, it goes on where it is.
      if named.apart.contains name && !W.sigs[i].outs.isEmpty then
        if ok : W.sigs[i].goes W.bases = true ∧ W.sigs[i].outs.isEmpty = false then found := ⟨_, .apart ⟨i, h⟩ ok.1 ok.2⟩ :: found
        else throw s!"'{name}' cannot be done by another thread"
      else found := ⟨_, .call ⟨i, h⟩⟩ :: found
  let part := (name.dropEnd ".spawn".length).toString
  if name.endsWith ".spawn" then if let some i := named.index[part]? then
    if h : i < W.sigs.size then if plain : W.sigs[(⟨i, h⟩ : Fin _)].outs.all (·.2.noRes) = true then found := ⟨_, .spawn ⟨i, h⟩ plain⟩ :: found
  for h : i in List.range W.queues.length do
    let q : Fin W.queues.length := ⟨i, by simpa using h⟩
    let queue := named.queues.getD i ""
    if name.startsWith (queue ++ ".") then
      let word := (name.drop (queue.length + 1)).toString
      if word == "open" then found := ⟨_, .openBox q⟩ :: found
      if word == "close" then found := ⟨_, .closeBox q⟩ :: found
      if word == "send" then if lies : W.queues[q].of.lies W.bases = true then found := ⟨_, .post q lies⟩ :: found
      if word == "receive" then found := ⟨_, .receive q⟩ :: found
      if word == "receiveBy" then found := ⟨_, .receiveBy q⟩ :: found
  for h : i in List.range W.states.length do
    have h : i < W.states.length := by simpa using h
    if mine : W.states[(⟨i, h⟩ : Fin _)].home = home then
      let state := named.states.getD i ""
      if name == state ++ ".make" then found := ⟨_, .make ⟨i, h⟩ mine⟩ :: found
      if name == state ++ ".open" then found := ⟨_, .open_ ⟨i, h⟩ mine⟩ :: found
  for h : i in List.range W.duties.length do
    have h : i < W.duties.length := by simpa using h
    if mine : W.duties[(⟨i, h⟩ : Fin _)].home = home then
      let duty := named.duties.getD i ""
      if name == duty ++ ".make" then found := ⟨_, .owe ⟨i, h⟩ mine⟩ :: found
      if name == duty ++ ".open" then found := ⟨_, .settle ⟨i, h⟩ mine⟩ :: found
  return found

def firstOf {α β} (f : α → Try β) : List α → Try β
  | [] => throw "no operation fits"
  | [a] => f a
  | a :: rest => match f a with | .ok b => return b | .error _ => firstOf f rest

def edgeIn (index : Std.HashMap String Nat) (ctxs : Array Ctx) (outs : List (String × Ctx)) (Γ : Ctx)
    (target : String) : Try (Edge ctxs outs Γ) := do
  if target.startsWith "exit." then
    let e := outs.findIdx (·.1 == (target.drop 5).toString)
    if h : e < outs.length then return ⟨.exit ⟨e, h⟩, ← fitsIn _ _⟩
    throw s!"there is no exit '{target}'"
  let some i := index[target]? | throw s!"there is no node '{target}'"
  if h : i < ctxs.size then return ⟨.node ⟨i, h⟩, ← fitsIn _ _⟩
  throw s!"there is no node '{target}'"

def blockIn (named : Named T) (W : World T) (cells : W.cells = named.cells) (home : String) (index : Std.HashMap String Nat)
    (ctxs : Array Ctx) (outs : List (String × Ctx)) (Γ : Ctx) (n : RawNode) : Try (Block W home ctxs outs Γ) := do
  let name (x : String) := match n.args.lookup x with | some (.var y) => y | _ => x
  firstOf (fun ⟨sig, op⟩ => do
    unless sig.knows n.args do throw "it has other names"
    let ⟨rest, take⟩ ← takeIn n.args Γ sig.needs
    let next ← tabulate fun i => do
      let some t := n.next.lookup (sig.outs.get i).1 | throw s!"missing outcome '{(sig.outs.get i).1}'"
      return (← edgeIn index ctxs outs _ t).way take _ name
    if closed : (sig.outs.isEmpty || op.forks) = true → rest.noRes = true then
      if whole : op.wholeTask = true → outs.isEmpty = true then
        return { op, take, name, next, closed, whole, needs := take.needsPlan, left := take.leftPlan }
    throw "something is left open") (← opsIn named W cells home n.op)

def bodyIn (named : Named T) (W : World T) (cells : W.cells = named.cells) (b : RawBody) (found : Inferred)
    (home : String) (s : Sig) : Try (Body W home s) := do
  let ctxs := (b.nodes.map fun n => found.ctxs.getD n.name []).toArray
  let index := Std.HashMap.ofList (b.nodes.map (·.name)).zipIdx
  let nodes := b.nodes.toArray
  let block ← tabulate (β := fun i => Block W home ctxs s.outs ctxs[i]) fun i => do
    let n := nodes[i.val]?.getD default
    (blockIn named W cells home index ctxs s.outs ctxs[i] n).mapError fun e => s!"{b.name}, {n.name}: {e}"
  let entry ← edgeIn index ctxs s.outs s.needs b.entry
  return { ctxs, block, entry, start := entry.fits.plan }

def RawBody.sig (b : RawBody) : Sig := ⟨b.needs, b.outs⟩

/-- The library that a name belongs to. -/
def homeOf (name : String) : String := ".".intercalate (name.splitOn ".").dropLast

def RawState.state (s : RawState) : Option State :=
  if h : s.base.isOwn = false then some ⟨homeOf s.name, s.base, s.field, h⟩ else none
def RawDuty.duty (d : RawDuty) : Owed := ⟨homeOf d.name, d.field⟩
def RawQueue.queue (l : RawQueue) : Queue := ⟨l.of, l.most⟩
/-- How a state is made and opened, as operations with their library. -/
def RawProg.stateOps (p : RawProg) : List (String × String × Sig) :=
  (p.names.states.zipIdx.flatMap fun (s, i) => match s.state with
    | some t => [(s.name ++ ".make", t.home, t.making i), (s.name ++ ".open", t.home, t.opening i)]
    | none => [])
  ++ (p.names.duties.zipIdx.flatMap fun (d, i) => let t := d.duty; [(d.name ++ ".make", t.home, t.making i), (d.name ++ ".open", t.home, t.opening i)])

/-- How one begins a task. -/
def RawProg.taskOps (p : RawProg) : List (String × Sig) := (p.bodies.filter (·.name != "main")).map fun b => (b.name ++ ".spawn", b.sig.spawning)

/-- What one does with a queue. -/
def RawProg.queueOps (p : RawProg) : List (String × Sig) := p.names.queues.zipIdx.flatMap fun (l, i) =>
  let q := l.queue
  [(l.name ++ ".open", Queue.opening i), (l.name ++ ".close", Queue.closing i), (l.name ++ ".send", q.sending i), (l.name ++ ".receive", q.receiving i), (l.name ++ ".receiveBy", q.receivingBy i)]

/-- What each name stands for. -/
def RawProg.sigs (p : RawProg) (fns : List (String × Sig)) : Sigs :=
  acts.map (fun (n, a) => (n, a.1)) ++ fns ++ p.bodies.map (fun b => (b.name, b.sig))
    ++ p.stateOps.map (fun (n, _, s) => (n, s)) ++ p.queueOps ++ p.taskOps

/-- Where a state is made or opened outside of its library. -/
def RawProg.strangers (p : RawProg) : List String :=
  let ops := p.stateOps
  p.bodies.flatMap fun b => b.nodes.filterMap fun n => match ops.lookup n.op with
    | some (home, _) => if home == homeOf b.name then none else
      some s!"{if b.name == "main" then "" else s!"part {b.name}: "}{n.name}: only the library '{home}' can use '{n.op}'. Use one of its parts"
    | none => none

/-- What only the first thread can do: it concerns the whole program, or tasks that are not here. -/
def onlyFirst : List String :=
  ["exit", "serving", "openSignals", "openInput", "openTerminal", "rawOn", "rawOff", "confine", "harden", "nameProcess",
   "limitMemory", "limitOpen", "limitProcesses", "limitFileSize", "limitProcessor", "serve"]

/-- Why a value cannot leave its thread, or `none` if it can. -/
def RawProg.bound (p : RawProg) (t : Ty) : Option String :=
  if t.goes (p.names.states.map (·.base)) then none else some <| match t with
    | .res (.base .handle) => "It can be anything that is open, so nobody would know there how it is. Take a type that says what it is, or close it and give the reason"
    | _ => "Only values can, and what belongs to one task: sockets, listeners, connections, also with TLS, `file`, `data`, `input`, `output`, `child`, `udp`, `notices`, an inbox, and states made of them"

/-- The same for what a part begins with in another thread, or gives back from there. A state of nothing, such as a seat of `door`, can rest and go on wherever it was made, but what the first thread has made belongs to its tasks: they may rely on it
that nobody comes in between two uses of a cell. -/
def RawProg.crosses (p : RawProg) (t : Ty) : Option String := match t with
  | .duty .. => some "It belongs to the tasks of the first thread"
  | _ => p.bound t

/-- The first thing below these operations that only the first thread has, however deep: also in what is spawned there. `seen`: what was looked at already. -/
partial def RawProg.first (p : RawProg) (bodies : Std.HashMap String RawBody) (seen : List String) : List String → Option String × List String
  | [] => (none, seen)
  | op :: rest => if seen.contains op then p.first bodies seen rest else
    let spawned := if op.endsWith ".spawn" then bodies[(op.dropEnd ".spawn".length).toString]? else none
    let bad : Option String :=
      if onlyFirst.contains op then some s!"'{op}', which only the first thread can do"
      else spawned.bind fun b => (b.needs.findSome? fun (x, t) => (p.crosses t).map fun _ => s!"'{op}', and '{x}' cannot leave the first thread")
    match bad with
    | some e => (some e, seen)
    | none => p.first bodies (op :: seen) (((spawned <|> bodies[op]?).map (·.nodes.map (·.op))).getD [] ++ rest)
def RawProg.byName (p : RawProg) : Std.HashMap String RawBody := Std.HashMap.ofList (p.bodies.map fun b => (b.name, b))

/-- What is wrong with a part that another thread does for a task. -/
def RawProg.wrongApart (p : RawProg) (b : RawBody) : List String := Id.run do
  let bodies := p.byName
  let label := s!"part {b.name}: "
  let mut out := []
  for (x, t) in b.needs ++ b.outs.flatMap (·.2) do if let some why := p.crosses t then
    out := s!"{label}'{x}' ({showTy p.names t}) cannot go to another thread or come back from it. {why}" :: out
  for n in b.nodes do if let (some e, _) := p.first bodies [] [n.op] then
    out := s!"{label}{n.name}: another thread does this part, and it uses {e}" :: out
  return out.reverse

/-- The operations, functions and parts where a task may rest, that is, wait for something without a thread. -/
partial def RawProg.resting (p : RawProg) : Std.HashSet String :=
  let first := (acts.filterMap fun (n, ⟨_, a⟩) => match a with | Act.wait .. | Act.sleepUntil => some n | _ => none) ++ p.whens ++ p.whens.map (· ++ ".orRead") ++ (p.queueOps.map (·.1)).filter fun n => n.endsWith ".receive" || n.endsWith ".receiveBy"
  let rec more (found : Std.HashSet String) : Std.HashSet String :=
    let new := p.bodies.filter fun b => !found.contains b.name && b.nodes.any fun n => found.contains n.op
    if new.isEmpty then found else more (new.foldl (·.insert ·.name) found)
  more (.ofList first)
/-- **Where a task would rest in another thread and has something that cannot go on to the next one.** `b` is a part that somebody has written, and looked at is what it spawns, and it itself if another thread does it: also in all parts that
they use. What these spawn is looked at where they do so. -/
partial def RawProg.wrongRests (p : RawProg) (sigs : Sigs) (b : RawBody) : List String := Id.run do
  let bodies := p.byName
  let begins := (b.nodes.filterMap fun n => if n.op.endsWith ".spawn" && (p.first bodies [] [n.op]).1.isNone then some (n.name, (n.op.dropEnd ".spawn".length).toString) else none) ++ if b.apart then [("", b.name)] else []
  if begins.isEmpty then return []
  let resting := p.resting
  let rec below (seen : List String) : List String → List String
    | [] => seen
    | n :: rest => match bodies[n]? with
      | some c => if seen.contains n || !resting.contains n then below seen rest else below (n :: seen) (c.nodes.map (·.op) ++ rest)
      | none => below seen rest
  let mut out := []
  for (node, part) in begins do
    for name in (below [] [part]).reverse do if let some c := bodies[name]? then
      let found := c.infer sigs (showTy p.names)
      for n in c.nodes do if resting.contains n.op then
        let given := n.args.filterMap fun | (_, Arg.var x) => some x | _ => none
        for (x, t) in found.ctxs.getD n.name [] do if let (some why, false) := (p.bound t, given.contains x) then
          let place := if node.isEmpty then s!"{n.name}: another thread does this part, and it" else s!"{node}: '{part}' goes on in any thread, and {if name == part then "it" else s!"'{name}' in it"}"
          out := s!"part {b.name}: {place} waits at '{n.op}' with '{x}' ({showTy p.names t}) still open, and another thread may go on then. {why}" :: out
  return out.reverse.eraseDups

/-- The parts that somebody spawns, and whether they stay in the first thread, since they use what only that has. All others go on wherever there is time. -/
def RawProg.spawned (p : RawProg) : List (String × Bool) :=
  let bodies := p.byName
  let names := (p.bodies.flatMap fun b => b.nodes.filterMap fun n => if n.op.endsWith ".spawn" then some (n.op.dropEnd ".spawn".length).toString else none).eraseDups
  names.filterMap fun n => bodies[n]?.map fun _ => (n, (p.first bodies [] [n ++ ".spawn"]).1.isSome)
/-- Where a part goes on that somebody spawns, in words. -/
def RawProg.whereTo (p : RawProg) (part : String) : String := match (p.first p.byName [] [part ++ ".spawn"]).1 with
  | none => "It goes on in whichever thread has time"
  | some e => s!"It stays in the first thread, as it uses {e}"
/-- The parts that other threads do. -/
def RawProg.elsewhere (p : RawProg) : List String := (p.bodies.filter (·.apart)).map (·.name) ++ p.spawned.filterMap fun (n, stays) => if stays then none else some n

/-- The cells that other threads use, if `fns` are the functions and their cells, and those for which somebody waits: `whens` are the functions that do so. A function has either only such or none: what it changes, it changes at once. So
if one of its cells is used there, all are, and so on. -/
partial def RawProg.common (p : RawProg) (fns : List (String × List String)) (whens : List String) : List String := Id.run do
  let bodies := Std.HashMap.ofList (p.bodies.map fun b => (b.name, b.nodes.map (·.op))); let cells := Std.HashMap.ofList fns
  let rec below (seen : Std.HashMap String Unit) : List String → Std.HashMap String Unit
    | [] => seen
    | op :: rest => if seen.contains op then below seen rest else below (seen.insert op ()) ((bodies[op]?).getD [] ++ rest)
  let used := below ∅ p.elsewhere
  let rec whole (found : List String) : List String :=
    let more := (fns.filter fun (_, l) => l.any found.contains).flatMap (·.2) |>.eraseDups.filter (!found.contains ·)
    if more.isEmpty then found else whole (found ++ more)
  return whole (((used.keys ++ whens).flatMap fun op => (cells[op]?).getD []).eraseDups)

/-- What is wrong with a program, if one knows the types of its functions. -/
def RawProg.problems (p : RawProg) (fns : List (String × Sig)) : List String × List (String × Inferred) :=
  let sigs := p.sigs fns
  let (reads, own) := (fns.map (·.1)).partition (·.endsWith ".orRead")
  let names := (acts.map (·.1)).eraseDups ++ own ++ reads.eraseDups ++ p.bodies.map (·.name) ++ p.stateOps.map (·.1) ++ p.queueOps.map (·.1) ++ p.taskOps.map (·.1)
  let twice := (names.filter fun n => (names.filter (· == n)).length > 1).eraseDups
  let found := p.bodies.map fun b => (b.name, b.infer sigs (showTy p.names))
  ((p.bodies.filter (!isLongName ·.name)).map (s!"'{·.name}' is not a name")
    ++ twice.map (s!"two things have the name '{·}'")
    ++ (match p.bodies.find? (·.name == "main") with
      | some m => if m.sig == mainSig false || m.sig == mainSig true then [] else ["the main graph can only need `outside : outside`, and has no exits"]
      | none => ["there is no main graph"])
    ++ p.strangers ++ (p.bodies.filter (·.apart)).flatMap p.wrongApart ++ p.bodies.flatMap (p.wrongRests sigs) ++ found.flatMap (·.2.problems), found)

/-- Letters lie where jobs do, and who waits for a cell is woken from there, so if nothing is done elsewhere there is one more thread all the same. -/
def RawProg.hired (p : RawProg) (waits : Bool) : Nat := if !p.elsewhere.isEmpty then p.threads else if p.names.queues.isEmpty && !waits then 0 else 1

/-- For each part whether it stays in the first thread when somebody spawns it. -/
def RawProg.stays (p : RawProg) : Array Bool := let l := p.spawned; (p.bodies.map fun b => (l.lookup b.name).getD false).toArray

def RawProg.prog (p : RawProg) (fns : List (String × Fn T)) (cells : Ctx) (whens : List (String × When T) := []) : Except (List String) (Prog T) := do
  let p : RawProg := { p with whens := whens.map (·.1) }
  let (problems, found) := p.problems (fns.map (fun (n, f) => (n, f.sig)) ++ whens.flatMap fun (n, f) => (n, f.sig) :: f.sig.orReads p.names.kept n)
  unless problems.isEmpty do throw problems
  let bodies := p.bodies.toArray
  let states ← p.names.states.mapM fun s => match s.state with
    | some t => pure t
    | none => throw [s!"state {s.name} is made of another state"]
  let W : World T := { states, duties := p.names.duties.map (·.duty), queues := p.names.queues.map (·.queue), homes := fun i => homeOf ((bodies[i]?.map (·.name)).getD ""), cells, sigs := bodies.map (·.sig) }
  let shared := p.common (fns.map (fun (n, f) => (n, f.cells.map (·.1))) ++ whens.map fun (n, f) => (n, f.cells.map (·.1))) (whens.map (·.1))
  let named : Named T := ⟨fns, whens, cells, Std.HashMap.ofList (p.bodies.map (·.name)).zipIdx, (p.bodies.filter (·.apart)).map (·.name), p.names.states.map (·.name), p.names.duties.map (·.name), p.names.queues.map (·.name)⟩
  let body ← (tabulate fun i =>
    let b := bodies[i.val]?.getD default
    bodyIn named W rfl b ((found.lookup b.name).getD {}) (W.homes i) W.sigs[i]).mapError ([·])
  let main := p.bodies.findIdx (·.name == "main")
  if h : main < W.sigs.size then
    for far in [false, true] do
      if plain : W.sigs[(⟨main, h⟩ : Fin _)] = mainSig far then
        return { world := W, body, main := ⟨main, h⟩, far, plain, threads := p.hired !whens.isEmpty, common := cells.map (shared.contains ·.1), stays := p.stays }
  throw ["there is no main graph"]

end Tsunagi.Core
