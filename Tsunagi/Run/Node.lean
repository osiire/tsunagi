module
public import Tsunagi.Check.Typed
public import Tsunagi.Linux.Sys
public import Tsunagi.Run.Carry
/-! One node of the graph, and one after the other until the task waits. What becomes of it is in `Tsunagi/Run/Machine.lean`. -/

@[expose] public section
namespace Tsunagi.Core

variable {T : Types}
open Linux

/-! ## Calls -/

variable (P : Prog T)

/-- Who waits for a part to return, with what the part cannot see. -/
inductive Stack : Sig → Type
  | bottom {needs : Ctx} : Stack ⟨needs, []⟩
  /-- The first thread wants to know how it ends. The number says which of its tasks. -/
  | job (id : Nat) (part : Fin P.world.sigs.size) (goes : P.world.sigs[part].goes P.world.bases = true) : Stack P.world.sigs[part]
  /-- It goes on by itself, and nobody wants to know how it ends. -/
  | alone (part : Fin P.world.sigs.size) (plain : P.world.sigs[part].outs.all (·.2.noRes) = true) : Stack P.world.sigs[part]
  | push {s : Sig} {Γ : Ctx} (part : Fin P.world.sigs.size)
      (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
      (same : s = block.sig) (whole : s.outs.isEmpty = true → P.world.sigs[part].outs.isEmpty = true) (below : Stack P.world.sigs[part]) : Stack s

/-- Where a task is, and what it has there. -/
structure At where
  part : Fin P.world.sigs.size
  target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length
  env : Env T (there (P.body part).ctxs P.world.sigs[part].outs target)
  stack : Stack P P.world.sigs[part]

/-- What a thread is to do, and how it ended. What is open in them belongs to whoever has them. -/
structure Job where
  id : Nat
  part : Fin P.world.sigs.size
  goes : P.world.sigs[part].goes P.world.bases = true
  env : Env T P.world.sigs[part].needs
structure Report where
  id : Nat
  part : Fin P.world.sigs.size
  goes : P.world.sigs[part].goes P.world.bases = true
  did : Did T P.world.sigs[part]

variable {P}

def Job.start (j : Job P) : At P :=
  let entry := (P.body j.part).entry
  ⟨j.part, entry.target, entry.fits.run j.env, .job j.id j.part j.goes⟩

/-- What is open in it, and how it is when it comes from another thread. -/
instance : Carried (Job P) where opens j := j.env.opens P.world.bases
instance : Carried (Report P) where opens r := r.did.env.opens P.world.bases
def Job.arrived (j : Job P) : Job P := { j with env := j.env.arrived P.world.bases }
def Report.arrived (r : Report P) : Report P := { r with did := ⟨r.did.outcome, r.did.env.arrived P.world.bases⟩ }

/-! A task that rests goes on in any thread, if all that it has can go there. -/

def Stack.goes : {s : Sig} → Stack P s → Bool
  | _, .bottom => false
  | _, .job .. | _, .alone .. => true
  | _, .push _ block _ _ _ below => block.rest.goes P.world.bases && below.goes
def Stack.opens : {s : Sig} → Stack P s → List (UInt32 × Open)
  | _, .push _ _ rest _ _ below => rest.opens P.world.bases ++ below.opens
  | _, _ => []
def Stack.handles : {s : Sig} → Stack P s → List Handle
  | _, .push _ _ rest _ _ below => rest.handles ++ below.handles
  | _, _ => []
def Stack.arrived : {s : Sig} → Stack P s → Stack P s
  | _, .push part block rest same whole below => .push part block (rest.arrived P.world.bases) same whole below.arrived
  | _, .bottom => .bottom
  | _, .job id part goes => .job id part goes
  | _, .alone part plain => .alone part plain

def At.goes (a : At P) : Bool := (there (P.body a.part).ctxs P.world.sigs[a.part].outs a.target).goes P.world.bases && a.stack.goes
def At.opens (a : At P) : List (UInt32 × Open) := a.env.opens P.world.bases ++ a.stack.opens
def At.handles (a : At P) : List Handle := a.env.handles ++ a.stack.handles
def At.arrived (a : At P) : At P := { a with env := a.env.arrived P.world.bases, stack := a.stack.arrived }

/-- What a thread gets to do: a new job, or a task that goes on. -/
inductive Errand (P : Prog T)
  | job (j : Job P)
  | task (a : At P) (goes : a.goes = true)
instance : Carried (Errand P) where opens | .job j => Carried.opens j | .task a _ => a.opens
/-- Where it begins, for whoever gets it. -/
def Errand.at : Errand P → At P | .job j => j.arrived.start | .task a _ => a.arrived

/-- What is sent. -/
structure Letter (P : Prog T) where
  queue : Fin P.world.queues.length
  lies : P.world.queues[queue].of.lies P.world.bases = true
  what : Env T P.world.queues[queue].gives
instance : Carried (Letter P) where opens l := l.what.opens P.world.bases
/-- For who gets it. For another queue there is none. -/
def Letter.give {A : Type u} (queue : Fin P.world.queues.length) (got : Env T P.world.queues[queue].gives → A) (l : Letter P) : Option A :=
  if h : l.queue = queue then some (got (h ▸ l.what.arrived P.world.bases)) else none
/-- What the sender has if nobody gets it. -/
def _root_.Tsunagi.Core.Queue.keep : (q : Queue) → Env T q.gives → Env T q.back
  | ⟨.val _, _⟩, _ => ()
  | ⟨.res _, _⟩, e | ⟨.duty .., _⟩, e => e

def Did.go {part : Fin P.world.sigs.size} {Γ : Ctx}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
    (stack : Stack P P.world.sigs[part]) (d : Did T block.sig) : At P :=
  let edge := block.next d.outcome
  ⟨part, edge.target, edge.fits.run (d.env.renameJoin block.name rest), stack⟩

/-- The same, as it was worked out when the program started. Because of this theorem and others like it, that is what runs. -/
def Did.goFast {part : Fin P.world.sigs.size} {Γ : Ctx}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
    (stack : Stack P P.world.sigs[part]) (d : Did T block.sig) : At P :=
  let way := block.next d.outcome
  ⟨part, way.target, way.late.1.run d.env rest, stack⟩
@[csimp] theorem Did.go_fast : @Did.go = @Did.goFast := by
  funext T P part Γ block rest stack d
  simp only [Did.go, Did.goFast, (block.next d.outcome).late.2]

/-- Returns from a part. The main graph has no exits. `none`: nobody wants to know. -/
def Stack.leave : {s : Sig} → Stack P s → Did T s → At P ⊕ Option (Report P)
  | _, .bottom, d => d.outcome.elim0
  | _, .job id part goes, d => .inr (some ⟨id, part, goes, d⟩)
  | _, .alone .., _ => .inr none
  | _, .push _ block rest same _ below, d => .inl ((same ▸ d : Did T block.sig).go block rest below)

/-- What all tasks share: values in cells. `common`: the cells that other threads use too are there, and what `cells` says of them means nothing. -/
structure Shared (P : Prog T) where
  cells : Env T P.world.cells
  common : Option (Common (Env T P.world.cells)) := none
/-- What a thread begins with. -/
structure Cells (P : Prog T) where
  own : Env T P.world.cells
  common : Option (Common (Env T P.world.cells)) := none
def Cells.start (c : Cells P) : Shared P := ⟨c.own, c.common⟩
/-- Where the cells of a function are, if other threads use them too. -/
@[inline] def Shared.place {Γ : Ctx} (common : Option (Common (Env T P.world.cells))) (slots : Slots P.world.cells Γ) : Option (Common (Env T P.world.cells)) :=
  -- First the slots: so Lean sees without knowing `common` that a function without cells needs nothing from there.
  match slots with
  | .done => none
  | .more .. => match common with
    | none => none
    | some c => if slots.among P.common then some c else none
/-- A function takes its cells out and puts them back. -/
@[inline] def Fn.within {all : Ctx} (f : Fn T) (slots : Slots all f.cells) (e : Env T f.sig.needs) (cells : Env T all) : Did T f.sig × Env T all :=
  let (mine, others) := slots.open cells
  let (d, new) := f.run e mine
  (d, slots.close new others)
def Shared.run (f : Fn T) (slots : Slots P.world.cells f.cells) (e : Env T f.sig.needs) : Shared P → Talk (Did T f.sig × Shared P)
  | ⟨cells, common⟩ => match Shared.place common slots with
    | none => let (d, cells) := f.within slots e cells; .done (d, ⟨cells, common⟩)
    | some c => .call (.update c f.writes (f.within slots e)) fun
      | .ok d => .done (d, ⟨cells, common⟩)
      -- The table says that there is no such answer.
      | .error _ => let (d, cells) := f.within slots e cells; .done (d, ⟨cells, common⟩)

/-- Something that a task wants to do with cells, and it may be too early for that. -/
structure Tries (P : Prog T) where
  f : When T
  slots : Slots P.world.cells f.cells
  needs : Env T f.sig.needs
/-- Like `Fn.within`. -/
@[inline] def Tries.once (t : Tries P) (cells : Env T P.world.cells) : Option (Did T t.f.sig) × Env T P.world.cells :=
  let (mine, others) := t.slots.open cells
  let (d, new) := t.f.run t.needs mine
  (d, t.slots.close new others)

/-- What a task did, and where it goes on. `A` says how that is written: as a place in the graph, or as `Live` in `Tsunagi/Run/Live.lean`. -/
inductive Turn (P : Prog T) (A : Type u)
  | go (a : A)
  | wait (until_ : Nat) (ready timeout : A)
  /-- Only where there is no epoll. `self`: the same task at the node where it waits. Whoever goes on with it asks `At.resume` where. What is a function has none. -/
  | rest (fd : Option (UInt32 × UInt32)) (until_ : Nat) (self : Option A)
  | serve (listener : Handle) (most : Nat) (connection : Handle → A) (after_ : Reason → A)
  | count (a : Nat → A)
  /-- Another thread does `job`, and `back` says how the task goes on. Until then it has only what the job does not have.
  `here`: without other threads. -/
  | apart (job : Job P) (back : Did T P.world.sigs[job.part] → A) (here : A)
  | report (r : Report P)
  | openBox (queue most : Nat) (back : Handle → To → A)
  | closeBox (box : Handle) (a : A)
  | post (to : Nat) (what : Letter P) (ok full gone : A)
  /-- `late`: how long it waits, and what then. `self`: as for `rest`. -/
  | receive (box : Handle) (queue : Fin P.world.queues.length) (got : Env T P.world.queues[queue].gives → A) (late : Option (Nat × A)) (self : Option A)
  /-- `ready`: epoll says under the number of the task when something open can be read, and then it goes on here. `reads`: where there is no epoll, this is what it waits for besides the cells. `self`: as for `rest`. -/
  | when_ (t : Tries P) (got : Did T t.f.sig → A) (ready : Option A) (reads : Option UInt32) (self : Option A)
  | spawn (new : At P) (here : A)
  | finish
  | exit (status : UInt8)

/-- For whom the answer is not, there is none. -/
def Report.give {A : Type u} (part : Fin P.world.sigs.size) (back : Did T P.world.sigs[part] → A) (r : Report P) : Option A :=
  if h : r.part = part then some (back (h ▸ r.did)) else none

/-- Runs one node. -/
def At.turn (all : Shared P) (epoll : Option UInt32) (id : Nat) (busy : Bool) (a : At P) :
    Talk (Shared P × Turn P (At P)) :=
  match a with
  | ⟨_, .exit e, env, stack⟩ => .done (all, match stack.leave ⟨e, env⟩ with | .inl a => .go a | .inr (some r) => .report r | .inr none => .finish)
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    let (needs, rest) := block.take.run env
    node all a block rest stack block.op needs rfl block.whole
where
  /-- `op` is the operation of the block. -/
  node (all : Shared P) (self : At P) {part : Fin P.world.sigs.size} {Γ : Ctx}
      (block : Block P.world (P.world.homes part) (P.body part).ctxs (P.world.sigs[part]'part.2).outs Γ) (rest : Env T block.rest)
      (stack : Stack P (P.world.sigs[part]'part.2)) : {s : Sig} → (op : Op P.world (P.world.homes part) s) → Env T s.needs → s = block.sig →
      (op.wholeTask = true → (P.world.sigs[part]'part.2).outs.isEmpty = true) → Talk (Shared P × Turn P (At P))
    | _, .act a, e, same, _ => (perform epoll id busy a e).bind fun step => .done (all, match step with
      | .did d => .go ((same ▸ d : Did T block.sig).go block rest stack)
      | .wait until_ ready timeout => .wait until_ ((same ▸ ready : Did T block.sig).go block rest stack)
          ((same ▸ timeout : Did T block.sig).go block rest stack)
      | .rest fd until_ => .rest fd until_ (some self)
      | .count d => .count fun n => (same ▸ d n : Did T block.sig).go block rest stack
      | .serve listener most connection err => .serve listener most
          (fun c => (same ▸ connection c : Did T block.sig).go block rest stack) (fun why => (same ▸ err why : Did T block.sig).go block rest stack)
      | .finish => .finish
      | .exit status => .exit status)
    | _, .fn f slots, e, same, _ =>
      (all.run f slots e).bind fun (d, all) => .done (all, .go ((same ▸ d : Did T block.sig).go block rest stack))
    | _, .when_ f slots, e, same, _ => .done (all, .when_ ⟨f, slots, e⟩ (fun d => (same ▸ (d : Did T f.sig) : Did T block.sig).go block rest stack) none none (some self))
    | _, .whenRead f slots r _, (a, e), same, _ => match epoll with
      | none => .done (all, .when_ ⟨f, slots, e⟩ (fun d => (same ▸ f.did r a d : Did T block.sig).go block rest stack) none (some (r.thing a).fd) (some self))
      | some epoll => ((r.thing a).watch epoll id .readable).bind fun
        -- First epoll and then the cells: so nothing is missed in between.
        | .ok _ => .done (all, .when_ ⟨f, slots, e⟩ (fun d => (same ▸ f.did r (r.known a) d : Did T block.sig).go block rest stack)
            (some ((same ▸ f.ready r (r.known a) : Did T block.sig).go block rest stack)) none none)
        | .error why => .done (all, .go ((same ▸ f.failed r a (.of why) : Did T block.sig).go block rest stack))
    | _, .call callee, e, same, whole =>
      let entry := (P.body callee).entry
      .done (all, .go ⟨callee, entry.target, entry.fits.run e, .push part block rest same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack⟩)
    | _, .apart callee goes _, e, same, whole =>
      let entry := (P.body callee).entry
      .done (all, .apart ⟨id, callee, goes, e⟩
        (fun d => (same ▸ (d : Did T P.world.sigs[callee]) : Did T block.sig).go block rest stack)
        ⟨callee, entry.target, entry.fits.run e, .push part block rest same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack⟩)
    | _, .make i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.states[i].make i e : Did T block.sig).go block rest stack))
    | _, .owe i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.duties[i].make i e : Did T block.sig).go block rest stack))
    | _, .settle i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.duties[i].open i e : Did T block.sig).go block rest stack))
    | _, .open_ i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.states[i].open i e : Did T block.sig).go block rest stack))

    | _, .openBox i, _, same, _ =>
      .done (all, .openBox i P.world.queues[i].most fun box to => (same ▸ (⟨(0 : Fin 1), box, to, ()⟩ : Did T (Queue.opening i)) : Did T block.sig).go block rest stack)
    | _, .closeBox i, (box, _), same, _ =>
      .done (all, .closeBox box ((same ▸ (⟨(0 : Fin 1), ()⟩ : Did T (Queue.closing i)) : Did T block.sig).go block rest stack))
    | _, .post i lies, (to, e), same, _ =>
      let on (n : Fin 3) (none_ : Env T ((P.world.queues[i].sending i).outs.get n).2) := (same ▸ (⟨n, none_⟩ : Did T (P.world.queues[i].sending i)) : Did T block.sig).go block rest stack
      -- A function of the program can make an address of another kind. Nobody gets anything over it.
      .done (all, if to.queue = i then .post to.box ⟨i, lies, e⟩ (on 0 ()) (on 1 (P.world.queues[i].keep e.unknown)) (on 2 (P.world.queues[i].keep e.unknown)) else .go (on 2 (P.world.queues[i].keep e)))
    | _, .receive i, (box, _), same, _ =>
      .done (all, .receive box i (fun it => (same ▸ (⟨(0 : Fin 1), box, it⟩ : Did T (P.world.queues[i].receiving i)) : Did T block.sig).go block rest stack) none (some self))
    | _, .receiveBy i, (box, deadline, _), same, _ =>
      .done (all, .receive box i (fun it => (same ▸ (⟨(0 : Fin 2), box, it⟩ : Did T (P.world.queues[i].receivingBy i)) : Did T block.sig).go block rest stack)
        (some (deadline.ms, (same ▸ (⟨(1 : Fin 2), box, ()⟩ : Did T (P.world.queues[i].receivingBy i)) : Did T block.sig).go block rest stack)) (some self))
    | _, .spawn callee plain, e, same, _ =>
      let entry := (P.body callee).entry
      .done (all, .spawn ⟨callee, entry.target, entry.fits.run e, .alone callee plain⟩
        ((same ▸ (⟨(0 : Fin 1), ()⟩ : Did T (P.world.sigs[callee].spawning)) : Did T block.sig).go block rest stack))

/-! ## After a rest -/

/-- Why a task goes on. `told`: a letter has come, or a cell has changed, or it has not rested at all. `failed`: epoll does not look at that, and this is the error. -/
inductive Why | ready | late | told | failed (why : UInt32)
/-- As `Call.nextJob` says it. -/
def Why.of (n : UInt32) : Why := match n with | 0 => .ready | 1 => .late | 2 => .told | n => .failed (n - 3)

/-- The outcome of a node where a task has rested. `none`: it does the node again. That is so for a letter and for cells, since others may have been there first, and for a reason that
does not fit. So nobody has to rely on the reason: with a wrong one, a task has at most waited too short. -/
def _root_.Tsunagi.Core.Op.rested {W : World T} {home : String} : {s : Sig} → Op W home s → Env T s.needs → Why → Option (Did T s)
  | _, .act (.wait ..), (h, _, _), why => match why with
    | .ready => some ⟨0, h, ()⟩
    | .late => some ⟨1, h, ()⟩
    -- EPERM: a file, as in `perform`.
    | .failed e => some (if e == 1 then ⟨0, h, ()⟩ else ⟨2, h, .of e, ()⟩)
    | .told => none
  | _, .act .sleepUntil, _, why => match why with | .late => some ⟨0, ()⟩ | _ => none
  | _, .receiveBy i, (box, _, _), why => match why with | .late => some (⟨(1 : Fin 2), box, ()⟩ : Did T (W.queues[i].receivingBy i)) | _ => none
  | _, .when_ f _, e, why => match why with | .late => (f.late e).map (·.2) | _ => none
  | _, .whenRead f _ r _, (a, e), why => match why with
    | .ready => some (f.ready r a)
    | .late => (f.late e).map fun x => f.did r a x.2
    | .failed e => some (f.failed r a (.of e))
    | .told => none
  | _, _, _, _ => none
/-- Where a task goes on that has rested. -/
def At.resume (why : Why) (a : At P) : At P := match a with
  | ⟨_, .exit _, _, _⟩ => a
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    let (needs, rest) := block.take.run env
    match block.op.rested needs why with
    | some d => d.go block rest stack
    | none => a

/-- The same with what was worked out when the program started. -/
def At.turnFast (all : Shared P) (epoll : Option UInt32) (id : Nat) (busy : Bool) (a : At P) : Talk (Shared P × Turn P (At P)) :=
  match a with
  | ⟨_, .exit e, env, stack⟩ => .done (all, match stack.leave ⟨e, env⟩ with | .inl a => .go a | .inr (some r) => .report r | .inr none => .finish)
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    At.turn.node epoll id busy all a block (block.left.1.run () env) stack block.op (block.needs.1.run () env) rfl block.whole
@[csimp] theorem At.turn_fast : @At.turn = @At.turnFast := by
  funext T P all epoll id busy a
  match a with
  | ⟨_, .exit _, _, _⟩ => rfl
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    exact (congr (congrArg (fun rest needs => At.turn.node epoll id busy all ⟨part, .node i, env, stack⟩ block rest stack block.op needs rfl block.whole) (block.left.2 env)) (block.needs.2 env)).symm

/-- Goes on until the task waits or ends, or for `n` more nodes. So the machine need not be put together again after each node. -/
def At.turns (epoll : Option UInt32) (id : Nat) (busy : Bool) : Nat → Shared P → At P → Talk (Shared P × Turn P (At P))
  | 0, all, a => a.turn all epoll id busy
  | n + 1, all, a => (a.turn all epoll id busy).bind fun
    | (all, .go a) => At.turns epoll id busy n all a
    | out => .done out

/-- What needs neither Linux nor the machine is done here at once: functions and calls of parts. `go` is how it goes on, and `other` is for all else. -/
@[inline] def At.quick (all : Shared P) {part : Fin P.world.sigs.size} {Γ : Ctx} {α : Type 1}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (env : Env T Γ) (stack : Stack P P.world.sigs[part])
    (go : Shared P → (part : Fin P.world.sigs.size) → (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) →
      Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → α) (other : Unit → α) :
    {s : Sig} → (op : Op P.world (P.world.homes part) s) → s = block.sig → (op.wholeTask = true → P.world.sigs[part].outs.isEmpty = true) → α
  | _, .fn ⟨sig, [], run, _, _⟩ _, same, _ =>
    have same : sig = block.sig := same
    let (d, _) := run (same ▸ block.needs.1.run () env : Env T sig.needs) ()
    let d : Did T block.sig := same ▸ d
    let way := block.next d.outcome
    go all part way.target (way.soon.1.run d.env env) stack
  | _, .fn f slots, same, _ =>
    match Shared.place all.common slots with
    | some _ => other ()
    | none =>
      let ⟨cells, common⟩ := all
      let (d, cells) := f.within slots (same ▸ block.needs.1.run () env : Env T f.sig.needs) cells
      let d : Did T block.sig := same ▸ d
      let way := block.next d.outcome
      go ⟨cells, common⟩ part way.target (way.soon.1.run d.env env) stack
  | _, .call callee, same, whole =>
    let body := P.body callee
    go all callee body.entry.target (body.start.1.run () (same ▸ block.needs.1.run () env : Env T P.world.sigs[callee].needs))
      (.push part block (block.left.1.run () env) same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack)
  | _, _, _, _ => other ()

/-- The same at the end of a part that another one has called. -/
@[inline] def Stack.quick {α : Type 1} (go : (part : Fin P.world.sigs.size) → (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) →
      Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → α) (other : Unit → α) : {s : Sig} → Stack P s → Did T s → α
  | _, .push part block rest same _ below, d =>
    let d : Did T block.sig := same ▸ d
    let way := block.next d.outcome
    go part way.target (way.late.1.run d.env rest) below
  | _, _, _ => other ()

/-- `At.turns`, but it makes no `At` for what is done at once. -/
def At.fast (epoll : Option UInt32) (id : Nat) (busy : Bool) : Nat → Shared P → (part : Fin P.world.sigs.size) →
    (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) →
    Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → Talk (Shared P × Turn P (At P))
  | 0, all, part, target, env, stack => At.turn all epoll id busy ⟨part, target, env, stack⟩
  | n + 1, all, part, .exit e, env, stack =>
    stack.quick (fun part target env stack => At.fast epoll id busy n all part target env stack) (fun _ => At.turn all epoll id busy ⟨part, .exit e, env, stack⟩) ⟨e, env⟩
  | n + 1, all, part, .node i, env, stack =>
    let block := (P.body part).block i
    At.quick all block env stack (fun all part target env stack => At.fast epoll id busy n all part target env stack)
      (fun _ => (At.turn all epoll id busy ⟨part, .node i, env, stack⟩).bind fun
        | (all, .go a) => At.fast epoll id busy n all a.part a.target a.env a.stack
        | out => .done out) block.op rfl block.whole
def At.turnsFast (epoll : Option UInt32) (id : Nat) (busy : Bool) (n : Nat) (all : Shared P) (a : At P) : Talk (Shared P × Turn P (At P)) :=
  At.fast epoll id busy n all a.part a.target a.env a.stack

theorem At.quick_eq (epoll : Option UInt32) (id : Nat) (busy : Bool) (all : Shared P) {part : Fin P.world.sigs.size} {Γ : Ctx} {β : Type}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (env : Env T Γ) (stack : Stack P P.world.sigs[part]) (self : At P)
    (go : Shared P → (part : Fin P.world.sigs.size) → (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) →
      Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → Talk β) (other : Unit → Talk β)
    (f : Shared P × Turn P (At P) → Talk β) (goes : ∀ all a, f (all, .go a) = go all a.part a.target a.env a.stack)
    {s : Sig} (op : Op P.world (P.world.homes part) s) (same : s = block.sig) (whole : op.wholeTask = true → P.world.sigs[part].outs.isEmpty = true)
    (others : other () = (At.turn.node epoll id busy all self block (block.take.run env).2 stack op (same ▸ (block.take.run env).1) same whole).bind f) :
    At.quick all block env stack go other op same whole = (At.turn.node epoll id busy all self block (block.take.run env).2 stack op (same ▸ (block.take.run env).1) same whole).bind f := by
  have needs := block.needs.2 env
  have left := block.left.2 env
  cases op with
  | fn g slots =>
    obtain ⟨sig, cells, run, plain, writes⟩ := g
    change sig = block.sig at same
    subst same
    cases cells with
    | nil =>
      cases slots
      have none_ : Shared.place all.common (.done : Slots P.world.cells []) = none := rfl
      simp only [At.quick, At.turn.node, Shared.run, none_, Fn.within, Slots.open, Slots.close, Talk.bind, goes, Did.go, (block.next _).soon.2]
      generalize block.needs.1.run () env = x at needs ⊢
      subst needs; rfl
    | cons =>
      cases place : Shared.place all.common slots with
      | some => simp only [At.quick, place]; exact others
      | none =>
        simp only [At.quick, At.turn.node, Shared.run, place, Talk.bind, goes, Did.go, (block.next _).soon.2]
        generalize block.needs.1.run () env = x at needs ⊢
        subst needs; rfl
  | call callee =>
    simp only [At.quick, At.turn.node, Talk.bind, goes, (P.body callee).start.2]
    generalize block.needs.1.run () env = x at needs ⊢
    generalize block.left.1.run () env = y at left ⊢
    subst needs left; rfl
  | _ => exact others
theorem Stack.quick_eq {β : Type} (all : Shared P) (go : (part : Fin P.world.sigs.size) → (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) →
      Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → Talk β) (other : Unit → Talk β)
    (f : Shared P × Turn P (At P) → Talk β) (goes : ∀ a, f (all, .go a) = go a.part a.target a.env a.stack) {s : Sig} (stack : Stack P s) (d : Did T s)
    (others : ∀ r, stack.leave d = .inr r → other () = f (all, match r with | some r => .report r | none => .finish)) :
    stack.quick go other d = f (all, match stack.leave d with | .inl a => .go a | .inr (some r) => .report r | .inr none => .finish) := by
  cases stack with
  | bottom => exact d.outcome.elim0
  | job | alone => exact others _ rfl
  | push => simp only [Stack.quick, Stack.leave, goes, Did.go, (Block.next _ _).late.2]
theorem At.fast_eq (epoll : Option UInt32) (id : Nat) (busy : Bool) (n : Nat) (all : Shared P) (part : Fin P.world.sigs.size)
    (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) (env : Env T (there (P.body part).ctxs P.world.sigs[part].outs target)) (stack : Stack P P.world.sigs[part]) :
    At.fast epoll id busy n all part target env stack = At.turns epoll id busy n all ⟨part, target, env, stack⟩ := by
  induction n generalizing all part target env stack with
  | zero => rfl
  | succ n ih =>
    let f : Shared P × Turn P (At P) → Talk (Shared P × Turn P (At P)) := fun
      | (all, .go a) => At.turns epoll id busy n all a
      | out => .done out
    cases target with
    | exit e =>
      simp only [At.fast, ih]
      exact Stack.quick_eq all _ _ f (fun _ => rfl) stack ⟨e, env⟩ fun r h => by simp only [At.turn, h]; cases r <;> rfl
    | node i =>
      simp only [At.fast, ih]
      exact At.quick_eq epoll id busy all ((P.body part).block i) env stack ⟨part, .node i, env, stack⟩ _ _ f (fun _ _ => rfl) _ rfl _ rfl
/-- **What runs does just what `At.turns` says**, and only for that reason the compiler takes it. So all that is proved of `At.turns` in `Tsunagi/Run/Safe.lean` is true of what runs. -/
@[csimp] theorem At.turns_fast : @At.turns = @At.turnsFast := by
  funext T P epoll id busy n all a
  exact (At.fast_eq epoll id busy n all a.part a.target a.env a.stack).symm

end Tsunagi.Core
