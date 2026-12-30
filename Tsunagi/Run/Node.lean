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
  /-- Another thread wants to know how it ends, or with `here` a task of this one. The number says which. -/
  | job (id : Nat) (part : Fin P.world.sigs.size) (goes : P.world.sigs[part].goes P.world.bases = true) (here : Bool) : Stack P.world.sigs[part]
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
  /-- It is for a task of this thread. -/
  here : Bool

variable {P}

def Job.start (j : Job P) (here : Bool) : At P :=
  let entry := (P.body j.part).entry
  ⟨j.part, entry.target, entry.fits.run j.env, .job j.id j.part j.goes here⟩

/-- What is open in it, and how it is when it comes from another thread. -/
instance : Carried (Job P) where opens j := j.env.opens P.world.bases
instance : Carried (Report P) where opens r := r.did.env.opens P.world.bases
def Job.arrived (j : Job P) : Job P := { j with env := j.env.arrived P.world.bases }
def Report.arrived (r : Report P) : Report P := { r with did := ⟨r.did.outcome, r.did.env.arrived P.world.bases⟩ }

/-- The outcomes of `await` are those of the part. -/
def Did.awaited {s : Sig} (d : Did T s) (part : Nat) : Did T (s.awaiting part) := ⟨d.outcome, d.env⟩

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

/-- Returns from a part. The main graph has no exits. -/
def Stack.leave : {s : Sig} → Stack P s → Did T s → At P ⊕ Report P
  | _, .bottom, d => d.outcome.elim0
  | _, .job id part goes here, d => .inr ⟨id, part, goes, d, here⟩
  | _, .push _ block rest same _ below, d => .inl ((same ▸ d : Did T block.sig).go block rest below)

/-- What all tasks share: values in cells, and open things in pools. -/
structure Shared (P : Prog T) where
  cells : Env T P.world.cells
  pools : Store T P.world.pools

/-- What a task did, and where it goes on. `A` says how that is written: as a place in the graph, or as `Live` in `Tsunagi/Run/Live.lean`. -/
inductive Turn (P : Prog T) (A : Type u)
  | go (a : A)
  | wait (until_ : Nat) (ready timeout : A)
  | listen (until_ : Nat) (key : Nat) (ready told timeout : A)
  | tell (key : Nat) (a : A)
  | serve (listener : Handle) (most : Nat) (key : Option Nat) (connection : Handle → A) (after_ : Ending → A)
  | count (a : Nat → A)
  | split (here new : A)
  /-- Another thread does `job`, and `back` says how the task goes on. Until then it has only what the job does not have.
  `here`: without other threads. -/
  | apart (job : Job P) (back : Did T P.world.sigs[job.part] → A) (here : A)
  | report (r : Report P)
  /-- The same, and the task goes on. The number of the job is that of the future. -/
  | begin (job : Job P) (a : A)
  | await (id : Nat) (part : Fin P.world.sigs.size) (back : Did T P.world.sigs[part] → A)
  | forget (id : Nat) (a : A)
  | finish
  | exit (status : UInt8)

/-- For whom the answer is not, there is none. -/
def Report.give {A : Type u} (part : Fin P.world.sigs.size) (back : Did T P.world.sigs[part] → A) (r : Report P) : Option A :=
  if h : r.part = part then some (back (h ▸ r.did)) else none

/-- Runs one node. -/
def At.turn (all : Shared P) (epoll : UInt32) (id : Nat) (busy : Bool) (a : At P) :
    Talk (Shared P × Turn P (At P)) :=
  match a with
  | ⟨_, .exit e, env, stack⟩ => .done (all, match stack.leave ⟨e, env⟩ with | .inl a => .go a | .inr r => .report r)
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    let (needs, rest) := block.take.run env
    node all block rest stack block.op needs rfl block.whole
where
  /-- `op` is the operation of the block. -/
  node (all : Shared P) {part : Fin P.world.sigs.size} {Γ : Ctx}
      (block : Block P.world (P.world.homes part) (P.body part).ctxs (P.world.sigs[part]'part.2).outs Γ) (rest : Env T block.rest)
      (stack : Stack P (P.world.sigs[part]'part.2)) : {s : Sig} → (op : Op P.world (P.world.homes part) s) → Env T s.needs → s = block.sig →
      (op.wholeTask = true → (P.world.sigs[part]'part.2).outs.isEmpty = true) → Talk (Shared P × Turn P (At P))
    | _, .act a, e, same, _ => (perform epoll id busy a e).bind fun step => .done (all, match step with
      | .did d => .go ((same ▸ d : Did T block.sig).go block rest stack)
      | .wait until_ ready timeout => .wait until_ ((same ▸ ready : Did T block.sig).go block rest stack)
          ((same ▸ timeout : Did T block.sig).go block rest stack)
      | .listen until_ key ready told timeout => .listen until_ key ((same ▸ ready : Did T block.sig).go block rest stack)
          ((same ▸ told : Did T block.sig).go block rest stack) ((same ▸ timeout : Did T block.sig).go block rest stack)
      | .tell key d => .tell key ((same ▸ d : Did T block.sig).go block rest stack)
      | .count d => .count fun n => (same ▸ d n : Did T block.sig).go block rest stack
      | .serve listener most key connection err => .serve listener most key
          (fun c => (same ▸ connection c : Did T block.sig).go block rest stack) (fun why => (same ▸ err why : Did T block.sig).go block rest stack)
      | .split here new => .split ((same ▸ here : Did T block.sig).go block rest stack) ((same ▸ new : Did T block.sig).go block rest stack)
      | .finish => .finish
      | .exit status => .exit status)
    | _, .fn f slots, e, same, _ =>
      let ⟨cells, pools⟩ := all
      let (mine, others) := slots.open cells
      let (d, new) := f.run e mine
      .done (⟨slots.close new others, pools⟩, .go ((same ▸ d : Did T block.sig).go block rest stack))
    | _, .call callee, e, same, whole =>
      let entry := (P.body callee).entry
      .done (all, .go ⟨callee, entry.target, entry.fits.run e, .push part block rest same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack⟩)
    | _, .apart callee goes _, e, same, whole =>
      let entry := (P.body callee).entry
      .done (all, .apart ⟨id, callee, goes, e⟩
        (fun d => (same ▸ (d : Did T P.world.sigs[callee]) : Did T block.sig).go block rest stack)
        ⟨callee, entry.target, entry.fits.run e, .push part block rest same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack⟩)
    | _, .begin callee goes _, e, same, _ =>
      .done (all, .begin ⟨id, callee, goes, e⟩ ((same ▸ (⟨(0 : Fin 1), id, ()⟩ : Did T (P.world.sigs[callee].beginning callee)) : Did T block.sig).go block rest stack))
    | _, .await callee _ _, (ticket, _), same, _ =>
      .done (all, .await ticket callee fun d => (same ▸ d.awaited callee : Did T block.sig).go block rest stack)
    | _, .forget callee _, (ticket, _), same, _ =>
      .done (all, .forget ticket ((same ▸ (⟨(0 : Fin 1), ()⟩ : Did T (forgetting callee)) : Did T block.sig).go block rest stack))
    | _, .make i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.states[i].make i e : Did T block.sig).go block rest stack))
    | _, .owe i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.duties[i].make i e : Did T block.sig).go block rest stack))
    | _, .settle i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.duties[i].open i e : Did T block.sig).go block rest stack))
    | _, .open_ i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.states[i].open i e : Did T block.sig).go block rest stack))
    | _, .put seat _, e, same, _ =>
      let (d, pools) := Pool.put _ seat e all.pools
      .done ({ all with pools }, .go ((same ▸ d : Did T block.sig).go block rest stack))
    | _, .take seat _, e, same, _ =>
      let (d, pools) := Pool.take _ seat e all.pools
      .done ({ all with pools }, .go ((same ▸ d : Did T block.sig).go block rest stack))

/-- The same with what was worked out when the program started. -/
def At.turnFast (all : Shared P) (epoll : UInt32) (id : Nat) (busy : Bool) (a : At P) : Talk (Shared P × Turn P (At P)) :=
  match a with
  | ⟨_, .exit e, env, stack⟩ => .done (all, match stack.leave ⟨e, env⟩ with | .inl a => .go a | .inr r => .report r)
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    At.turn.node epoll id busy all block (block.left.1.run () env) stack block.op (block.needs.1.run () env) rfl block.whole
@[csimp] theorem At.turn_fast : @At.turn = @At.turnFast := by
  funext T P all epoll id busy a
  match a with
  | ⟨_, .exit _, _, _⟩ => rfl
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    exact (congr (congrArg (fun rest needs => At.turn.node epoll id busy all block rest stack block.op needs rfl block.whole) (block.left.2 env)) (block.needs.2 env)).symm

/-- Goes on until the task waits or ends, or for `n` more nodes. So the machine need not be put together again after each node. -/
def At.turns (epoll : UInt32) (id : Nat) (busy : Bool) : Nat → Shared P → At P → Talk (Shared P × Turn P (At P))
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
  | _, .fn ⟨sig, [], run, _⟩ _, same, _ =>
    have same : sig = block.sig := same
    let (d, _) := run (same ▸ block.needs.1.run () env : Env T sig.needs) ()
    let d : Did T block.sig := same ▸ d
    let way := block.next d.outcome
    go all part way.target (way.soon.1.run d.env env) stack
  | _, .fn f slots, same, _ =>
    let ⟨cells, pools⟩ := all
    let (mine, others) := slots.open cells
    let (d, new) := f.run (same ▸ block.needs.1.run () env : Env T f.sig.needs) mine
    let d : Did T block.sig := same ▸ d
    let way := block.next d.outcome
    go ⟨slots.close new others, pools⟩ part way.target (way.soon.1.run d.env env) stack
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
def At.fast (epoll : UInt32) (id : Nat) (busy : Bool) : Nat → Shared P → (part : Fin P.world.sigs.size) →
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
def At.turnsFast (epoll : UInt32) (id : Nat) (busy : Bool) (n : Nat) (all : Shared P) (a : At P) : Talk (Shared P × Turn P (At P)) :=
  At.fast epoll id busy n all a.part a.target a.env a.stack

theorem At.quick_eq (epoll : UInt32) (id : Nat) (busy : Bool) (all : Shared P) {part : Fin P.world.sigs.size} {Γ : Ctx} {β : Type}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (env : Env T Γ) (stack : Stack P P.world.sigs[part])
    (go : Shared P → (part : Fin P.world.sigs.size) → (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) →
      Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → Talk β) (other : Unit → Talk β)
    (f : Shared P × Turn P (At P) → Talk β) (goes : ∀ all a, f (all, .go a) = go all a.part a.target a.env a.stack)
    {s : Sig} (op : Op P.world (P.world.homes part) s) (same : s = block.sig) (whole : op.wholeTask = true → P.world.sigs[part].outs.isEmpty = true)
    (others : other () = (At.turn.node epoll id busy all block (block.take.run env).2 stack op (same ▸ (block.take.run env).1) same whole).bind f) :
    At.quick all block env stack go other op same whole = (At.turn.node epoll id busy all block (block.take.run env).2 stack op (same ▸ (block.take.run env).1) same whole).bind f := by
  have needs := block.needs.2 env
  have left := block.left.2 env
  cases op with
  | fn g slots =>
    obtain ⟨sig, cells, run, plain⟩ := g
    change sig = block.sig at same
    subst same
    cases cells with
    | nil =>
      cases slots
      simp only [At.quick, At.turn.node, Slots.open, Slots.close, Talk.bind, goes, Did.go, (block.next _).soon.2]
      generalize block.needs.1.run () env = x at needs ⊢
      subst needs; rfl
    | cons =>
      simp only [At.quick, At.turn.node, Talk.bind, goes, Did.go, (block.next _).soon.2]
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
    (others : ∀ r, stack.leave d = .inr r → other () = f (all, .report r)) :
    stack.quick go other d = f (all, match stack.leave d with | .inl a => .go a | .inr r => .report r) := by
  cases stack with
  | bottom => exact d.outcome.elim0
  | job => exact others _ rfl
  | push => simp only [Stack.quick, Stack.leave, goes, Did.go, (Block.next _ _).late.2]
theorem At.fast_eq (epoll : UInt32) (id : Nat) (busy : Bool) (n : Nat) (all : Shared P) (part : Fin P.world.sigs.size)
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
      exact Stack.quick_eq all _ _ f (fun _ => rfl) stack ⟨e, env⟩ fun r h => by simp only [At.turn, h]; rfl
    | node i =>
      simp only [At.fast, ih]
      exact At.quick_eq epoll id busy all ((P.body part).block i) env stack _ _ f (fun _ _ => rfl) _ rfl _ rfl
/-- **What runs does just what `At.turns` says**, and only for that reason the compiler takes it. So all that is proved of `At.turns` in `Tsunagi/Run/Safe.lean` is true of what runs. -/
@[csimp] theorem At.turns_fast : @At.turns = @At.turnsFast := by
  funext T P epoll id busy n all a
  exact (At.fast_eq epoll id busy n all a.part a.target a.env a.stack).symm

end Tsunagi.Core
