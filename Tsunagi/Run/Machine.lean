module
public import Tsunagi.Check.Typed
public import Tsunagi.Run.Loop
public import Std.Data.HashSet
public import Tsunagi.Run.Carry
public import Tsunagi.Linux.Sys
/-! Runs a typed program: calls of parts, tasks, and the event loop. All of it is one function,
`Machine.step`, which only talks with the kernel. `Tsunagi/Run/Safe.lean` proves what one may rely on. What is
not proved is in the last lines: they make the calls, and take one step after the other. -/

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

/-- What one node did to its task. -/
inductive Turn (P : Prog T)
  | go (a : At P)
  | wait (until_ : Nat) (ready timeout : At P)
  | listen (until_ : Nat) (key : Nat) (ready told timeout : At P)
  | tell (key : Nat) (a : At P)
  | serve (listener : Handle) (most : Nat) (key : Option Nat) (connection : Handle → At P) (after_ : Ending → At P)
  | count (a : Nat → At P)
  | split (here new : At P)
  /-- Another thread does `job`, and `back` says how the task goes on. Until then it has only what the job does not have.
  `here`: without other threads. -/
  | apart (job : Job P) (back : Report P → Option (At P)) (here : At P)
  | report (r : Report P)
  /-- The same, and the task goes on. The number of the job is that of the future. -/
  | begin (job : Job P) (a : At P)
  | await (id : Nat) (back : Report P → Option (At P))
  | forget (id : Nat) (a : At P)
  | finish
  | exit (status : UInt8)

/-- Runs one node. -/
def At.turn (all : Shared P) (epoll : UInt32) (id : Nat) (busy : Bool) (a : At P) :
    Talk (Shared P × Turn P) :=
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
      (op.wholeTask = true → (P.world.sigs[part]'part.2).outs.isEmpty = true) → Talk (Shared P × Turn P)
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
        (fun r => if h : r.part = callee then some ((same ▸ (h ▸ r.did : Did T P.world.sigs[callee]) : Did T block.sig).go block rest stack) else none)
        ⟨callee, entry.target, entry.fits.run e, .push part block rest same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack⟩)
    | _, .begin callee goes _, e, same, _ =>
      .done (all, .begin ⟨id, callee, goes, e⟩ ((same ▸ (⟨(0 : Fin 1), id, ()⟩ : Did T (P.world.sigs[callee].beginning callee)) : Did T block.sig).go block rest stack))
    | _, .await callee _ _, (ticket, _), same, _ =>
      .done (all, .await ticket fun r => if h : r.part = callee then
        some ((same ▸ (h ▸ r.did : Did T P.world.sigs[callee]).awaited callee : Did T block.sig).go block rest stack) else none)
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
def At.turnFast (all : Shared P) (epoll : UInt32) (id : Nat) (busy : Bool) (a : At P) : Talk (Shared P × Turn P) :=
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
def At.turns (epoll : UInt32) (id : Nat) (busy : Bool) : Nat → Shared P → At P → Talk (Shared P × Turn P)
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
    Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → Talk (Shared P × Turn P)
  | 0, all, part, target, env, stack => At.turn all epoll id busy ⟨part, target, env, stack⟩
  | n + 1, all, part, .exit e, env, stack =>
    stack.quick (fun part target env stack => At.fast epoll id busy n all part target env stack) (fun _ => At.turn all epoll id busy ⟨part, .exit e, env, stack⟩) ⟨e, env⟩
  | n + 1, all, part, .node i, env, stack =>
    let block := (P.body part).block i
    At.quick all block env stack (fun all part target env stack => At.fast epoll id busy n all part target env stack)
      (fun _ => (At.turn all epoll id busy ⟨part, .node i, env, stack⟩).bind fun
        | (all, .go a) => At.fast epoll id busy n all a.part a.target a.env a.stack
        | out => .done out) block.op rfl block.whole
def At.turnsFast (epoll : UInt32) (id : Nat) (busy : Bool) (n : Nat) (all : Shared P) (a : At P) : Talk (Shared P × Turn P) :=
  At.fast epoll id busy n all a.part a.target a.env a.stack

theorem At.quick_eq (epoll : UInt32) (id : Nat) (busy : Bool) (all : Shared P) {part : Fin P.world.sigs.size} {Γ : Ctx} {β : Type}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (env : Env T Γ) (stack : Stack P P.world.sigs[part])
    (go : Shared P → (part : Fin P.world.sigs.size) → (target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length) →
      Env T (there (P.body part).ctxs P.world.sigs[part].outs target) → Stack P P.world.sigs[part] → Talk β) (other : Unit → Talk β)
    (f : Shared P × Turn P → Talk β) (goes : ∀ all a, f (all, .go a) = go all a.part a.target a.env a.stack)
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
    (f : Shared P × Turn P → Talk β) (goes : ∀ a, f (all, .go a) = go a.part a.target a.env a.stack) {s : Sig} (stack : Stack P s) (d : Did T s)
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
    let f : Shared P × Turn P → Talk (Shared P × Turn P) := fun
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

/-! ## The event loop. Whom it wakes, and how long it sleeps, is in `Tsunagi/Run/Loop.lean`. -/

/-- So many connections are taken at most before the others have their turn again. With only one, many that come at once would wait for as many rounds. -/
def atOnce : Nat := 64

/-- How a wait ended. -/
inductive How | ready | late | told

structure Parked (P : Prog T) where
  /-- Where it goes on. `none`: this is not what it waits for. -/
  go : How → Option (At P)
  /-- The same for what another thread did. -/
  back : Report P → Option (At P) := fun _ => none
  /-- The key with which somebody can tell it something. -/
  key : Option Nat := none
  /-- Whether it began with a connection of the server. -/
  counts : Bool

def onEvent (ready timeout told : At P) : How → Option (At P)
  | .ready => some ready
  | .late => some timeout
  | .told => some told
/-- Another thread is never late: it takes as long as it takes. In milliseconds, this is after the end of the world. -/
def never : Nat := 2 ^ 62

/-- What became of something that a task has asked for and not yet taken. -/
inductive Future (P : Prog T)
  | running
  /-- The task with this number waits for it. -/
  | awaited (task : Nat)
  /-- What is open in it belongs to nobody else. -/
  | done (r : Report P)
  /-- Nobody wants to know. The program does not end before it is done. -/
  | forgotten
abbrev Futures (P : Prog T) := Std.HashMap Nat (Future P)

/-- Who waits with which key. -/
abbrev Ears := Std.HashMap Nat (Std.HashSet Nat)
def Ears.add (e : Ears) (key id : Nat) : Ears := e.alter key fun ids => some ((ids.getD ∅).insert id)
def Ears.drop (e : Ears) (key id : Nat) : Ears := e.alter key fun
  | some ids => let ids := ids.erase id; if ids.isEmpty then none else some ids
  | none => none

structure Server (P : Prog T) where
  listener : Handle
  most : Nat
  /-- Who says `tell` with it ends the serving. -/
  key : Option Nat
  connection : Handle → At P
  /-- How the task goes on that wanted to serve. -/
  after_ : Ending → At P
  /-- Somebody has said that it is to end. -/
  stopping : Bool := false
  live : Nat := 0
  /-- `accept` failed, and may work again when a task is over. -/
  paused : Bool := false
  /-- Whether epoll looks at the listener. -/
  listens : Bool := true

/-- Somebody has said `tell` with this key. -/
def Server.hears (key : Nat) (s : Server P) : Server P := if s.key == some key then { s with stopping := true } else s

/-- The threads of a program: one that has everything, and others that only do jobs. Each has a `Machine` of its own. -/
inductive Role (P : Prog T)
  | alone
  /-- The first thread, if there are others. The bell rings when there is a report. -/
  | first (crew : Crew (Job P) (Report P)) (bell : UInt32)
  | other (crew : Crew (Job P) (Report P))
def Role.bell : Role P → Option UInt32 | .first _ bell => some bell | _ => none

structure Machine (P : Prog T) where
  epoll : UInt32
  role : Role P
  all : Shared P
  loop : Loop (Parked P) := .empty
  /-- The number of the next wait. So an event that comes late finds nobody. The listener has 0, and the bell 1. -/
  id : Nat := 2
  server : Option (Server P) := none
  /-- The task that runs, and whether it began with a connection of the server. -/
  current : Option (At P × Bool) := none
  /-- Who runs next, and how the wait ended. -/
  todo : List (Nat × How) := []
  /-- Somebody wants to connect, and so many may still be taken in this round. -/
  knock : Nat := 0
  ears : Ears := ∅
  /-- Whom somebody has told something. They run in the next round, so that nobody else has to wait for ever. -/
  told : List Nat := []
  /-- All that other threads do for this one, or tasks for each other. -/
  futures : Futures P := ∅
  /-- What is done and awaited: its number, and that of the task. -/
  came : List (Nat × Nat) := []

inductive Next (P : Prog T) | go (m : Machine P) | over (left : Store T P.world.pools) | exit (status : UInt8)

/-- What cannot happen as long as the table is right and each number is used once. To go on would lose something that is open. -/
def broken (what : String) : Talk (Next P) := .call (.print s!"Tsunagi: {what}. This is a mistake in Tsunagi.\n".toUTF8) fun _ => .done (.exit 1)

/-- The epoll of this thread forgets all that is open there, and then the call is made that gives it away. -/
def giveAway (epoll : UInt32) (l : List Handle) (c : Call UInt32) (next : Next P) : Talk (Next P) :=
  (unwatch epoll l).bind fun
    | true => .call c fun | .ok _ => .done next | .error _ => broken "a thread cannot take something"
    | false => broken "epoll cannot forget something"

/-- The machine is taken apart here and in the next functions so that its tables can be changed in place. -/
def Machine.settle : Machine P → Report P → Option (Machine P)
  | ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures, came⟩, r =>
    match futures[r.id]? with
    | some .running => some ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures.insert r.id (.done r), came⟩
    | some (.awaited task) => some ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures.insert r.id (.done r), (r.id, task) :: came⟩
    | some .forgotten => if r.did.env.handles.isEmpty then
        some ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures.erase r.id, came⟩ else none
    | _ => none
/-- An answer came. -/
def Machine.hear (m : Machine P) (r : Report P) : Talk (Next P) := match m.settle r with
  | some m => .done (.go m)
  | none => broken "there is an answer that nobody has asked for"

/-- What becomes of the machine after what its task did. `counts`: the task began with a connection of the server. -/
def Machine.take : Machine P → Bool → Turn P → Talk (Next P)
  | ⟨epoll, role, all, loop, id, server, _, todo, knock, ears, told, futures, came⟩, counts, turn => match role, turn with
    | .first crew _, .apart job back _ =>
      giveAway epoll job.env.handles (.hand crew job)
        (.go ⟨epoll, role, all, loop.park id never ⟨fun _ => none, back, none, counts⟩, id + 1, server, none, todo, knock, ears, told, futures.insert id (.awaited id), came⟩)
    | .first crew _, .begin job a =>
      giveAway epoll job.env.handles (.hand crew job)
        (.go ⟨epoll, role, all, loop, id + 1, server, some (a, counts), todo, knock, ears, told, futures.insert id .running, came⟩)
    | .other crew, .report r =>
      if r.here then Machine.hear ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came⟩ r else
      giveAway epoll r.did.env.handles (.report crew r)
        (.go ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came⟩)
    | _, turn => match turn with
      | .go a => .done <| .go ⟨epoll, role, all, loop, id, server, some (a, counts), todo, knock, ears, told, futures, came⟩
      | .wait until_ ready timeout => .done <|
        .go ⟨epoll, role, all, loop.park id until_ ⟨onEvent ready timeout timeout, fun _ => none, none, counts⟩, id + 1, server, none, todo, knock, ears, told, futures, came⟩
      | .listen until_ key ready heard timeout => .done <|
        .go ⟨epoll, role, all, loop.park id until_ ⟨onEvent ready timeout heard, fun _ => none, some key, counts⟩, id + 1, server, none, todo, knock, ears.add key id, told, futures, came⟩
      | .tell key a => .done <|
        match ears[key]? with
        | none => .go ⟨epoll, role, all, loop, id, server.map (·.hears key), some (a, counts), todo, knock, ears, told, futures, came⟩
        | some ids => .go ⟨epoll, role, all, loop, id, server.map (·.hears key), some (a, counts), todo, knock, ears.erase key, ids.fold (fun l i => i :: l) told, futures, came⟩
      -- The new task waits for nothing, so it runs as soon as this one waits.
      | .split here new => .done <|
        .go ⟨epoll, role, all, loop.park id 0 ⟨onEvent new new new, fun _ => none, none, false⟩, id + 1, server, some (here, counts), todo, knock, ears, told, futures, came⟩
      -- All others wait now, so they are all there.
      | .count a => .done <|
        .go ⟨epoll, role, all, loop, id, server, some (a (loop.tasks.fold (fun n _ w => if w.task.counts then n + 1 else n) 0), counts), todo, knock, ears, told, futures, came⟩
      | .serve listener most key connection after_ => .done <|
        .go ⟨epoll, role, all, loop, id, some { listener, most, key, connection, after_ }, none, todo, knock, ears, told, futures, came⟩
      | .apart _ _ here => .done <| .go ⟨epoll, role, all, loop, id, server, some (here, counts), todo, knock, ears, told, futures, came⟩
      | .report r => Machine.hear ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came⟩ r
      -- Without other threads, or in one of them, it is a task of its own here.
      | .begin job a =>
        let new := job.start true
        .done <| .go ⟨epoll, role, all, loop.park (id + 1) 0 ⟨onEvent new new new, fun _ => none, none, false⟩, id + 1 + 1, server, some (a, counts), todo, knock, ears, told, futures.insert id .running, came⟩
      | .await future back => match futures[future]? with
        | some .running => .done <|
          .go ⟨epoll, role, all, loop.park id never ⟨fun _ => none, back, none, counts⟩, id + 1, server, none, todo, knock, ears, told, futures.insert future (.awaited id), came⟩
        | some (.done r) => match back r with
          | some a => .done <| .go ⟨epoll, role, all, loop, id, server, some (a, counts), todo, knock, ears, told, futures.erase future, came⟩
          | none => broken "an answer is for somebody else"
        | _ => broken "a task waits for nothing"
      | .forget future a => match futures[future]? with
        | some .running => .done <| .go ⟨epoll, role, all, loop, id, server, some (a, counts), todo, knock, ears, told, futures.insert future .forgotten, came⟩
        | some (.done r) => if r.did.env.handles.isEmpty then
            .done <| .go ⟨epoll, role, all, loop, id, server, some (a, counts), todo, knock, ears, told, futures.erase future, came⟩
          else broken "a task forgets something open"
        | _ => broken "a task forgets nothing"
      | .finish => .done <|
        .go ⟨epoll, role, all, loop, id, if counts then server.map fun s => { s with live := s.live - 1, paused := false } else server,
          none, todo, knock, ears, told, futures, came⟩
      | .exit status => .done (.exit status)

/-- One node after the other, but not without end: a task that only calculates comes back here. -/
def Machine.run : Machine P → At P × Bool → Talk (Next P)
  | ⟨epoll, role, all, loop, id, server, _, todo, knock, ears, told, futures, came⟩, (a, counts) =>
    (At.turns epoll id server.isSome 1000 all a).bind fun (all, turn) =>
      Machine.take ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came⟩ counts turn

/-- The task goes on that wanted to serve, and has the listener again. Epoll does not look at it any more. -/
def Machine.stop (m : Machine P) (s : Server P) (how : Ending) : Talk (Next P) :=
  .call (.epollCtl m.epoll .change s.listener.fd 0 0) fun _ =>
    .done (.go { m with knock := 0, server := none, current := some (s.after_ how, false) })

/-- The listener is ready. -/
def Machine.welcome (m : Machine P) (s : Server P) : Talk (Next P) :=
  .call (.accept s.listener.fd) fun
    | .ok fd => .done (.go { m with
        knock := m.knock - 1, server := some { s with live := s.live + 1 }, current := some (s.connection { fd }, true) })
    | .error e =>
      if acceptAgain.contains e then .done (.go { m with knock := 0 }) else
      if s.live > 0 then .done (.go { m with knock := 0, server := some { s with paused := true } }) else
      m.stop s (.failed (.of e))

/-- Epoll looks at the listener as long as there is room for another task. -/
def Machine.look (m : Machine P) : Talk (Machine P) :=
  match m.server with
  | none => .done m
  | some s =>
    let listens := !s.paused && s.live < s.most
    if listens == s.listens then .done m else
    .call (.epollCtl m.epoll .change s.listener.fd (if listens then 1 else 0) 0) fun _ =>
      .done { m with server := some { s with listens } }

def orElse {α} (a : α) : Except UInt32 α → α | .ok a => a | .error _ => a

def Machine.settleAll (m : Machine P) : List (Report P) → Option (Machine P)
  | [] => some m
  | r :: l => (m.settle r.arrived).bind (·.settleAll l)
/-- What other threads have done, if the bell has rung. -/
def Machine.fetch (m : Machine P) (rung : Bool) : Talk (Next P) :=
  match rung, m.role with
  | true, .first crew bell => .call (.reports crew bell) fun
    | .ok l => match m.settleAll l with
      | some m => .done (.go m)
      | none => broken "there is an answer that nobody has asked for"
    | .error _ => .done (.go m)
  | _, _ => .done (.go m)

def Machine.sleep (m : Machine P) : Talk (Next P) :=
  .call .now fun before => .call (.epollWait m.epoll (.ofNat (if m.told.isEmpty then m.loop.sleep (orElse 0 before) else 0))) fun ids => .call .now fun now =>
    let ids := (orElse #[] ids).toList
    let (late, loop) := m.loop.late (orElse 0 now)
    Machine.fetch { m with
      loop, knock := if ids.contains 0 then atOnce else 0, told := []
      todo := (ids.filter (· > 1)).map (·, .ready) ++ late.map (·, .late) ++ m.told.map (·, .told) } (ids.contains 1)

def Machine.step (m : Machine P) : Talk (Next P) :=
  match m with
  | ⟨epoll, role, all, loop, id, server, some task, todo, knock, ears, told, futures, came⟩ =>
    Machine.run ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came⟩ task
  | ⟨epoll, role, all, loop, id, server, none, (n, how) :: todo, knock, ears, told, futures, came⟩ =>
    match loop.tasks[n]?.bind fun w => (w.task.go how).map fun a => (a, w.task.key, w.task.counts) with
    | none => .done (.go ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came⟩)
    | some (a, key, counts) =>
      let ears := match key with | some key => ears.drop key n | none => ears
      .done (.go ⟨epoll, role, all, (loop.wake n).2, id, server, some (a, counts), todo, knock, ears, told, futures, came⟩)
  | ⟨epoll, role, all, loop, id, server, none, [], knock, ears, told, futures, (future, n) :: came⟩ =>
    match futures[future]?, loop.tasks[n]? with
    | some (.done r), some w => match w.task.back r with
      | some a => .done (.go ⟨epoll, role, all, (loop.wake n).2, id, server, some (a, w.task.counts), [], knock, ears, told, futures.erase future, came⟩)
      | none => broken "an answer is for somebody else"
    | _, _ => broken "nobody waits for an answer"
  | m => match m.server with
    | some s => if s.stopping then m.stop s .told else if 0 < m.knock && s.live < s.most then m.welcome s else m.look.bind Machine.sleep
    | none => if m.loop.tasks.isEmpty && m.futures.isEmpty then idle m else m.look.bind Machine.sleep
where
  /-- There is no task any more, and nothing that one has asked for. A thread that does jobs waits for the next one. -/
  idle (m : Machine P) : Talk (Next P) := match m.role with
    | .other crew => .call (.nextJob crew) fun
      | .ok job => .done (.go { m with current := some (job.arrived.start false, false) })
      | .error _ => .done (.over m.all.pools)
    | _ => .done (.over m.all.pools)

/-- The first node of the program. -/
def Prog.start (P : Prog T) : At P :=
  let entry := (P.body P.main).entry
  let needs : Env T P.world.sigs[P.main].needs := P.plain ▸ mainEnv P.far
  ⟨P.main, entry.target, entry.fits.run needs, P.plain ▸ .bottom⟩

/-- Starts `n` more threads. `none`: it cannot be done. -/
def hire {α : Type} (duty : Duty) (a : α) : Nat → Talk (Option α)
  | 0 => .done (some a)
  | n + 1 => .call (.thread duty) fun | .ok _ => hire duty a n | .error _ => .done none

/-- `duty` is what the other threads do, see `Prog.other`. -/
def Prog.boot (P : Prog T) (cells : Env T P.world.cells) (duty : Crew (Job P) (Report P) → Duty) : Talk (Option (Machine P)) :=
  .call .epollCreate fun
    | .error _ => .done none
    | .ok epoll =>
      let m (role : Role P) : Machine P := { epoll, role, all := { cells, pools := .empty _ }, current := some (P.start, false) }
      if P.threads = 0 then .done (some (m .alone)) else
      .call (.crew (Job P) (Report P)) fun
        | .error _ => .done none
        | .ok (crew, bell) => .call (.epollCtl epoll .add bell 1 1) fun
          | .error _ => .done none
          | .ok _ => hire (duty crew) (m (.first crew bell)) P.threads

/-- Another thread begins with nothing to do. It has cells of its own, which nobody uses: `RawProg.problems` looks after that. -/
def Prog.other (P : Prog T) (cells : Env T P.world.cells) (crew : Crew (Job P) (Report P)) : Talk (Option (Machine P)) :=
  .call .epollCreate fun
    | .error _ => .done none
    | .ok epoll => .done (some { epoll, role := .other crew, all := { cells, pools := .empty _ } })

/-! What is not proved: this, `Tsunagi/Linux/Sys.lean` and `Tsunagi/Linux/sys.c`. -/

partial def Machine.drive (m : Machine P) : IO Unit := do
  match ← m.step.run with
  | .go m => m.drive
  | .over _ => return
  | .exit status => IO.Process.exit status

unsafe def keepUnsafe {α : Type u} (a : α) : BaseIO Unit := discard (Runtime.markPersistent (unsafeCast a : NonScalar))
/-- Nobody counts any more who uses `a`, and it stays until the program ends. No other thread may have it yet. -/
@[implemented_by keepUnsafe] def keep {α : Type u} (_ : α) : BaseIO Unit := return

def Prog.run (P : Prog T) (cells : Env T P.world.cells) : IO Unit := do
  -- All threads look at the program at each step. If they counted that, they would wait for each other all the time.
  keep P
  let duty (crew : Crew (Job P) (Report P)) : Duty := ⟨do
    match ← (P.other cells crew).run with
    | some m => discard m.drive.toBaseIO
    -- Its jobs would never be done.
    | none => discard (IO.eprintln "Linux gives no epoll for a thread" *> IO.Process.exit 1 : IO Unit).toBaseIO⟩
  match ← (P.boot cells duty).run with
  | some m => m.drive
  | none => throw (.userError "Linux gives no epoll, or no threads")

end Tsunagi.Core
