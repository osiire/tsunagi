module
public import Tsunagi.Check.Typed
public import Tsunagi.Run.Loop
public import Std.Data.HashSet
public import Tsunagi.Run.Perform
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
  | push {s : Sig} {Γ : Ctx} (part : Fin P.world.sigs.size)
      (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
      (same : s = block.sig) (whole : s.outs.isEmpty = true → P.world.sigs[part].outs.isEmpty = true) (below : Stack P.world.sigs[part]) : Stack s

/-- Where a task is, and what it has there. -/
structure At where
  part : Fin P.world.sigs.size
  target : Target (P.body part).ctxs.size P.world.sigs[part].outs.length
  env : Env T (there (P.body part).ctxs P.world.sigs[part].outs target)
  stack : Stack P P.world.sigs[part]

variable {P}

def Did.go {part : Fin P.world.sigs.size} {Γ : Ctx}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
    (stack : Stack P P.world.sigs[part]) (d : Did T block.sig) : At P :=
  let edge := block.next d.outcome
  ⟨part, edge.target, edge.fits.run ((d.env.rename block.name).join rest), stack⟩

/-- Returns from a part. The main graph has no exits. -/
def Stack.leave : {s : Sig} → Stack P s → Did T s → At P
  | _, .bottom, d => d.outcome.elim0
  | _, .push _ block rest same _ below, d => (same ▸ d : Did T block.sig).go block rest below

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
  | serve (listener : Handle) (most : Nat) (connection : Handle → At P) (err : Reason → At P)
  | split (here new : At P)
  | finish
  | exit (status : UInt8)

/-- Runs one node. -/
def At.turn (all : Shared P) (epoll : UInt32) (id : Nat) (busy : Bool) (a : At P) :
    Talk (Shared P × Turn P) :=
  match a with
  | ⟨_, .exit e, env, stack⟩ => .done (all, .go (stack.leave ⟨e, env⟩))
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
      | .serve listener most connection err => .serve listener most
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
    | _, .make i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.states[i].make i e : Did T block.sig).go block rest stack))
    | _, .open_ i _, e, same, _ =>
      .done (all, .go ((same ▸ P.world.states[i].open i e : Did T block.sig).go block rest stack))
    | _, .put seat _, e, same, _ =>
      let (d, pools) := Pool.put _ seat e all.pools
      .done ({ all with pools }, .go ((same ▸ d : Did T block.sig).go block rest stack))
    | _, .take seat _, e, same, _ =>
      let (d, pools) := Pool.take _ seat e all.pools
      .done ({ all with pools }, .go ((same ▸ d : Did T block.sig).go block rest stack))

/-! ## The event loop. Whom it wakes, and how long it sleeps, is in `Tsunagi/Run/Loop.lean`. -/

structure Parked (P : Prog T) where
  ready : At P
  timeout : At P
  /-- Where it goes on if somebody tells it, and the key. -/
  told : Option (Nat × At P) := none
  /-- Whether it began with a connection of the server. -/
  counts : Bool

/-- How a wait ended. -/
inductive How | ready | late | told

def Parked.go (p : Parked P) : How → At P
  | .ready => p.ready
  | .late => p.timeout
  | .told => match p.told with | some (_, a) => a | none => p.timeout

/-- Who waits with which key. -/
abbrev Ears := Std.HashMap Nat (Std.HashSet Nat)
def Ears.add (e : Ears) (key id : Nat) : Ears := e.alter key fun ids => some ((ids.getD ∅).insert id)
def Ears.drop (e : Ears) (key id : Nat) : Ears := e.alter key fun
  | some ids => let ids := ids.erase id; if ids.isEmpty then none else some ids
  | none => none

structure Server (P : Prog T) where
  listener : Handle
  most : Nat
  connection : Handle → At P
  err : Reason → At P
  live : Nat := 0
  /-- `accept` failed, and may work again when a task is over. -/
  paused : Bool := false
  /-- Whether epoll looks at the listener. -/
  listens : Bool := true

structure Machine (P : Prog T) where
  epoll : UInt32
  all : Shared P
  loop : Loop (Parked P) := .empty
  /-- The number of the next wait. So an event that comes late finds nobody. The listener has 0. -/
  id : Nat := 1
  server : Option (Server P) := none
  /-- The task that runs, and whether it began with a connection of the server. -/
  current : Option (At P × Bool) := none
  /-- Who runs next, and how the wait ended. -/
  todo : List (Nat × How) := []
  /-- Somebody wants to connect. -/
  knock : Bool := false
  ears : Ears := ∅
  /-- Whom somebody has told something. They run in the next round, so that nobody else has to wait for ever. -/
  told : List Nat := []

inductive Next (P : Prog T) | go (m : Machine P) | over (left : Store T P.world.pools) | exit (status : UInt8)

/-- The machine is taken apart here and in the next functions so that its tables can be changed in place. -/
def Machine.run : Machine P → At P × Bool → Talk (Next P)
  | ⟨epoll, all, loop, id, server, _, todo, knock, ears, told⟩, (a, counts) =>
    (a.turn all epoll id server.isSome).bind fun (all, turn) => .done <| match turn with
      | .go a => .go ⟨epoll, all, loop, id, server, some (a, counts), todo, knock, ears, told⟩
      | .wait until_ ready timeout =>
        .go ⟨epoll, all, loop.park id until_ ⟨ready, timeout, none, counts⟩, id + 1, server, none, todo, knock, ears, told⟩
      | .listen until_ key ready heard timeout =>
        .go ⟨epoll, all, loop.park id until_ ⟨ready, timeout, some (key, heard), counts⟩, id + 1, server, none, todo, knock, ears.add key id, told⟩
      | .tell key a =>
        match ears[key]? with
        | none => .go ⟨epoll, all, loop, id, server, some (a, counts), todo, knock, ears, told⟩
        | some ids => .go ⟨epoll, all, loop, id, server, some (a, counts), todo, knock, ears.erase key, ids.fold (fun l i => i :: l) told⟩
      -- The new task waits for nothing, so it runs as soon as this one waits.
      | .split here new =>
        .go ⟨epoll, all, loop.park id 0 ⟨new, new, none, false⟩, id + 1, server, some (here, counts), todo, knock, ears, told⟩
      | .serve listener most connection err =>
        .go ⟨epoll, all, loop, id, some { listener, most, connection, err }, none, todo, knock, ears, told⟩
      | .finish =>
        .go ⟨epoll, all, loop, id, if counts then server.map fun s => { s with live := s.live - 1, paused := false } else server,
          none, todo, knock, ears, told⟩
      | .exit status => .exit status

/-- The listener is ready. -/
def Machine.welcome (m : Machine P) (s : Server P) : Talk (Next P) :=
  .call (.accept s.listener.fd) fun
    | .ok fd => .done (.go { m with
        knock := false, server := some { s with live := s.live + 1 }, current := some (s.connection { fd }, true) })
    | .error e =>
      if acceptAgain.contains e then .done (.go { m with knock := false }) else
      if s.live > 0 then .done (.go { m with knock := false, server := some { s with paused := true } }) else
      .call (.epollCtl m.epoll .change s.listener.fd 0 0) fun _ =>
        .done (.go { m with knock := false, server := none, current := some (s.err (.of e), false) })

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

def Machine.sleep (m : Machine P) : Talk (Next P) :=
  .call .now fun before => .call (.epollWait m.epoll (.ofNat (if m.told.isEmpty then m.loop.sleep (orElse 0 before) else 0))) fun ids => .call .now fun now =>
    let ids := (orElse #[] ids).toList
    let (late, loop) := m.loop.late (orElse 0 now)
    .done (.go { m with
      loop, knock := ids.contains 0, todo := (ids.filter (· != 0)).map (·, .ready) ++ late.map (·, .late) ++ m.told.map (·, .told), told := [] })

def Machine.step (m : Machine P) : Talk (Next P) :=
  match m with
  | ⟨epoll, all, loop, id, server, some task, todo, knock, ears, told⟩ =>
    Machine.run ⟨epoll, all, loop, id, server, none, todo, knock, ears, told⟩ task
  | ⟨epoll, all, loop, id, server, none, (n, how) :: todo, knock, ears, told⟩ =>
    let (found, loop) := loop.wake n
    let ears := match found with | some ⟨_, _, some (key, _), _⟩ => ears.drop key n | _ => ears
    .done (.go ⟨epoll, all, loop, id, server, found.map fun p => (p.go how, p.counts), todo, knock, ears, told⟩)
  | m => match m.knock, m.server with
    | true, some s => m.welcome s
    | _, server => if server.isNone && m.loop.tasks.isEmpty then .done (.over m.all.pools) else m.look.bind Machine.sleep

/-- The first node of the program. -/
def Prog.start (P : Prog T) : At P :=
  let entry := (P.body P.main).entry
  let needs : Env T P.world.sigs[P.main].needs := P.plain ▸ mainEnv P.far
  ⟨P.main, entry.target, entry.fits.run needs, P.plain ▸ .bottom⟩

def Prog.boot (P : Prog T) (cells : Env T P.world.cells) : Talk (Option (Machine P)) :=
  .call .epollCreate fun
    | .ok epoll => .done (some { epoll, all := { cells, pools := .empty _ }, current := some (P.start, false) })
    | .error _ => .done none

/-! What is not proved: this, `Tsunagi/Linux/Sys.lean` and `Tsunagi/Linux/sys.c`. -/

partial def Machine.drive (m : Machine P) : IO Unit := do
  match ← m.step.run with
  | .go m => m.drive
  | .over _ => return
  | .exit status => IO.Process.exit status

def Prog.run (P : Prog T) (cells : Env T P.world.cells) : IO Unit := do
  match ← (P.boot cells).run with
  | some m => m.drive
  | none => throw (.userError "no epoll")

end Tsunagi.Core
