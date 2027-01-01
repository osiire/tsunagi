module
public import Tsunagi.Run.Live
public import Tsunagi.Run.Loop
public import Std.Data.HashSet
/-! Runs a typed program: tasks, and the event loop. All of it is one function,
`Machine.step`, which only talks with the kernel. `Tsunagi/Run/Safe.lean` proves what one may rely on. What is
not proved is in the last lines: they make the calls, and take one step after the other. -/

@[expose] public section
namespace Tsunagi.Core

variable {T : Types}
open Linux
variable {P : Prog T}

/-! ## The event loop. Whom it wakes, and how long it sleeps, is in `Tsunagi/Run/Loop.lean`. -/

/-- So many connections are taken at most before the others have their turn again. With only one, many that come at once would wait for as many rounds. -/
def atOnce : Nat := 64

/-- Where jobs, reports and letters lie. -/
abbrev Post (P : Prog T) := Crew (Errand P) (Report P) (Letter P)

/-- What a task waits for that wants a letter, or something of cells. -/
inductive Wanted (P : Prog T)
  | letter (box : UInt32) (queue : Fin P.world.queues.length) (got : P.world.queues[queue].val.den T → Live P)
  | cells (t : Tries P) (got : Did T t.f.sig → Live P)

/-- What programs take as a key is mostly small, or a hash of 64 bits. If one of them is that of an inbox all the same, a task looks once more than it must. -/
def boxKey (box : UInt32) : Nat := 2 ^ 64 + box.toNat
/-- The key of all in a thread that wait for cells. No inbox has this number. -/
def cellsKey : Nat := boxKey 0

/-- Where a task comes from. The program ends when `main` and what the server has begun are over, whatever spawned tasks do then. -/
inductive Whose
  | main
  /-- It began with a connection of the server. -/
  | client
  | spawned
deriving BEq

structure Parked (P : Prog T) where
  /-- Where it goes on. `none`: this is not what it waits for. -/
  go : How → Option (Live P)
  /-- The same for what another thread did. -/
  back : Report P → Option (Live P) := fun _ => none
  /-- The key with which somebody can tell it something. -/
  key : Option Nat := none
  whose : Whose
  /-- If somebody tells it something, it looks there, and goes on only if there is what it wants. -/
  wants : Option (Wanted P) := none

def onEvent (ready timeout told : Live P) : How → Option (Live P)
  | .ready => some ready
  | .late => some timeout
  | .told => some told
/-- What waits for a letter or for cells goes on without one only when it is late. -/
def onLate (late : Option (Live P)) : How → Option (Live P) | .late => late | _ => none
/-- If it can go on in another thread. What is a function cannot: nobody but itself knows what is open in it. -/
def Live.free : Live P → Option { a : At P // a.goes = true }
  | .graph a => if h : a.goes = true then some ⟨a, h⟩ else none
  | .fn .. => none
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
  connection : Handle → Live P
  /-- How the task goes on that wanted to serve. -/
  after_ : Ending → Live P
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
  | first (crew : Post P) (bell : UInt32)
  /-- Its bell rings when it has nothing to do and there is a job, or when a letter has come for one of its tasks. `took`: it has had a job since it has looked at epoll. -/
  | other (crew : Post P) (bell : UInt32) (took : Bool := false)
def Role.bell : Role P → Option UInt32 | .first _ bell | .other _ bell _ => some bell | _ => none
def Role.post : Role P → Option (Post P × UInt32) | .first crew bell | .other crew bell _ => some (crew, bell) | .alone => none
/-- Whether its tasks can go on elsewhere. -/
def Role.shares : Role P → Bool | .other .. => true | _ => false

structure Machine (P : Prog T) where
  epoll : UInt32
  role : Role P
  all : Shared P
  loop : Loop (Parked P) := .empty
  /-- The number of the next wait. So an event that comes late finds nobody. The listener has 0, and the bell 1. -/
  id : Nat := 2
  server : Option (Server P) := none
  /-- The task that runs, and where it comes from. -/
  current : Option (Live P × Whose) := none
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
  /-- How many spawned tasks are here. -/
  extras : Nat := 0

inductive Next (P : Prog T) | go (m : Machine P) | over (left : Store T P.world.pools) | exit (status : UInt8)

/-- What cannot happen as long as the table is right and each number is used once. To go on would lose something that is open. -/
def broken (what : String) : Talk (Next P) := .call (.print s!"Tsunagi: {what}. This is a mistake in Tsunagi.\n".toUTF8) fun _ => .done (.exit 1)

/-- This is done with the others, so there must be some. -/
def Role.with (role : Role P) (f : Post P → UInt32 → Talk (Next P)) : Talk (Next P) := match role.post with
  | some (crew, bell) => f crew bell
  | none => broken "there is no post"


/-- The epoll of this thread forgets all that is open there, and then the call is made that gives it away. -/
def giveAway (epoll : UInt32) (l : List Handle) (c : Call UInt32) (next : Next P) : Talk (Next P) :=
  (unwatch epoll l).bind fun
    | true => .call c fun | .ok _ => .done next | .error _ => broken "a thread cannot take something"
    | false => broken "epoll cannot forget something"

/-- The machine is taken apart here and in the next functions so that its tables can be changed in place. -/
def Machine.settle : Machine P → Report P → Option (Machine P)
  | ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures, came, extras⟩, r =>
    match futures[r.id]? with
    | some .running => some ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures.insert r.id (.done r), came, extras⟩
    | some (.awaited task) => some ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures.insert r.id (.done r), (r.id, task) :: came, extras⟩
    | some .forgotten => if r.did.env.handles.isEmpty then
        some ⟨epoll, role, all, loop, id, server, current, todo, knock, ears, told, futures.erase r.id, came, extras⟩ else none
    | _ => none
/-- An answer came. -/
def Machine.hear (m : Machine P) (r : Report P) : Talk (Next P) := match m.settle r with
  | some m => .done (.go m)
  | none => broken "there is an answer that nobody has asked for"

/-- What becomes of the machine after what its task did. -/
def Machine.take : Machine P → Whose → Turn P (Live P) → Talk (Next P)
  | ⟨epoll, role, all, loop, id, server, _, todo, knock, ears, told, futures, came, extras⟩, whose, turn => match role, turn with
    | .first crew _, .apart job back _ =>
      giveAway epoll job.env.handles (.hand crew (.job job))
        (.go ⟨epoll, role, all, loop.park id never ⟨fun _ => none, Report.give job.part back, none, whose, none⟩, id + 1, server, none, todo, knock, ears, told, futures.insert id (.awaited id), came, extras⟩)
    | .first crew _, .begin job a =>
      giveAway epoll job.env.handles (.hand crew (.job job))
        (.go ⟨epoll, role, all, loop, id + 1, server, some (a, whose), todo, knock, ears, told, futures.insert id .running, came, extras⟩)
    | .other crew _ _, .report r =>
      if r.here then Machine.hear ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩ r else
      giveAway epoll r.did.env.handles (.report crew r)
        (.go ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩)
    | _, turn => match turn with
      | .go a => .done <| .go ⟨epoll, role, all, loop, id, server, some (a, whose), todo, knock, ears, told, futures, came, extras⟩
      | .wait until_ ready timeout => .done <|
        .go ⟨epoll, role, all, loop.park id until_ ⟨onEvent ready timeout timeout, fun _ => none, none, whose, none⟩, id + 1, server, none, todo, knock, ears, told, futures, came, extras⟩
      | .listen until_ key ready heard timeout => .done <|
        .go ⟨epoll, role, all, loop.park id until_ ⟨onEvent ready timeout heard, fun _ => none, some key, whose, none⟩, id + 1, server, none, todo, knock, ears.add key id, told, futures, came, extras⟩
      | .tell key a => .done <|
        match ears[key]? with
        | none => .go ⟨epoll, role, all, loop, id, server.map (·.hears key), some (a, whose), todo, knock, ears, told, futures, came, extras⟩
        | some ids => .go ⟨epoll, role, all, loop, id, server.map (·.hears key), some (a, whose), todo, knock, ears.erase key, ids.fold (fun l i => i :: l) told, futures, came, extras⟩
      -- All others wait now, so they are all there.
      | .count a => .done <|
        .go ⟨epoll, role, all, loop, id, server, some (a (loop.tasks.fold (fun n _ w => if w.task.whose == .client then n + 1 else n) 0), whose), todo, knock, ears, told, futures, came, extras⟩
      | .serve listener most key connection after_ => .done <|
        .go ⟨epoll, role, all, loop, id, some { listener, most, key, connection, after_ }, none, todo, knock, ears, told, futures, came,
          -- From now on the program ends only when the serving does, whoever has begun it.
          if whose == .spawned then extras - 1 else extras⟩
      | .apart _ _ here => .done <| .go ⟨epoll, role, all, loop, id, server, some (here, whose), todo, knock, ears, told, futures, came, extras⟩
      | .report r => Machine.hear ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩ r
      -- Without other threads, or in one of them, it is a task of its own here.
      | .begin job a =>
        let new := Live.graph (job.start true)
        .done <| .go ⟨epoll, role, all, loop.park (id + 1) 0 ⟨onEvent new new new, fun _ => none, none, .main, none⟩, id + 1 + 1, server, some (a, whose), todo, knock, ears, told, futures.insert id .running, came, extras⟩
      | .await future part back => match futures[future]? with
        | some .running => .done <|
          .go ⟨epoll, role, all, loop.park id never ⟨fun _ => none, Report.give part back, none, whose, none⟩, id + 1, server, none, todo, knock, ears, told, futures.insert future (.awaited id), came, extras⟩
        | some (.done r) => match r.give part back with
          | some a => .done <| .go ⟨epoll, role, all, loop, id, server, some (a, whose), todo, knock, ears, told, futures.erase future, came, extras⟩
          | none => broken "an answer is for somebody else"
        | _ => broken "a task waits for nothing"
      | .forget future a => match futures[future]? with
        | some .running => .done <| .go ⟨epoll, role, all, loop, id, server, some (a, whose), todo, knock, ears, told, futures.insert future .forgotten, came, extras⟩
        | some (.done r) => if r.did.env.handles.isEmpty then
            .done <| .go ⟨epoll, role, all, loop, id, server, some (a, whose), todo, knock, ears, told, futures.erase future, came, extras⟩
          else broken "a task forgets something open"
        | _ => broken "a task forgets nothing"
      | .openBox queue most back => role.with fun crew _ => .call (.openBox crew most.toUInt32) fun
        | .ok (box, to) => .done (.go ⟨epoll, role, all, loop, id, server, some (back { fd := box } ⟨queue, to⟩, whose), todo, knock, ears, told, futures, came, extras⟩)
        | .error _ => broken "there is no inbox"
      | .closeBox box a => role.with fun crew _ => .call (.closeBox crew box.fd) fun _ =>
        .done (.go ⟨epoll, role, all, loop, id, server, some (a, whose), todo, knock, ears, told, futures, came, extras⟩)
      | .post to what ok full gone => role.with fun crew _ => .call (.post crew to what) fun n =>
        .done (.go ⟨epoll, role, all, loop, id, server, some (match n with | .ok 0 => ok | .ok 1 => full | _ => gone, whose), todo, knock, ears, told, futures, came, extras⟩)
      | .receive box queue got late self => role.with fun crew bell => .call (.poll crew box.fd) fun
        | .error _ => broken "there is no inbox"
        | .ok (some letter) => match letter.give queue got with
          | some a => .done (.go ⟨epoll, role, all, loop, id, server, some (a, whose), todo, knock, ears, told, futures, came, extras⟩)
          | none => broken "a letter is for somebody else"
        | .ok none => match self.bind Live.free, role.shares && whose != .client with
          -- It goes on in whichever thread has time when there is a letter.
          | some ⟨a, goes⟩, true => giveAway epoll a.handles (.park crew box.fd (.task a goes))
            (.go ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩)
          | _, _ => .call (.expect crew box.fd bell) fun there =>
            .done (.go ⟨epoll, role, all, loop.park id ((late.map (·.1)).getD never) ⟨onLate (late.map (·.2)), fun _ => none, some (boxKey box.fd), whose, some (.letter box.fd queue got)⟩, id + 1, server, none, todo, knock,
              ears.add (boxKey box.fd) id, if there matches .ok false then told else id :: told, futures, came, extras⟩)
      | .when_ t got self => match Shared.place all.common t.slots with
        | none => broken "a cell is not where others can change it"
        | some c => role.with fun crew bell => .call (.attempt c t.f.writes t.once) fun
          | .error _ => broken "nobody can look into a cell"
          | .ok (some d, _) => .done (.go ⟨epoll, role, all, loop, id, server, some (got d, whose), todo, knock, ears, told, futures, came, extras⟩)
          | .ok (none, seen) => match (t.f.late t.needs), self.bind Live.free, role.shares && whose != .client with
            -- As for a letter.
            | none, some ⟨a, goes⟩, true => giveAway epoll a.handles (.parkAt crew c t.f.uses seen (.task a goes))
              (.go ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩)
            | late, _, _ => .call (.watch crew c t.f.uses seen bell) fun there =>
              .done (.go ⟨epoll, role, all, loop.park id ((late.map (·.1)).getD never) ⟨onLate (late.map (got ·.2)), fun _ => none, some cellsKey, whose, some (.cells t got)⟩, id + 1, server, none, todo, knock,
                ears.add cellsKey id, if there matches .ok false then told else id :: told, futures, came, extras⟩)
      | .spawn new a => match if P.stays.getD new.part false then none else role.post, Live.free (.graph new) with
        | some (crew, _), some ⟨b, goes⟩ => giveAway epoll b.handles (.hand crew (.task b goes))
          (.go ⟨epoll, role, all, loop, id, server, some (a, whose), todo, knock, ears, told, futures, came, extras⟩)
        -- Without other threads, or if it uses what only the first one has, it is a task of its own here.
        | _, _ => .done <|
          .go ⟨epoll, role, all, loop.park id 0 ⟨onEvent (.graph new) (.graph new) (.graph new), fun _ => none, none, .spawned, none⟩, id + 1, server, some (a, whose), todo, knock, ears, told, futures, came, extras + 1⟩
      | .finish => .done <|
        .go ⟨epoll, role, all, loop, id, if whose == .client then server.map fun s => { s with live := s.live - 1, paused := false } else server,
          none, todo, knock, ears, told, futures, came, if whose == .spawned then extras - 1 else extras⟩
      | .exit status => .done (.exit status)

/-- One node after the other, but in the graph not without end, so that each step of it is known to end. The same task goes on then: others have their turn only when it waits. -/
def Machine.run : Machine P → Live P × Whose → Talk (Next P)
  | ⟨epoll, role, all, loop, id, server, _, todo, knock, ears, told, futures, came, extras⟩, (a, whose) =>
    (Live.turns epoll id server.isSome all a).bind fun (all, turn) =>
      Machine.take ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩ whose turn

/-- The task goes on that wanted to serve, and has the listener again. Epoll does not look at it any more. -/
def Machine.stop (m : Machine P) (s : Server P) (how : Ending) : Talk (Next P) :=
  .call (.epollCtl m.epoll .change s.listener.fd 0 0) fun _ =>
    .done (.go { m with knock := 0, server := none, current := some (s.after_ how, .main) })

/-- The listener is ready. -/
def Machine.welcome (m : Machine P) (s : Server P) : Talk (Next P) :=
  .call (.accept s.listener.fd) fun
    | .ok fd => .done (.go { m with
        knock := m.knock - 1, server := some { s with live := s.live + 1 }, current := some (s.connection { fd }, .client) })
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
/-- Whoever waits for something from these inboxes looks there. -/
def Machine.heed (m : Machine P) (boxes : List UInt32) : Machine P := boxes.foldl (init := m) fun m box => match m.ears[boxKey box]? with
  | none => m
  | some ids => { m with ears := m.ears.erase (boxKey box), told := ids.fold (fun l i => i :: l) m.told }
def Machine.hearNews (m : Machine P) (crew : Post P) (bell : UInt32) : Talk (Next P) := .call (.news crew bell) fun
  | .ok boxes => .done (.go (m.heed boxes))
  | .error _ => .done (.go m)
/-- The next job, or `none_` if there is none. -/
def Machine.nextJob (m : Machine P) (crew : Post P) (bell : UInt32) (rest : Bool) (none_ : Talk (Next P)) : Talk (Next P) := .call (.nextJob crew bell rest) fun
  | .ok (some e) => .done (.go { m with role := .other crew bell true, current := some (.graph e.at, .spawned) })
  | .ok none => none_
  | .error _ => broken "a thread cannot have jobs"
/-- What other threads have done, if the bell has rung. -/
def Machine.fetch (m : Machine P) (rung : Bool) : Talk (Next P) :=
  match rung, m.role with
  | true, .first crew bell => .call (.reports crew bell) fun
    | .ok l => match m.settleAll l with
      | some m => m.hearNews crew bell
      | none => broken "there is an answer that nobody has asked for"
    | .error _ => m.hearNews crew bell
  -- It has something to do now, so it takes a job at once, or says that the next one is not for it. A bell for news rings on until somebody fetches them.
  | _, .other crew bell _ => m.nextJob crew bell false (if rung then m.hearNews crew bell else .done (.go m))
  | _, _ => .done (.go m)

/-- `rest`: there is nothing that it could do in place of this. -/
def Machine.sleep (m : Machine P) (rest : Bool := true) : Talk (Next P) :=
  .call .now fun before => .call (.epollWait m.epoll (.ofNat (if m.told.isEmpty && rest then m.loop.sleep (orElse 0 before) else 0))) fun ids => .call .now fun now =>
    let ids := (orElse #[] ids).toList
    let (late, loop) := m.loop.late (orElse 0 now)
    Machine.fetch { m with
      loop, knock := if ids.contains 0 then atOnce else 0, told := []
      todo := (ids.filter (· > 1)).map (·, .ready) ++ late.map (·, .late) ++ m.told.map (·, .told) } (ids.contains 1)

/-- The task `n` waits for a letter or for cells, and it may be there now. -/
def Machine.search (m : Machine P) (n : Nat) (key : Option Nat) (whose : Whose) : Wanted P → Talk (Next P)
 | .cells t got => match Shared.place m.all.common t.slots with
  | none => broken "a cell is not where others can change it"
  | some c => m.role.with fun crew bell => .call (.attempt c t.f.writes t.once) fun
    | .error _ => broken "nobody can look into a cell"
    | .ok (some d, _) => .done (.go { m with loop := (m.loop.wake n).2, current := some (got d, whose), ears := match key with | some key => m.ears.drop key n | none => m.ears })
    | .ok (none, seen) => .call (.watch crew c t.f.uses seen bell) fun there =>
      .done (.go { m with ears := m.ears.add cellsKey n, told := if there matches .ok false then m.told else n :: m.told })
 | .letter box queue got => m.role.with fun crew bell => .call (.poll crew box) fun
  | .error _ => broken "there is no inbox"
  | .ok (some letter) => match letter.give queue got with
    | some a => .done (.go { m with loop := (m.loop.wake n).2, current := some (a, whose), ears := match key with | some key => m.ears.drop key n | none => m.ears })
    | none => broken "a letter is for somebody else"
  | .ok none => .call (.expect crew box bell) fun there =>
    .done (.go { m with ears := m.ears.add (boxKey box) n, told := if there matches .ok false then m.told else n :: m.told })

def Machine.step (m : Machine P) : Talk (Next P) :=
  match m with
  | ⟨epoll, role, all, loop, id, server, some task, todo, knock, ears, told, futures, came, extras⟩ =>
    Machine.run ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩ task
  | ⟨epoll, role, all, loop, id, server, none, (n, how) :: todo, knock, ears, told, futures, came, extras⟩ =>
    match loop.tasks[n]?.bind fun w => (w.task.go how).map fun a => (a, w.task.key, w.task.whose) with
    | none => match loop.tasks[n]? with
      | some ⟨_, ⟨_, _, key, whose, some w⟩⟩ => Machine.search ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩ n key whose w
      | _ => .done (.go ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, futures, came, extras⟩)
    | some (a, key, whose) =>
      let ears := match key with | some key => ears.drop key n | none => ears
      .done (.go ⟨epoll, role, all, (loop.wake n).2, id, server, some (a, whose), todo, knock, ears, told, futures, came, extras⟩)
  | ⟨epoll, role, all, loop, id, server, none, [], knock, ears, told, futures, (future, n) :: came, extras⟩ =>
    match futures[future]?, loop.tasks[n]? with
    | some (.done r), some w => match w.task.back r with
      | some a => .done (.go ⟨epoll, role, all, (loop.wake n).2, id, server, some (a, w.task.whose), [], knock, ears, told, futures.erase future, came, extras⟩)
      | none => broken "an answer is for somebody else"
    | _, _ => broken "nobody waits for an answer"
  | m => match m.server with
    | some s => if s.stopping then m.stop s .told else if 0 < m.knock && s.live < s.most then m.welcome s else m.look.bind Machine.sleep
    | none => match m.role with
      | .other crew bell took => work m crew bell took
      | _ => if m.loop.tasks.isEmpty && m.futures.isEmpty then .done (.over m.all.pools) else
        -- Only what somebody has spawned is left, and waits. Linux closes what it has.
        if m.loop.tasks.size ≤ m.extras && m.futures.isEmpty then .done (.exit 0) else m.look.bind Machine.sleep
where
  /-- A thread that does jobs takes the next one. If it has tasks that wait for something, epoll has its turn after each job. -/
  work (m : Machine P) (crew : Post P) (bell : UInt32) (took : Bool) : Talk (Next P) :=
    if took && !m.loop.tasks.isEmpty then Machine.sleep { m with role := .other crew bell false } false else
    m.nextJob crew bell m.told.isEmpty m.sleep

/-- The first node of the program. -/
def Prog.start (P : Prog T) : At P :=
  let entry := (P.body P.main).entry
  let needs : Env T P.world.sigs[P.main].needs := P.plain ▸ mainEnv P.far
  ⟨P.main, entry.target, entry.fits.run needs, P.plain ▸ .bottom⟩

/-- Starts `n` more threads. `none`: it cannot be done. -/
def hire {α : Type u} (duty : Duty) (a : α) : Nat → Talk (Option α)
  | 0 => .done (some a)
  | n + 1 => .call (.thread duty) fun | .ok _ => hire duty a n | .error _ => .done none

/-- `start` is `P.start`, perhaps as a function. `duty` is what the other threads do, see `Prog.other`. -/
def Prog.boot (P : Prog T) (start : Live P) (cells : Cells P) (duty : Post P → Duty) : Talk (Option (Machine P)) :=
  .call .epollCreate fun
    | .error _ => .done none
    | .ok epoll =>
      let m (role : Role P) : Machine P := { epoll, role, all := cells.start, current := some (start, .main) }
      if P.threads = 0 then .done (some (m .alone)) else
      .call (.crew (Errand P) (Report P) (Letter P)) fun
        | .error _ => .done none
        | .ok (crew, bell) => .call (.epollCtl epoll .add bell 1 1) fun
          | .error _ => .done none
          | .ok _ => hire (duty crew) (m (.first crew bell)) P.threads

/-- Another thread begins with nothing to do. It uses only the cells that are `common`: `RawProg.common` looks after that. -/
def Prog.other (P : Prog T) (cells : Cells P) (crew : Post P) : Talk (Option (Machine P)) :=
  .call .epollCreate fun
    | .error _ => .done none
    | .ok epoll => .call (.enlist crew) fun
      | .error _ => .done none
      | .ok bell => .call (.epollCtl epoll .add bell 1 1) fun
        | .error _ => .done none
        | .ok _ => .done (some { epoll, role := .other crew bell, all := cells.start })

/-! What is not proved: this, `Tsunagi/Linux/Sys.lean` and `Tsunagi/Linux/sys.c`. -/

/-- Makes the calls, and takes one step after the other. A machine may hold functions that say what comes next, so it is too large to be the result of something in `IO`. -/
partial def drive : Talk (Next P) → IO Unit
  | .call c next => do drive (next (← c.run))
  | .done (.go m) => drive m.step
  | .done (.over _) => return
  | .done (.exit status) => IO.Process.exit status
def driveAll (else_ : IO Unit) : Talk (Option (Machine P)) → IO Unit
  | .call c next => do driveAll else_ (next (← c.run))
  | .done (some m) => drive m.step
  | .done none => else_

unsafe def keepUnsafe {α : Type u} (a : α) : BaseIO Unit := discard (Runtime.markPersistent (unsafeCast a : NonScalar))
/-- Nobody counts any more who uses `a`, and it stays until the program ends. No other thread may have it yet. -/
@[implemented_by keepUnsafe] def keep {α : Type u} (_ : α) : BaseIO Unit := return

def Prog.run (P : Prog T) (cells : Env T P.world.cells) (start : Live P := .graph P.start) : IO Unit := do
  -- All threads look at the program at each step. If they counted that, they would wait for each other all the time.
  keep P
  let common ← if P.common.contains true then match ← (Call.common cells).run with | .ok c => pure (some c) | .error _ => throw (.userError "there is no memory") else pure none
  let cells : Cells P := ⟨cells, common⟩
  let duty (crew : Post P) : Duty := ⟨discard (driveAll
    -- Its jobs would never be done.
    (discard (IO.eprintln "Linux gives no epoll for a thread" *> IO.Process.exit 1 : IO Unit).toBaseIO) (P.other cells crew)).toBaseIO⟩
  driveAll (throw (.userError "Linux gives no epoll, or no threads")) (P.boot start cells duty)

end Tsunagi.Core
