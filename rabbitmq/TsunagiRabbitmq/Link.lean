module
public import TsunagiRabbitmq.Messages
public import Std.Data.HashMap
public import Tsunagi.Linux.Spec
/-! A connection to RabbitMQ without anything open: what came goes into `Link.feed`, and `Link.next` says what to do now, which is to send, to wait, or to end. All times are milliseconds of the same clock.

RabbitMQ and we both say something at least every few seconds (heartbeats). So a connection that is broken without a word, as when a cable is pulled, is noticed too: nothing that waits goes past that moment, which is proved here (`Link.next_waits`). -/

@[expose] public section
namespace Tsunagi.rmq
open big

/-- Where RabbitMQ is, and who we are there. -/
structure Server where
  /-- A name or an IP address. Without TLS it must be this computer. -/
  host : String
  /-- Most often 5672, and 5671 over TLS. -/
  port : Nat
  /-- More of them, each with its port, such as the other computers of a cluster. `stay` takes them in turn. -/
  others : List (String × Nat) := []
  user : String
  password : String
  /-- The virtual host. -/
  space : String := "/"
  /-- What RabbitMQ shows for this connection to whoever looks after it. -/
  name : String := ""
  /-- In seconds. Both sides say something at least that often, and whoever hears nothing for twice as long takes the connection for broken. If RabbitMQ wants it shorter, it is shorter. -/
  heartbeat : Nat := 10
  /-- Where we send to. They are made, or looked for, each time that we connect. -/
  exchanges : List Exchange := []
  /-- What we receive from. They are made too, or looked for. -/
  queues : List Queue := []
  /-- The most bytes in a message. RabbitMQ 4 takes no more than 16 MiB if nobody has told it to. -/
  messageMost : Nat := 16777216
  /-- Whose certificates count. Only over TLS, and there it must be said. -/
  trust : Option Linux.Trust := none

/-- Why RabbitMQ has ended a connection. -/
structure Problem where
  /-- Such as 403 for a wrong password, 530 for a virtual host that is not there, and 320 if RabbitMQ is being stopped. 0: it gives us nothing more from a queue, or something in `Server` cannot be, and `text` says what. -/
  code : Nat
  /-- For people. -/
  text : String
  deriving Repr, DecidableEq, Inhabited

inductive End
  /-- We wanted it. -/
  | closed
  | refused (problem : Problem)
  | failed (why : String)

inductive Stage
  /-- We have said that we speak AMQP. -/
  | begun
  /-- And who we are. -/
  | asked
  /-- And which virtual host we want. -/
  | chosen
  /-- And which exchanges and queues. -/
  | making
  /-- And that we want what is in them. -/
  | joining
  | open
  /-- We have said that we go. -/
  | leaving
  deriving DecidableEq

/-- A message of which not all is here yet. -/
structure Half where
  received : Received
  /-- How long the body is, if that is known. -/
  size : Option Nat := none
/-- Messages that nobody has taken yet, the oldest first in `front`, and then from the end of `back` on. -/
structure Inbox where
  front : List Received := []
  back : List Received := []

structure Link where
  server : Server
  /-- No other connection has the same. -/
  key : Nat := 0
  stage : Stage := .begun
  /-- What came and is no whole frame yet. -/
  came : ByteArray := .empty
  out : ByteArray := .empty
  /-- When something last came, and when we last sent something. -/
  heard : Nat
  said : Nat
  /-- How long each side may be silent. -/
  beat : Nat := 10000
  /-- Until when all has to be done that is not `open`. -/
  limit : Nat
  /-- The longest frame, and the highest channel. -/
  frameMost : Nat := 131072
  channelMost : Nat := 2047
  /-- RabbitMQ takes nothing to publish for now, for this reason, such as a full disk. -/
  blocked : Option String := none
  /-- What RabbitMQ says of itself. -/
  about : Table := []
  /-- What RabbitMQ has to answer before the connection is `open`, in this order: the channel, and which answer. -/
  expected : List (Nat × Nat × Nat) := []
  /-- The number of the next message, and the lowest that may still have no answer. RabbitMQ counts them too, from 1. -/
  next_ : Nat := 1
  lowest : Nat := 1
  /-- Whose they are: a ticket, and which one of those that belong to it. -/
  waiting : Std.HashMap Nat (Nat × Nat) := ∅
  /-- What has become of some, until somebody takes it. -/
  settled : List (Nat × Nat × Fate) := []
  half : Option Half := none
  inbox : Std.HashMap String Inbox := ∅
  /-- We want no more messages. -/
  stopped : Bool := false
  over : Option End := none

/-! ## What we say -/

/-- A method on channel 0, which is for the connection itself. -/
def method : Nat → Nat → ByteArray → ByteArray := methodOn 0
def heartbeat : ByteArray := frame 8 0 .empty
def preface : ByteArray := ⟨#[0x41, 0x4d, 0x51, 0x50, 0, 0, 9, 1]⟩

/-- What we can do, so that RabbitMQ tells us. The first one lets it say that a password is wrong; else it would only go. -/
def abilities : Table := ["authentication_failure_close", "connection.blocked", "publisher_confirms", "consumer_cancel_notify", "basic.nack"].map (·, true)
/-- Who we are. `none`: a name is too long. -/
def startOk (s : Server) : Option ByteArray := do
  let about ← Table.written (("product", "Tsunagi") :: ("capabilities", .table abilities) :: if s.name.isEmpty then [] else [("connection_name", s.name)])
  return method 10 11 (about ++ (← short "PLAIN") ++ long ("\x00" ++ s.user ++ "\x00" ++ s.password).toUTF8 ++ (← short "en_US"))
def openHost (s : Server) : Option ByteArray := (short s.space).map fun name => method 10 40 (name ++ ⟨#[0, 0]⟩)
def closeOk : ByteArray := method 10 51 .empty
def goodbye : ByteArray := method 10 50 (number2 200 ++ ⟨#[7]⟩ ++ "goodbye".toUTF8 ++ number4 0)

/-- A channel, on which RabbitMQ says of each message whether it has it (`confirm.select`), the exchanges and the queues, and what is answered to that. -/
def setUp (s : Server) : Option (ByteArray × List (Nat × Nat × Nat)) := do
  let exchanges ← s.exchanges.mapM (·.written 1)
  let queues ← s.queues.mapM (·.written 1)
  let answers : List (Nat × Nat) := [(20, 11), (85, 11)] ++ (exchanges.map fun _ => (40, 11)) ++ queues.flatMap (·.2)
  return (queues.foldl (fun out (b, _) => out ++ b) (exchanges.foldl (· ++ ·) (methodOn 1 20 10 ⟨#[0]⟩ ++ methodOn 1 85 10 ⟨#[0]⟩)),
    answers.map (1, ·))
/-- An older RabbitMQ takes these arguments, says nothing, and does not wait. -/
def tooOld (about : Table) (s : Server) : Option String :=
  let version := about.text "version"
  let new := match version.splitOn "." with | major :: minor :: _ => (major.toNat?.getD 0, minor.toNat?.getD 0) | _ => (0, 0)
  if new.1 > 4 || new.1 == 4 && new.2 ≥ 3 then none else
  (s.queues.find? fun q => q.make && q.retryAfter > 0).map fun q => s!"{q.name}: retryAfter needs RabbitMQ 4.3, and this is {version}"
/-- Another channel for what comes. It is asked for when all is made: RabbitMQ does not keep to an order between channels. -/
def join (s : Server) : Option (ByteArray × List (Nat × Nat × Nat)) := do
  let l ← (s.queues.zipIdx).mapM fun (q, i) => q.consumed 2 i
  let answers : List (Nat × Nat) := [(20, 11)] ++ l.flatMap fun _ => [(60, 11), (60, 21)]
  return (l.foldl (· ++ ·) (methodOn 2 20 10 ⟨#[0]⟩), answers.map (2, ·))

/-- What is wrong with it before anybody is asked. -/
def Server.wrong (s : Server) : Option String :=
  if s.user.contains '\x00' || s.password.contains '\x00' then some "there is a zero in the user or the password" else
  if s.heartbeat == 0 || s.heartbeat > 600 then some "a heartbeat is between 1 and 600 seconds" else
  if (openHost s).isNone then some "the name of the virtual host is too long" else
  if s.exchanges.any (·.name.isEmpty) then some "an exchange needs a name" else
  if let some why := s.queues.findSome? (·.wrong) then some why else
  if let some (e, q) := s.queues.findSome? fun q => (if q.make then q.bindings else []).findSome? fun (e, _) => if s.exchanges.any (·.name == e) then none else some (e, q.name) then some s!"{q}: the exchange {e} is not in Server.exchanges" else
  if (s.queues.map (·.name)).eraseDups.length != s.queues.length then some "a queue is there twice" else
  if (setUp s).isNone || (join s).isNone then some "a name or an argument of an exchange or a queue is too long" else none

/-- How long all may take until the connection is open, and until it is closed. -/
def beginMost : Nat := 10000
def leaveMost : Nat := 5000
def Link.start (server : Server) (key now : Nat) : Link := { server, key, out := preface, heard := now, said := now, limit := now + beginMost }

/-! ## What came -/

def Link.stop (l : Link) (e : End) : Link := { l with over := l.over.or (some e) }
/-- Something is wrong. But if we have said that we go, nobody needs to know how it ended. -/
def Link.fail (l : Link) (why : String) : Link := l.stop (if l.stage = .leaving then .closed else .failed why)
def strange : String := "the server does not speak as RabbitMQ does"
/-- The less of the two, where 0 means that there is no limit. -/
def lesser (theirs ours : Nat) : Nat := if theirs == 0 then ours else min theirs ours

/-- A method on channel 0. -/
def Link.method (l : Link) (b : ByteArray) : Link :=
  if b.size < 4 then l.fail strange else
  match number2At b 0, number2At b 2, l.stage with
  | 10, 10, .begun =>
    match (tableAt b 6).bind fun (about, i) => (longAt b i).map fun (ways, _) => (about, String.fromUTF8Lossy ways) with
    | none => l.fail strange
    | some (about, ways) =>
      if b[4]! != 0 || b[5]! != 9 then l.fail "the server speaks another version of AMQP" else
      if !(ways.splitOn " ").contains "PLAIN" then l.fail "the server takes no password (PLAIN)" else
      match startOk l.server with
      | none => l.fail "a name is too long"
      | some data => { l with stage := .asked, about, out := l.out ++ data }
  | 10, 20, .asked => l.fail "the server wants to know who we are in a way that is not here"
  | 10, 30, .asked =>
    if b.size < 12 then l.fail strange else
    let channelMost := lesser (number2At b 4) l.channelMost
    let frameMost := lesser (number4At b 6) l.frameMost
    let beat := lesser (number2At b 10) l.server.heartbeat
    -- The standard says that nobody may want less.
    if frameMost < 4096 then l.fail strange else
    match openHost l.server with
    | none => l.fail "the name of the virtual host is too long"
    | some data => { l with stage := .chosen, channelMost, frameMost, beat := 1000 * beat, out := l.out ++ rmq.method 10 31 (number2 channelMost ++ number4 frameMost ++ number2 beat) ++ data }
  | 10, 41, .chosen =>
    if let some why := tooOld l.about l.server then l.stop (.refused { code := 0, text := why }) else match setUp l.server with
    | none => l.fail "a name is too long"
    | some (data, expected) => { l with stage := .making, out := l.out ++ data, expected }
  | 10, 50, _ =>
    if b.size < 6 then l.fail strange else
    match shortAt b 6 with
    | none => l.fail strange
    -- Both may go at the same moment.
    | some (text, _) =>
      let l : Link := { l with out := l.out ++ closeOk }
      l.stop (if l.stage = .leaving then .closed else .refused { code := number2At b 4, text })
  | 10, 51, .leaving => l.stop .closed
  | 10, 60, .open | 10, 60, .making | 10, 60, .joining => match shortAt b 4 with | some (why, _) => { l with blocked := some why } | none => l.fail strange
  | 10, 61, .open | 10, 61, .making | 10, 61, .joining => { l with blocked := none }
  -- What was on the way when we said that we go.
  | _, _, .leaving => l
  | _, _, _ => l.fail strange

/-! ### The channel for sending -/

def Link.settleOne (fate : Fate) (l : Link) (n : Nat) : Link := match l.waiting[n]? with
  | none => l
  | some (ticket, i) =>
    let { waiting, settled, .. } := l
    let l := { l with waiting := ∅, settled := [] }
    { l with waiting := waiting.erase n, settled := (ticket, i, fate) :: settled }
/-- RabbitMQ has said what became of these. -/
def Link.settle (l : Link) (numbers : List Nat) (fate : Fate) : Link := numbers.foldl (Link.settleOne fate) l

/-- **An answer decides nothing about a message that it does not name:** that one goes on to wait. -/
theorem Link.settle_others (fate : Fate) (k : Nat) : (numbers : List Nat) → (l : Link) → k ∉ numbers → (l.settle numbers fate).waiting[k]? = l.waiting[k]?
  | [], _, _ => rfl
  | n :: rest, l, h => by
    simp only [List.mem_cons, not_or] at h
    have ih := Link.settle_others fate k rest (l.settleOne fate n) h.2
    simp only [Link.settle, List.foldl_cons] at ih ⊢
    rw [ih]
    unfold Link.settleOne
    split
    · rfl
    · simp [Std.HashMap.getElem?_erase, Ne.symm h.1]
/-- **And whoever hears of a fate has sent one of those that the answer names,** which had none yet. -/
theorem Link.settle_named (fate : Fate) (x : Nat × Nat × Fate) : (numbers : List Nat) → (l : Link) → x ∈ (l.settle numbers fate).settled →
    x ∈ l.settled ∨ x.2.2 = fate ∧ ∃ n ∈ numbers, l.waiting[n]? = some (x.1, x.2.1)
  | [], _, h => .inl h
  | n :: rest, l, h => by
    have ih := Link.settle_named fate x rest (l.settleOne fate n) (by simpa only [Link.settle, List.foldl_cons] using h)
    unfold Link.settleOne at ih
    split at ih
    · rcases ih with a | ⟨e, m, i, w⟩
      · exact .inl a
      · exact .inr ⟨e, m, .tail _ i, w⟩
    · rename_i ticket j found
      rcases ih with a | ⟨e, m, i, w⟩
      · rcases List.mem_cons.1 a with rfl | a
        · exact .inr ⟨rfl, n, .head _, found⟩
        · exact .inl a
      · refine .inr ⟨e, m, .tail _ i, ?_⟩
        simp only [Std.HashMap.getElem?_erase] at w
        split at w
        · simp at w
        · exact w

/-- `basic.ack` and `basic.nack`. -/
def Link.answer (l : Link) (b : ByteArray) (fate : Fate) : Link :=
  if b.size < 13 then l.fail strange else
  let tag := number8At b 4; let multiple := b[12]! % 2 == 1
  if tag ≥ l.next_ || (tag == 0 && !multiple) then l.fail strange else
  -- 0 means all.
  let tag := if tag == 0 then l.next_ - 1 else tag
  let l := l.settle (named l.lowest tag multiple) fate
  if multiple then { l with lowest := max l.lowest (tag + 1) } else l

/-! ### Messages that come -/

/-- Nobody has looked at it. This is no failure for RabbitMQ (from 4.3 on). -/
def giveBack (tag : Nat) : ByteArray := methodOn 2 60 120 (number8 tag ++ ⟨#[2]⟩)
/-- All of a message is here. If we want none any more, it goes back. -/
def Link.arrive (l : Link) (m : Received) : Link :=
  if l.stopped then { l with out := l.out ++ giveBack m.tag } else
  let { inbox, .. } := l
  let l := { l with inbox := ∅ }
  { l with inbox := inbox.alter m.queue fun i => let i := i.getD {}; some { i with back := m :: i.back } }
/-- `basic.deliver` -/
def Link.deliver (l : Link) (b : ByteArray) : Link :=
  if l.half.isSome then l.fail strange else
  match (do
    let (mark, i) ← shortAt b 4
    let queue ← mark.toNat?.bind (l.server.queues[·]?)
    if i + 9 > b.size then none
    let (exchange, j) ← shortAt b (i + 9)
    let (key, _) ← shortAt b j
    return { message := { exchange, key, id := "", body := .empty }, queue := queue.name, again := b[i + 8]! % 2 == 1, failures := 0, tag := number8At b i : Received }) with
  | none => l.fail strange
  | some received => { l with half := some { received } }
/-- The head of a message, or a piece of its body. -/
def Link.content (l : Link) (kind : UInt8) (b : ByteArray) : Link :=
  let { half, .. } := l
  let l := { l with half := none }
  match half with
  | none => l.fail strange
  | some { received, size := none } =>
    if kind != 2 || b.size < 14 then l.fail strange else
    let size := number8At b 4
    -- RabbitMQ itself never has larger ones.
    if number2At b 0 != 60 || size > 536870912 then l.fail strange else
    match propertiesAt b 12 received.message with
    | none => l.fail strange
    | some message =>
      let received := { received with message, failures := failuresIn message.headers }
      if size == 0 then l.arrive received else { l with half := some { received, size := some size } }
  | some { received, size := some size } =>
    if kind != 3 then l.fail strange else
    let { message, queue, again, failures, tag } := received
    let { body, .. } := message
    let message := { message with body := .empty }
    let body := body ++ b
    let received : Received := { message := { message with body }, queue, again, failures, tag }
    if received.message.body.size > size then l.fail strange else
    if received.message.body.size == size then l.arrive received else { l with half := some { received, size := some size } }

def Link.channel (l : Link) (channel : Nat) (kind : UInt8) (b : ByteArray) : Link :=
  -- What still comes to us goes back by itself when the connection ends.
  if channel == 2 && l.stage = .leaving then l else
  if channel == 2 && kind != 1 then l.content kind b else
  if kind != 1 || b.size < 4 then l.fail strange else
  match channel, number2At b 0, number2At b 2 with
  | 1, 60, 80 => l.answer b .accepted
  | 1, 60, 120 => l.answer b (.refused "RabbitMQ could not take it")
  | 2, 60, 60 => l.deliver b
  -- The queue is gone, or somebody has not said for half an hour what became of a message.
  | 2, 60, 30 => match (shortAt b 4).bind fun (mark, _) => mark.toNat?.bind (l.server.queues[·]?) with
    | none => l.fail strange
    | some q =>
      let l : Link := { l with out := l.out ++ goodbye }
      l.stop (.refused { code := 0, text := s!"no more comes from the queue {q.name}: it was removed, or a message was worked on for too long" })
  | 2, 60, 31 => if l.stopped then l else l.fail strange
  -- It has closed the channel, for example since an exchange is of another kind. Without it we need no connection.
  | _, 20, 40 => if b.size < 6 then l.fail strange else match shortAt b 6 with
    | none => l.fail strange
    | some (text, _) =>
      let l : Link := { l with out := l.out ++ methodOn channel 20 41 .empty ++ goodbye }
      l.stop (if l.stage = .leaving then .closed else .refused { code := number2At b 4, text })
  | _, group, number => match l.expected with
    | next :: rest =>
      if next != (channel, group, number) then l.fail strange else
      let l := { l with expected := rest }
      if !rest.isEmpty then l else
      if l.stage = .making && !l.server.queues.isEmpty && !l.stopped then match join l.server with
        | none => l.fail "a name is too long"
        | some (data, expected) => { l with stage := .joining, out := l.out ++ data, expected }
      else if l.stage = .leaving then l else { l with stage := .open }
    | [] => if l.stage = .leaving then l else l.fail strange

def Link.frame (l : Link) (kind : UInt8) (channel : Nat) (b : ByteArray) : Link :=
  if channel == 1 && !(l.stage matches .begun | .asked | .chosen) || channel == 2 && (l.stage matches .joining | .open | .leaving) then l.channel channel kind b else
  if channel != 0 then l.fail strange else
  if kind == 1 then l.method b else
  if kind == 8 && b.size == 0 then l else l.fail strange

/-- All whole frames from `i` on. -/
def Link.frames (b : ByteArray) : (fuel i : Nat) → Link → Link
  | 0, _, l => l
  | fuel + 1, i, l =>
    if l.over.isSome then l else
    match take b i l.frameMost with
    | .part => { l with came := b.extract i b.size }
    | .tooLong | .bad => l.fail strange
    | .frame kind channel body next => Link.frames b fuel next (l.frame kind channel body)

def Link.feed (l : Link) (data : ByteArray) (now : Nat) : Link :=
  if l.over.isSome then l else
  let b := l.came ++ data
  let l := { l with came := .empty, heard := now }
  -- Whoever does not speak our version answers with its own, and goes.
  if l.stage = .begun && b.size ≥ 4 && b.extract 0 4 == preface.extract 0 4 then l.fail "the server speaks another version of AMQP" else
  l.frames b (b.size / 8 + 1) 0

/-! ## What to do -/

inductive Do
  | send (data : ByteArray)
  /-- Until something comes, but no longer than this. -/
  | wait (until_ : Nat)
  | over

/-- From when on the connection counts as broken. -/
def Link.last (l : Link) : Nat := if l.stage = .open then l.heard + 2 * l.beat else l.limit
/-- When it is our turn to say something, if there is nothing else to say. -/
def Link.turn (l : Link) : Nat := l.said + l.beat / 2
def Link.late (l : Link) : Link := l.fail (if l.stage = .open then "the server has fallen silent" else "the server has not answered in time")

def Link.next (l : Link) (now : Nat) : Do × Link :=
  if l.over.isSome then (if l.out.size == 0 then .over else .send l.out, { l with out := .empty }) else
  if l.last ≤ now then (.over, l.late) else
  if l.out.size != 0 then (.send l.out, { l with out := .empty, said := now }) else
  if l.stage = .open then
    if l.turn ≤ now then (.send heartbeat, { l with said := now }) else (.wait (min l.turn l.last), l)
  else (.wait l.last, l)

/-- Whether there is nothing to do now but to wait. -/
def Link.rests (l : Link) (now : Nat) : Bool := (l.next now).1 matches .wait _

/-- **Nobody waits past the moment when the connection counts as broken, nor past our own turn to say something.** -/
theorem Link.next_waits (l : Link) (now until_ : Nat) (h : (l.next now).1 = .wait until_) : now < until_ ∧ until_ ≤ l.last ∧ (l.stage = .open → until_ ≤ l.turn) := by
  unfold Link.next at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · split at h
          · simp at h
          · simp only [Do.wait.injEq] at h; omega
        · rename_i no _
          simp only [Do.wait.injEq] at h
          exact ⟨by omega, by omega, fun o => absurd o (by assumption)⟩

/-- **When that moment has come, it is over,** whatever there is to send. -/
theorem Link.next_late (l : Link) (now : Nat) (still : l.over = none) (h : l.last ≤ now) : (l.next now).1 = .over ∧ (l.next now).2.over.isSome := by
  simp [Link.next, still, h, Link.late, Link.fail, Link.stop]

/-- Whether RabbitMQ would take a message now. Not much may pile up here. -/
def Link.ready (l : Link) : Bool := l.stage = .open && l.over.isNone && l.blocked.isNone && l.out.size < 1000000
/-- Sends a message, which is number `i` of those of a ticket. What RabbitMQ would close the channel for is not sent, as all others would lose it too. -/
def Link.publish (l : Link) (ticket i : Nat) (m : Message) : Link :=
  let refuse (why : String) : Link := { l with settled := (ticket, i, .refused why) :: l.settled }
  if !m.exchange.isEmpty && !l.server.exchanges.any (·.name == m.exchange) then refuse s!"the exchange {m.exchange} is not in Server.exchanges" else
  if m.body.size > l.server.messageMost then refuse s!"a message of {m.body.size} bytes, and no more than {l.server.messageMost} are allowed" else
  match m.written 1 l.frameMost with
  | .error why => refuse why
  | .ok data =>
    -- They are taken out meanwhile, so that nothing large is copied.
    let { out, waiting, next_, .. } := l
    let l := { l with out := .empty, waiting := ∅ }
    { l with out := out ++ data, waiting := waiting.insert next_ (ticket, i), next_ := next_ + 1 }
/-- Nobody will say any more what became of the others. -/
def Link.orphans (l : Link) : List (Nat × Nat × Fate) :=
  let why := match l.over with | some (.failed why) => why | some (.refused p) => s!"{p.code} {p.text}" | _ => "the connection was closed"
  l.settled ++ l.waiting.toList.map fun (_, ticket, i) => (ticket, i, .unknown why)

/-- Whether RabbitMQ would still hear what became of a message. While it answers for one queue, there may be messages from another one. -/
def Link.hears (l : Link) : Bool := l.over.isNone && (l.stage matches .joining | .open)
/-- The oldest message that nobody has taken yet, and the others. -/
def Inbox.take (i : Inbox) : Option (Received × Inbox) := match i.front with
  | m :: front => some (m, { i with front })
  | [] => match i.back.reverse with
    | m :: front => some (m, { front })
    | [] => none
/-- The same for a queue. When the connection has ended, it is no longer ours. -/
def Link.first (l : Link) (queue : String) : Option (Received × Inbox) := if !l.hears then none else l.inbox[queue]?.bind (·.take)
/-- Puts back what is left of it. -/
def Link.keep (l : Link) (queue : String) (rest : Inbox) : Link :=
  let { inbox, .. } := l
  let l := { l with inbox := ∅ }
  { l with inbox := inbox.insert queue rest }

/-- Which message of which connection. -/
structure Ref where
  key : Nat
  tag : Nat
inductive Verdict | done | again | dead deriving DecidableEq
def Verdict.written (tag : Nat) : Verdict → ByteArray
  | .done => methodOn 2 60 80 (number8 tag ++ ⟨#[0]⟩)
  -- Not `basic.nack`: since RabbitMQ 4.3 that does not count as a failure, and a message that nobody can use would come back for ever.
  | .again => methodOn 2 60 90 (number8 tag ++ ⟨#[1]⟩)
  | .dead => methodOn 2 60 90 (number8 tag ++ ⟨#[0]⟩)
/-- Tells RabbitMQ what became of a message. `false`: the connection over which it came is gone, and RabbitMQ gives it to somebody again. -/
def Link.judge (l : Link) (ref : Ref) (v : Verdict) : Bool × Link :=
  if ref.key != l.key || !l.hears then (false, l) else (true, { l with out := l.out ++ v.written ref.tag })
/-- **Nothing is ever said about a message of an earlier connection.** Its number may be that of another message now, and RabbitMQ would forget that one. -/
theorem Link.judge_old (l : Link) (ref : Ref) (v : Verdict) (h : ref.key ≠ l.key) : l.judge ref v = (false, l) := by simp [Link.judge, h]

/-- We want no more messages, and give back those that nobody has taken. -/
def Link.stopReceiving (l : Link) : Link :=
  if l.stopped then l else
  let l := { l with stopped := true }
  if !(l.stage matches .open | .joining) then l else
  let cancels := (List.range l.server.queues.length).filterMap fun i => (short (toString i)).map fun mark => methodOn 2 60 30 (mark ++ ⟨#[0]⟩)
  let back := l.inbox.toList.flatMap fun (_, i) => (i.front ++ i.back.reverse).map fun m => giveBack m.tag
  { l with out := (cancels ++ back).foldl (· ++ ·) l.out, inbox := ∅ }

/-- We go. What was not open yet just ends. -/
def Link.leave (l : Link) (now : Nat) : Link :=
  match l.stage with
  | .open => { l with stage := .leaving, limit := now + leaveMost, out := l.out ++ goodbye }
  | .leaving => l
  | _ => l.stop .closed

end Tsunagi.rmq
