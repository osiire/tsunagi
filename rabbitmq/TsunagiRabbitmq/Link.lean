module
public import TsunagiRabbitmq.Messages
public import Std.Data.HashMap
public import Tsunagi.Linux.Spec
/-! A connection to RabbitMQ without anything open: what came goes into `Link.feed`, and `Link.next` says what to do now, which is to send, to wait, or to end. All times are milliseconds of the same clock.

RabbitMQ and we both say something at least every few seconds (heartbeats). So a connection that is broken without a word, as when a cable is pulled, is noticed too: nothing that waits goes past that moment, which is proved here (`Link.next_waits`). -/

@[expose] public section
namespace Tsunagi.rabbitmq
open big

/-- Where RabbitMQ is, and who we are there. -/
structure Server where
  /-- A name or an IP address. Without TLS it must be this computer. -/
  host : String
  /-- Most often 5672, and 5671 over TLS. -/
  port : Nat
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
  /-- The most bytes in a message. RabbitMQ 4 takes no more than 16 MiB if nobody has told it to. -/
  messageMost : Nat := 16777216
  /-- Whose certificates count. Only over TLS, and there it must be said. -/
  trust : Option Linux.Trust := none

/-- Why RabbitMQ has ended a connection. -/
structure Problem where
  /-- Such as 403 for a wrong password, 530 for a virtual host that is not there, and 320 if RabbitMQ is being stopped. -/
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
  /-- And which exchanges. -/
  | making
  | open
  /-- We have said that we go. -/
  | leaving
  deriving DecidableEq

structure Link where
  server : Server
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
  /-- What RabbitMQ has to answer before the connection is `open`, in this order. -/
  expected : List (Nat × Nat) := []
  /-- The number of the next message, and the lowest that may still have no answer. RabbitMQ counts them too, from 1. -/
  next_ : Nat := 1
  lowest : Nat := 1
  /-- Whose they are: a ticket, and which one of those that belong to it. -/
  waiting : Std.HashMap Nat (Nat × Nat) := ∅
  /-- What has become of some, until somebody takes it. -/
  settled : List (Nat × Nat × Fate) := []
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

/-- A channel, on which RabbitMQ says of each message whether it has it (`confirm.select`), and the exchanges. -/
def setUp (s : Server) : Option ByteArray := do
  let l ← s.exchanges.mapM (·.written 1)
  return l.foldl (· ++ ·) (methodOn 1 20 10 ⟨#[0]⟩ ++ methodOn 1 85 10 ⟨#[0]⟩)

/-- What is wrong with it before anybody is asked. -/
def Server.wrong (s : Server) : Option String :=
  if s.user.contains '\x00' || s.password.contains '\x00' then some "there is a zero in the user or the password" else
  if s.heartbeat == 0 || s.heartbeat > 600 then some "a heartbeat is between 1 and 600 seconds" else
  if (openHost s).isNone then some "the name of the virtual host is too long" else
  if s.exchanges.any (·.name.isEmpty) then some "an exchange needs a name" else
  if (setUp s).isNone then some "the name or an argument of an exchange is too long" else none

/-- How long all may take until the connection is open, and until it is closed. -/
def beginMost : Nat := 10000
def leaveMost : Nat := 5000
def Link.start (server : Server) (now : Nat) : Link := { server, out := preface, heard := now, said := now, limit := now + beginMost }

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
    | some data => { l with stage := .chosen, channelMost, frameMost, beat := 1000 * beat, out := l.out ++ rabbitmq.method 10 31 (number2 channelMost ++ number4 frameMost ++ number2 beat) ++ data }
  | 10, 41, .chosen => match setUp l.server with
    | none => l.fail "the name or an argument of an exchange is too long"
    | some data => { l with stage := .making, out := l.out ++ data, expected := [(20, 11), (85, 11)] ++ l.server.exchanges.map fun _ => (40, 11) }
  | 10, 50, _ =>
    if b.size < 6 then l.fail strange else
    match shortAt b 6 with
    | none => l.fail strange
    -- Both may go at the same moment.
    | some (text, _) =>
      let l : Link := { l with out := l.out ++ closeOk }
      l.stop (if l.stage = .leaving then .closed else .refused { code := number2At b 4, text })
  | 10, 51, .leaving => l.stop .closed
  | 10, 60, .open | 10, 60, .making => match shortAt b 4 with | some (why, _) => { l with blocked := some why } | none => l.fail strange
  | 10, 61, .open | 10, 61, .making => { l with blocked := none }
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

def Link.channel (l : Link) (kind : UInt8) (b : ByteArray) : Link :=
  if kind != 1 || b.size < 4 then l.fail strange else
  match number2At b 0, number2At b 2 with
  | 60, 80 => l.answer b .accepted
  | 60, 120 => l.answer b (.refused "RabbitMQ could not take it")
  -- It has closed the channel, for example since an exchange is of another kind. Without it we need no connection.
  | 20, 40 => if b.size < 6 then l.fail strange else match shortAt b 6 with
    | none => l.fail strange
    | some (text, _) =>
      let l : Link := { l with out := l.out ++ methodOn 1 20 41 .empty ++ goodbye }
      l.stop (if l.stage = .leaving then .closed else .refused { code := number2At b 4, text })
  | group, number => match l.expected with
    | next :: rest => if next != (group, number) then l.fail strange else { l with expected := rest, stage := if rest.isEmpty && l.stage = .making then .open else l.stage }
    | [] => if l.stage = .leaving then l else l.fail strange

def Link.frame (l : Link) (kind : UInt8) (channel : Nat) (b : ByteArray) : Link :=
  if channel == 1 && !(l.stage matches .begun | .asked | .chosen) then l.channel kind b else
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

/-- We go. What was not open yet just ends. -/
def Link.leave (l : Link) (now : Nat) : Link :=
  match l.stage with
  | .open => { l with stage := .leaving, limit := now + leaveMost, out := l.out ++ goodbye }
  | .leaving => l
  | _ => l.stop .closed

end Tsunagi.rabbitmq
