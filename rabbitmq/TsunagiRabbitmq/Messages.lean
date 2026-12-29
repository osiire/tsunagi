module
public import TsunagiRabbitmq.Words
/-! Messages and exchanges, and how they are written. -/

@[expose] public section
namespace Tsunagi.rabbitmq
open big

/-- Where messages are sent to. RabbitMQ keeps it when it is started again (`durable`); others are not made here. -/
structure Exchange where
  name : String
  /-- `topic`, `direct`, `fanout` or `headers`. -/
  kind : String := "topic"
  arguments : Table := []
  /-- It is made if it is not there. If it is there and is another kind, there is no connection. `false`: it belongs to somebody else, and we only look whether it is there. -/
  make : Bool := true

structure Message where
  /-- To send it: one of those in `Server.exchanges`, or `""`: then `key` is the name of a queue. -/
  exchange : String
  /-- The routing key. -/
  key : String := ""
  /-- Whoever receives it knows by this that it has seen a message already. It is empty if somebody else sent one without it. So it must stay the same when the message is sent again, and no other may have it. -/
  id : String
  body : ByteArray
  /-- Such as `application/json`. -/
  contentType : String := ""
  /-- How the body is packed, such as `gzip`. Nobody unpacks it here. -/
  encoding : String := ""
  /-- What kind of message it is, such as `order.accepted`. -/
  kind : String := ""
  headers : Table := []
  correlation : String := ""
  replyTo : String := ""
  /-- Seconds since 1970. -/
  time : Option Nat := none
  deriving Inhabited
abbrev Messages := List Message

/-- A method on any channel. -/
def methodOn (channel group number : Nat) (body : ByteArray) : ByteArray := frame 1 channel (number2 group ++ number2 number ++ body)
def bit (n : Nat) (b : Bool) : Nat := if b then n else 0

def Exchange.written (channel : Nat) (e : Exchange) : Option ByteArray := do
  return methodOn channel 40 10 (number2 0 ++ (← short e.name) ++ (← short e.kind) ++ ⟨#[(bit 1 (!e.make) + 2).toUInt8]⟩ ++ (← Table.written e.arguments))

/-- What is said of a message beside its body. It is always one that RabbitMQ writes to the disk (`delivery-mode` 2). -/
def Message.properties (m : Message) : Option ByteArray := do
  let text (flag : Nat) (s : String) : Option (Nat × ByteArray) := if s.isEmpty then some (0, .empty) else (short s).map (flag, ·)
  let headers ← if m.headers.isEmpty then some (0, .empty) else (Table.written m.headers).map (0x2000, ·)
  let time ← match m.time with | none => some (0, .empty) | some n => if n < 18446744073709551616 then some (0x40, number8 n) else none
  let all := [← text 0x8000 m.contentType, ← text 0x4000 m.encoding, headers, (0x1000, ⟨#[2]⟩), ← text 0x400 m.correlation, ← text 0x200 m.replyTo, ← text 0x80 m.id, time, ← text 0x20 m.kind]
  return all.foldl (fun out (_, b) => out ++ b) (number2 (all.foldl (fun n (flag, _) => n + flag) 0))

/-- What came of a message beside its body, from `i` on. `none`: it makes no sense. What has no place in `Message` is passed over. -/
def propertiesAt (b : ByteArray) (i : Nat) (m : Message) : Option Message := do
  if i + 2 > b.size then none
  let flags := number2At b i
  -- More flags would follow. There are none in AMQP 0-9-1.
  if flags % 2 == 1 then none
  let has (flag : Nat) : Bool := flags / flag % 2 == 1
  let text (flag i : Nat) : Option (String × Nat) := if has flag then shortAt b i else some ("", i)
  let (contentType, i) ← text 0x8000 (i + 2)
  let (encoding, i) ← text 0x4000 i
  let (headers, i) ← if has 0x2000 then tableAt b i else some ([], i)
  let i := i + (if has 0x1000 then 1 else 0) + if has 0x800 then 1 else 0
  let (correlation, i) ← text 0x400 i
  let (replyTo, i) ← text 0x200 i
  let (_, i) ← text 0x100 i
  let (id, i) ← text 0x80 i
  let (time, i) ← if has 0x40 then (if i + 8 > b.size then none else some (some (number8At b i), i + 8)) else some (none, i)
  let (kind, _) ← text 0x20 i
  return { m with contentType, encoding, headers, correlation, replyTo, id, time, kind }

/-- The body in frames of at most `most` bytes, from `i` on. -/
def putBody (channel : Nat) (b : ByteArray) (most : Nat) : (fuel i : Nat) → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, i, out => if i ≥ b.size then out else putBody channel b most fuel (i + most) (out ++ frame 3 channel (b.extract i (i + most)))

/-- What is wrong with it, or how it goes over the line: what is to be done, what it is, and the body. `frameMost`: the longest frame. -/
def Message.written (m : Message) (channel frameMost : Nat) : Except String ByteArray := do
  let some exchange := short m.exchange | .error "the name of the exchange is too long"
  let some key := short m.key | .error "the key is longer than 255 bytes"
  let some properties := m.properties | .error "a text beside the body is longer than 255 bytes, or a header cannot be written"
  let head := number2 60 ++ number2 0 ++ number8 m.body.size ++ properties
  if head.size + 8 > frameMost then .error "the headers are too long"
  let most := frameMost - 8
  return putBody channel m.body most (m.body.size / most + 1) 0 (methodOn channel 60 40 (number2 0 ++ exchange ++ key ++ ⟨#[0]⟩) ++ frame 2 channel head)

/-! ## Queues -/

/-- Where messages wait for us. It is a quorum queue: it is on the disk, and in a cluster on several computers. -/
structure Queue where
  name : String
  /-- What it gets: the name of an exchange, which must be in `Server.exchanges`, and a key, such as `("orders", "order.*")`. -/
  bindings : List (String × String) := []
  /-- How many messages we may have at once that we have not said anything about yet. RabbitMQ sends no more before that. -/
  atOnce : Nat := 20
  /-- After so many failures a message goes to the queue `dead`. -/
  failures : Nat := 20
  /-- How many seconds a message waits after its first `nack` until somebody gets it again; after the second one twice as long, and so on, but never longer than `retryMost`. 0: it comes again at once. This needs RabbitMQ 4.3. -/
  retryAfter : Nat := 0
  retryMost : Nat := 60
  /-- The queue for messages that nobody could use. It is made too. If you say nothing, it is the name with `.dead` behind it. -/
  dead : String := ""
  /-- More for RabbitMQ to know. What stands here counts before what is said of the queue otherwise. -/
  arguments : Table := []
  /-- It is made if it is not there. If it is there and was made in another way, there is no connection. `false`: somebody else makes it, and we only look whether it is there. -/
  make : Bool := true

def Queue.deadName (q : Queue) : String := if q.dead.isEmpty then q.name ++ ".dead" else q.dead
def Queue.wrong (q : Queue) : Option String :=
  if q.name.isEmpty then some "a queue needs a name" else
  if q.atOnce == 0 || q.atOnce > 65535 then some s!"{q.name}: atOnce is between 1 and 65535" else
  if q.make && q.failures == 0 then some s!"{q.name}: failures is at least 1" else
  if q.retryAfter > q.retryMost then some s!"{q.name}: retryAfter is more than retryMost" else
  if q.make && q.deadName == q.name then some s!"{q.name}: dead is another queue" else none
/-- `at-least-once`: a message leaves this queue only when the other one has it. That needs `reject-publish`. -/
def Queue.table (q : Queue) : Table :=
  let ours : Table := [("x-queue-type", "quorum"), ("x-delivery-limit", q.failures), ("x-dead-letter-exchange", ""), ("x-dead-letter-routing-key", q.deadName), ("x-dead-letter-strategy", "at-least-once"), ("x-overflow", "reject-publish")]
  let later : Table := if q.retryAfter == 0 then [] else [("x-delayed-retry-type", "failed"), ("x-delayed-retry-min", .int (1000 * q.retryAfter)), ("x-delayed-retry-max", .int (1000 * q.retryMost))]
  q.arguments ++ (ours ++ later).filter fun (name, _) => (q.arguments.lookup name).isNone
/-- Nothing leaves this one by itself. -/
def deadTable : Table := [("x-queue-type", "quorum"), ("x-delivery-limit", .int (-1))]
def declareQueue (channel : Nat) (name : String) (make : Bool) (arguments : Table) : Option ByteArray := do
  return methodOn channel 50 10 (number2 0 ++ (← short name) ++ ⟨#[(bit 1 (!make) + 2).toUInt8]⟩ ++ (← Table.written arguments))
/-- Makes it, and says what RabbitMQ answers to that. -/
def Queue.written (channel : Nat) (q : Queue) : Option (ByteArray × List (Nat × Nat)) := do
  if !q.make then return (← declareQueue channel q.name false [], [(50, 11)])
  let bindings ← q.bindings.mapM fun (exchange, key) => do
    return methodOn channel 50 20 (number2 0 ++ (← short q.name) ++ (← short exchange) ++ (← short key) ++ ⟨#[0]⟩ ++ number4 0)
  -- The other one first: from the beginning there is a place for what nobody can use.
  return (bindings.foldl (· ++ ·) ((← declareQueue channel q.deadName true deadTable) ++ (← declareQueue channel q.name true q.table)), [(50, 11), (50, 11)] ++ q.bindings.map fun _ => (50, 21))
/-- Asks for the messages in it. RabbitMQ says `mark` with each of them. -/
def Queue.consumed (channel mark : Nat) (q : Queue) : Option ByteArray := do
  return methodOn channel 60 10 (number4 0 ++ number2 q.atOnce ++ ⟨#[0]⟩) ++ methodOn channel 60 20 (number2 0 ++ (← short q.name) ++ (← short (toString mark)) ++ ⟨#[0]⟩ ++ number4 0)

/-- A message that came. -/
structure Received where
  message : Message
  queue : String
  /-- Somebody may have had it before. If not, it can still be there twice, since whoever sent it may have done so twice. So always look at `message.id`. -/
  again : Bool
  /-- How often somebody has said `nack`, or was gone before saying anything. -/
  failures : Nat
  /-- Its number on this connection. -/
  tag : Nat
  deriving Inhabited
def failuresIn (headers : Table) : Nat := match headers.lookup "x-delivery-count" with | some (.int n) => n.toNat | _ => 0

/-! ## What becomes of them -/

inductive Fate
  /-- RabbitMQ has it, and answers for it. -/
  | accepted
  /-- RabbitMQ does not answer for it, or it was never sent. -/
  | refused (why : String)
  /-- Nobody has said. It may be there or not. -/
  | unknown (why : String)
  deriving Repr, DecidableEq, Inhabited

/-- The messages of one who waits for their fates. -/
structure Group where
  left : Nat
  fates : Array (Option Fate)
  /-- The connection has broken, and that had nothing to do with the messages. So those without an answer can be sent again. -/
  broke : Bool := false
def Group.start (count : Nat) : Group := { left := count, fates := .replicate count none }
/-- The first word counts. -/
def Group.settle (g : Group) (i : Nat) (f : Fate) : Group := match g.fates[i]? with
  | some none => let { left, fates, broke } := g; { broke, left := left - 1, fates := fates.set! i (some f) }
  | _ => g
/-- Those that were not accepted, and why the first of them was not. -/
def Group.rest (g : Group) (messages : Messages) : Messages × Messages × String :=
  let l := (messages.zip g.fates.toList).map fun (m, f) => (m, f.getD (.unknown "RabbitMQ has not answered in time"))
  let refused := l.filterMap fun (m, f) => match f with | .refused why => some (m, why) | _ => none
  let unknown := l.filterMap fun (m, f) => match f with | .unknown why => some (m, why) | _ => none
  (refused.map (·.1), unknown.map (·.1), match refused ++ unknown with | (_, why) :: _ => why | [] => "")

/-- Which messages of a channel an answer is about, by their numbers. -/
def named (lowest tag : Nat) (multiple : Bool) : List Nat := if multiple then (List.range (tag + 1 - lowest)).map (· + lowest) else [tag]
theorem named_only (lowest tag : Nat) (multiple : Bool) (n : Nat) (h : n ∈ named lowest tag multiple) : n ≤ tag ∧ (multiple = false → n = tag) := by
  unfold named at h
  split at h
  · simp only [List.mem_map, List.mem_range] at h
    obtain ⟨k, _, rfl⟩ := h
    exact ⟨by omega, by simp_all⟩
  · simp only [List.mem_singleton] at h
    exact ⟨by omega, fun _ => h⟩

end Tsunagi.rabbitmq
