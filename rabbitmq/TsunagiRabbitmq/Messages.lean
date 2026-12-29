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
  /-- One of those in `Server.exchanges`, or `""`: then `key` is the name of a queue. -/
  exchange : String
  /-- The routing key. -/
  key : String := ""
  /-- Whoever receives it knows by this that it has seen a message already. So it must stay the same when the message is sent again, and no other may have it. -/
  id : String
  body : ByteArray
  /-- Such as `application/json`. -/
  contentType : String := ""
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
  let all := [← text 0x8000 m.contentType, headers, (0x1000, ⟨#[2]⟩), ← text 0x400 m.correlation, ← text 0x200 m.replyTo, ← text 0x80 m.id, time, ← text 0x20 m.kind]
  return all.foldl (fun out (_, b) => out ++ b) (number2 (all.foldl (fun n (flag, _) => n + flag) 0))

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
def Group.start (count : Nat) : Group := { left := count, fates := .replicate count none }
/-- The first word counts. -/
def Group.settle (g : Group) (i : Nat) (f : Fate) : Group := match g.fates[i]? with
  | some none => let { left, fates } := g; { left := left - 1, fates := fates.set! i (some f) }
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
