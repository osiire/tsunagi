module
/-! The bytes of Protocol Buffers: numbers of fields, each with a value. What a message has for fields is not known here: `protoc-gen-tsunagi` in `grpc/` makes a structure of each message, with `read` and `write` that use this. -/

@[expose] public section
namespace Tsunagi.proto

/-! ## Numbers of different length -/

/-- Seven bits in each byte, the lowest first. The last byte is below 128. -/
def varintTo : (fuel : Nat) → UInt64 → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, n, out => if n < 128 then out.push n.toUInt8 else varintTo fuel (n >>> 7) (out.push (n.toUInt8 ||| 128))
def putVarint (n : UInt64) (out : ByteArray) : ByteArray := varintTo 10 n out
/-- The number, and where it ends. -/
def varintFrom (b : ByteArray) : (fuel : Nat) → (i : Nat) → (shift done : UInt64) → Option (UInt64 × Nat)
  | 0, _, _, _ => none
  | fuel + 1, i, shift, done =>
    if h : i < b.size then
      let c := b[i]
      let done := done ||| ((c &&& 127).toUInt64 <<< shift)
      if c < 128 then some (done, i + 1) else varintFrom b fuel (i + 1) (shift + 7) done
    else none
def varintAt (b : ByteArray) (i : Nat) : Option (UInt64 × Nat) := varintFrom b 10 i 0 0

def putFixed32 (n : UInt32) (out : ByteArray) : ByteArray :=
  (((out.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8
def fixed32At (b : ByteArray) (i : Nat) : UInt32 :=
  let at_ (k : Nat) := (b[i + k]!).toUInt32
  at_ 0 ||| at_ 1 <<< 8 ||| at_ 2 <<< 16 ||| at_ 3 <<< 24
def putFixed64 (n : UInt64) (out : ByteArray) : ByteArray := putFixed32 (n >>> 32).toUInt32 (putFixed32 n.toUInt32 out)
def fixed64At (b : ByteArray) (i : Nat) : UInt64 := (fixed32At b i).toUInt64 ||| (fixed32At b (i + 4)).toUInt64 <<< 32

/-! ## Fields -/

inductive Raw
  | varint (n : UInt64)
  | fixed64 (n : UInt64)
  | fixed32 (n : UInt32)
  /-- A text, bytes, a message, or many numbers together. -/
  | bytes (b : ByteArray)

/-- One value and where it ends. `kind` is from the lowest three bits of what comes before it. -/
def rawAt (b : ByteArray) (kind : UInt64) (i : Nat) : Option (Raw × Nat) :=
  match kind with
  | 0 => (varintAt b i).map fun (n, i) => (.varint n, i)
  | 1 => if i + 8 ≤ b.size then some (.fixed64 (fixed64At b i), i + 8) else none
  | 2 => match varintAt b i with
    | some (n, i) => if i + n.toNat ≤ b.size then some (.bytes (b.extract i (i + n.toNat)), i + n.toNat) else none
    | none => none
  | 5 => if i + 4 ≤ b.size then some (.fixed32 (fixed32At b i), i + 4) else none
  | _ => none

/-- Goes over all fields, in their order. `groups` are the numbers of the groups that it is in: that is an old way to put fields together, which nobody uses any more, so what is in them is passed over. `none`: this is no message, or `step` said so. -/
def foldFrom {α : Type _} (b : ByteArray) (step : α → Nat → Raw → Option α) : (fuel i : Nat) → (groups : List UInt64) → α → Option α
  | 0, _, _, _ => none
  | fuel + 1, i, groups, a =>
    if i ≥ b.size then (if groups.isEmpty then some a else none) else
    match varintAt b i with
    | none => none
    | some (key, i) =>
      let number := key >>> 3
      if number == 0 || number ≥ 536870912 then none else
      match key &&& 7 with
      | 3 => if groups.length ≥ 100 then none else foldFrom b step fuel i (number :: groups) a
      | 4 => match groups with
        | g :: groups => if g == number then foldFrom b step fuel i groups a else none
        | [] => none
      | kind => match rawAt b kind i with
        | none => none
        | some (raw, i) => if !groups.isEmpty then foldFrom b step fuel i groups a else
          match step a number.toNat raw with
          | none => none
          | some a => foldFrom b step fuel i [] a
def fold {α : Type _} (b : ByteArray) (start : α) (step : α → Nat → Raw → Option α) : Option α := foldFrom b step (b.size + 1) 0 [] start

/-! ## What values are -/

/-- What came of a value. `other`: it is of another kind than the field, so it is passed over like a field that nobody knows. `bad`: the whole message is wrong. -/
inductive Came (α : Type _) | ok (a : α) | other | bad

/-- How a kind of value is written. -/
structure Kind (α : Type _) where
  to : α → Raw
  from_ : Raw → Came α
  /-- What is not sent, since who does not get it takes this. -/
  usual : α → Bool

def ofVarint {α : Type _} (to : α → UInt64) (from_ : UInt64 → α) (usual : α → Bool) : Kind α :=
  ⟨.varint ∘ to, fun | .varint n => .ok (from_ n) | _ => .other, usual⟩
/-- A number below 0 has all its upper bits, also one of 32 bits. -/
def int64 : Kind Int64 := ofVarint (·.toUInt64) (·.toInt64) (· == 0)
def int32 : Kind Int32 := ofVarint (·.toInt64.toUInt64) (·.toUInt32.toInt32) (· == 0)
def uint64 : Kind UInt64 := ofVarint id id (· == 0)
def uint32 : Kind UInt32 := ofVarint (·.toUInt64) (·.toUInt32) (· == 0)
def bool : Kind Bool := ofVarint (fun b => if b then 1 else 0) (· != 0) (!·)
/-- 0, -1, 1, -2, 2 and so on, so that small numbers below 0 are short too. -/
def sint64 : Kind Int64 := ofVarint (fun n => (n <<< 1).toUInt64 ^^^ (if n < 0 then 0xffffffffffffffff else 0)) (fun n => (n >>> 1 ^^^ (if n &&& 1 == 1 then 0xffffffffffffffff else 0)).toInt64) (· == 0)
def sint32 : Kind Int32 := ofVarint (fun n => ((n <<< 1).toUInt32 ^^^ (if n < 0 then 0xffffffff else 0)).toUInt64) (fun n => (n.toUInt32 >>> 1 ^^^ (if n &&& 1 == 1 then 0xffffffff else 0)).toInt32) (· == 0)
def ofFixed64 {α : Type _} (to : α → UInt64) (from_ : UInt64 → α) : Kind α := ⟨.fixed64 ∘ to, fun | .fixed64 n => .ok (from_ n) | _ => .other, fun a => to a == 0⟩
def ofFixed32 {α : Type _} (to : α → UInt32) (from_ : UInt32 → α) : Kind α := ⟨.fixed32 ∘ to, fun | .fixed32 n => .ok (from_ n) | _ => .other, fun a => to a == 0⟩
def fixed64 : Kind UInt64 := ofFixed64 id id
def fixed32 : Kind UInt32 := ofFixed32 id id
def sfixed64 : Kind Int64 := ofFixed64 (·.toUInt64) (·.toInt64)
def sfixed32 : Kind Int32 := ofFixed32 (·.toUInt32) (·.toInt32)
/-- `-0.0` is not the usual one, so it is sent. -/
def double : Kind Float := ofFixed64 (·.toBits) .ofBits
def float : Kind Float32 := ofFixed32 (·.toBits) .ofBits
def bytes : Kind ByteArray := ⟨.bytes, fun | .bytes b => .ok b | _ => .other, (·.isEmpty)⟩
def string : Kind String := ⟨fun s => .bytes s.toUTF8, fun | .bytes b => (match String.fromUTF8? b with | some s => .ok s | none => .bad) | _ => .other, (·.isEmpty)⟩
/-- An enumeration. It is open: who gets a number that has no name keeps it. -/
def enum {α : Type _} (to : α → Int32) (from_ : Int32 → α) : Kind α := ofVarint (fun a => (to a).toInt64.toUInt64) (fun n => from_ n.toUInt32.toInt32) (to · == 0)
/-- A message within another. `usual` is never asked: either it is there or not. -/
def message {α : Type _} (write : α → ByteArray) (read : ByteArray → Option α) : Kind α :=
  ⟨.bytes ∘ write, fun | .bytes b => (match read b with | some a => .ok a | none => .bad) | _ => .other, fun _ => false⟩

/-! ## To write -/

def putRaw (r : Raw) (out : ByteArray) : ByteArray := match r with
  | .varint n => putVarint n out
  | .fixed64 n => putFixed64 n out
  | .fixed32 n => putFixed32 n out
  | .bytes b => putVarint b.size.toUInt64 out ++ b
def Raw.number : Raw → UInt64 | .varint _ => 0 | .fixed64 _ => 1 | .bytes _ => 2 | .fixed32 _ => 5
/-- A field that is there, whatever is in it. -/
def Kind.put {α : Type _} (k : Kind α) (number : Nat) (a : α) (out : ByteArray) : ByteArray :=
  let r := k.to a; putRaw r (putVarint (number.toUInt64 <<< 3 ||| r.number) out)
/-- Not if it is what the other side takes by itself. -/
def Kind.putUsual {α : Type _} (k : Kind α) (number : Nat) (a : α) (out : ByteArray) : ByteArray := if k.usual a then out else k.put number a out
def Kind.putSome {α : Type _} (k : Kind α) (number : Nat) (a : Option α) (out : ByteArray) : ByteArray := match a with | some a => k.put number a out | none => out
def Kind.putEach {α : Type _} (k : Kind α) (number : Nat) (l : Array α) (out : ByteArray) : ByteArray := l.foldl (fun out a => k.put number a out) out
/-- Many numbers in one field. -/
def Kind.putPacked {α : Type _} (k : Kind α) (number : Nat) (l : Array α) (out : ByteArray) : ByteArray :=
  if l.isEmpty then out else bytes.put number (l.foldl (fun out a => putRaw (k.to a) out) .empty) out

/-! ## To read -/

/-- `m` with what came in it, `set value`. -/
def Kind.get {α β : Type _} (k : Kind α) (r : Raw) (m : β) (set : α → β) : Option β := match k.from_ r with
  | .ok a => some (set a) | .other => some m | .bad => none
def unpacked {α : Type _} (k : Kind α) (kind : UInt64) (b : ByteArray) : (fuel i : Nat) → Array α → Option (Array α)
  | 0, _, _ => none
  | fuel + 1, i, l => if i ≥ b.size then some l else match rawAt b kind i with
    | none => none
    | some (r, i) => match k.from_ r with | .ok a => unpacked k kind b fuel i (l.push a) | _ => none
/-- Numbers come one by one or many together, whatever the message says. -/
def Kind.getPacked {α : Type _} (k : Kind α) (kind : UInt64) (r : Raw) (l : Array α) : Option (Array α) := match r with
  | .bytes b => unpacked k kind b (b.size + 1) 0 l
  | r => k.get r l l.push

/-! ## Maps: a message of two fields for each entry -/

def entry {α β : Type _} (key : Kind α) (value : Kind β) (noKey : α) (noValue : β) : Kind (α × β) :=
  message (fun (a, b) => value.put 2 b (key.put 1 a .empty)) fun b => fold b (noKey, noValue) fun (a, b) n r => match n with
    | 1 => key.get r (a, b) (·, b)
    | 2 => value.get r (a, b) (a, ·)
    | _ => some (a, b)
/-- A map is an `Array` of its entries as they came. If a key is there twice, the last one counts, and that is the one that this finds. -/
def find {α β : Type _} [BEq α] (l : Array (α × β)) (key : α) : Option β := (l.findRev? (·.1 == key)).map (·.2)

end Tsunagi.proto
