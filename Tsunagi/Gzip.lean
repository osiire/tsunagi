module
public import Tsunagi.Syntax
/-! gzip (RFC 1951 and 1952), in plain Lean, so no other library is needed and nothing open is touched. `import Tsunagi` does not bring this.

A body is packed piece by piece. Each piece is there as a whole for the other side as soon as it is sent, and does not look back into the one before. That what comes out can be unpacked again is not proved but tested, with the zlib of Python. -/

@[expose] public section
namespace Tsunagi.gzip

/-! ## Finding what was there before

A token is a byte, or `length * 65536 + distance` for a copy of what came before. Everything counts down a `fuel`, so that it has an end. -/

def sameFor (b : ByteArray) (i j : Nat) : (fuel : Nat) → (n : Nat) → Nat
  | 0, n => n
  | fuel + 1, n => if b[i + n]! == b[j + n]! then sameFor b i j fuel (n + 1) else n

/-- The longest copy for place `i`, as a token, or less than 3 * 65536. `at_`: the last place with the same hash, plus one. `before`: for each place the one before it with the same hash. -/
def longest (b : ByteArray) (before : Array Nat) (i most : Nat) : (fuel : Nat) → (at_ best : Nat) → Nat
  | 0, _, best => best
  | fuel + 1, at_, best =>
    if at_ == 0 || i + 1 - at_ > 32768 then best else
    let j := at_ - 1
    let n := best / 65536
    if n ≥ most then best else
    let next := before[j]!
    if b[i + n]! != b[j + n]! then longest b before i most fuel next best else
    let m := sameFor b i j most 0
    longest b before i most fuel next (if m > n then m * 65536 + (i - j) else best)

def hashAt (b : ByteArray) (i : Nat) (mask : UInt32) : Nat :=
  let x := b[i]!.toUInt32 ||| (b[i + 1]!.toUInt32 <<< 8) ||| (b[i + 2]!.toUInt32 <<< 16)
  (((x * 0x9E3779B1) >>> 15) &&& mask).toNat

structure Seen where
  last : Array Nat
  before : Array Nat
/-- Remembers the places from `i` on. -/
def Seen.note (b : ByteArray) (mask : UInt32) : (fuel : Nat) → (i : Nat) → Seen → Seen
  | 0, _, s => s
  | fuel + 1, i, ⟨last, before⟩ =>
    if i + 3 > b.size then ⟨last, before⟩ else
    let h := hashAt b i mask
    let old := last[h]!
    Seen.note b mask fuel (i + 1) ⟨last.set! h (i + 1), before.set! i old⟩

def tokens (b : ByteArray) (mask : UInt32) : (fuel : Nat) → (i : Nat) → Seen → (out : Array Nat) → Array Nat
  | 0, _, _, out => out
  | fuel + 1, i, s, out =>
    if i ≥ b.size then out
    else if i + 3 > b.size then tokens b mask fuel (i + 1) s (out.push b[i]!.toNat)
    else
      let t := longest b s.before i (min 258 (b.size - i)) 24 s.last[hashAt b i mask]! 0
      let n := t / 65536
      if n < 3 then tokens b mask fuel (i + 1) (s.note b mask 1 i) (out.push b[i]!.toNat)
      else tokens b mask fuel (i + n) (s.note b mask n i) (out.push t)

/-! ## Codes -/

structure Code where
  symbol : Nat
  /-- More bits behind the code, and how many. -/
  extra : Nat
  bits : Nat
def lengthCode (n : Nat) : Code :=
  let x := n - 3
  if n == 258 then ⟨285, 0, 0⟩ else if x < 4 then ⟨257 + x, 0, 0⟩ else
  let k := x.log2
  ⟨257 + 4 * (k - 1) + ((x >>> (k - 2)) &&& 3), x % 2 ^ (k - 2), k - 2⟩
def distanceCode (d : Nat) : Code :=
  let x := d - 1
  if x < 2 then ⟨x, 0, 0⟩ else
  let k := x.log2
  ⟨2 * k + ((x >>> (k - 1)) &&& 1), x % 2 ^ (k - 1), k - 1⟩

/-- How long the code of each symbol is, after Huffman. A symbol that is never there has 0. -/
def huffman (counts : Array Nat) : Array Nat := Id.run do
  let used := ((List.range counts.size).filter (counts[·]! > 0)).toArray.qsort fun a b => counts[a]! < counts[b]! || (counts[a]! == counts[b]! && a < b)
  let n := used.size
  let mut out := Array.replicate counts.size 0
  if n == 0 then return out
  if n == 1 then return out.set! used[0]! 1
  -- The symbols, the rarest first, and then what is made of two others. Both rows are in order, so the two smallest are at a begin.
  let mut weight := used.map (counts[·]!)
  let mut parent := Array.replicate (2 * n - 1) 0
  let mut a := 0; let mut b := n
  for made in [n : 2 * n - 1] do
    let mut sum := 0
    for _ in [0 : 2] do
      if a < n && (b ≥ made || weight[a]! ≤ weight[b]!) then
        sum := sum + weight[a]!; parent := parent.set! a made; a := a + 1
      else
        sum := sum + weight[b]!; parent := parent.set! b made; b := b + 1
    weight := weight.push sum
  let mut depth := Array.replicate (2 * n - 1) 0
  for k in [1 : 2 * n - 1] do
    let i := 2 * n - 2 - k
    depth := depth.set! i (depth[parent[i]!]! + 1)
  for i in [0 : n] do out := out.set! used[i]! depth[i]!
  return out
/-- The same, but none is longer than `most`: if one is, the counts are made more alike. -/
def lengths (most : Nat) : (fuel : Nat) → (counts : Array Nat) → Array Nat
  | 0, counts => huffman (counts.map (min 1))
  | fuel + 1, counts =>
    let l := huffman counts
    if l.all (· ≤ most) then l else lengths most fuel (counts.map fun c => if c == 0 then 0 else c / 2 + 1)

def reversed (x : Nat) (bits : Nat) (out : Nat := 0) : Nat := match bits with
  | 0 => out
  | n + 1 => reversed (x / 2) n (2 * out + x % 2)
/-- The code of each symbol, its first bit lowest. -/
def codes (l : Array Nat) : Array Nat := Id.run do
  let mut next := Array.replicate 17 0
  let mut code := 0
  for n in [1 : 16] do
    code := (code + (if n == 1 then 0 else l.foldl (fun c x => if x == n - 1 then c + 1 else c) 0)) * 2
    next := next.set! n code
  let mut out := Array.replicate l.size 0
  for s in [0 : l.size] do
    let n := l[s]!
    if n > 0 then
      out := out.set! s (reversed next[n]! n); next := next.set! n (next[n]! + 1)
  return out

/-! ## Bits -/

structure Bits where
  out : ByteArray
  /-- Fewer than eight bits that are no byte yet. -/
  left : UInt64 := 0
  count : UInt64 := 0
def flush : (fuel : Nat) → ByteArray → UInt64 → UInt64 → Bits
  | 0, out, left, count => ⟨out, left, count⟩
  | fuel + 1, out, left, count => if count < 8 then ⟨out, left, count⟩ else flush fuel (out.push left.toUInt8) (left >>> 8) (count - 8)
def Bits.put (b : Bits) (x n : Nat) : Bits := flush 8 b.out (b.left ||| (x.toUInt64 <<< b.count)) (b.count + n.toUInt64)
/-- Up to the next whole byte. -/
def Bits.whole (b : Bits) : ByteArray := if b.count == 0 then b.out else b.out.push b.left.toUInt8

/-- For each token its code and the bits behind it, all in one: at most 48 bits. -/
def write (t : Array Nat) (lit litBits dist distBits : Array UInt64) : (fuel : Nat) → (i : Nat) → (out : ByteArray) → (left count : UInt64) → Bits
  | 0, _, out, left, count => ⟨out, left, count⟩
  | fuel + 1, i, out, left, count =>
    if count ≥ 8 then write t lit litBits dist distBits fuel i (out.push left.toUInt8) (left >>> 8) (count - 8)
    else if h : i < t.size then
      let x := t[i]
      if x < 256 then write t lit litBits dist distBits fuel (i + 1) out (left ||| (lit[x]! <<< count)) (count + litBits[x]!)
      else
        let l := lengthCode (x / 65536); let d := distanceCode (x % 65536)
        let left := left ||| (lit[l.symbol]! <<< count); let count := count + litBits[l.symbol]!
        let left := left ||| (l.extra.toUInt64 <<< count); let count := count + l.bits.toUInt64
        let left := left ||| (dist[d.symbol]! <<< count); let count := count + distBits[d.symbol]!
        write t lit litBits dist distBits fuel (i + 1) out (left ||| (d.extra.toUInt64 <<< count)) (count + d.bits.toUInt64)
    else ⟨out, left, count⟩

/-- In which order the lengths of the codes for lengths stand. -/
def order : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- Lengths of codes, with repeated ones put together: symbol, extra, and bits of the extra. -/
def runs : (fuel : Nat) → List Nat → Array Code → Array Code
  | 0, _, out => out
  | _, [], out => out
  | fuel + 1, x :: rest, out =>
    let same := (rest.takeWhile (· == x)).length
    if x == 0 && same ≥ 10 then let n := min 138 (same + 1); runs fuel (rest.drop (n - 1)) (out.push ⟨18, n - 11, 7⟩)
    else if x == 0 && same ≥ 2 then runs fuel (rest.drop same) (out.push ⟨17, same + 1 - 3, 3⟩)
    else if x != 0 && same ≥ 3 then let n := min 6 same; runs fuel (rest.drop n) ((out.push ⟨x, 0, 0⟩).push ⟨16, n - 3, 2⟩)
    else runs fuel rest (out.push ⟨x, 0, 0⟩)

/-- As it is, for what cannot be made smaller. -/
def stored (b : ByteArray) : (fuel : Nat) → (i : Nat) → (out : ByteArray) → ByteArray
  | 0, _, out => out
  | fuel + 1, i, out =>
    if i ≥ b.size then out else
    let n := min 65535 (b.size - i)
    let two (x : Nat) (out : ByteArray) := (out.push x.toUInt8).push (x / 256).toUInt8
    stored b fuel (i + n) (two (65535 - n) (two n (out.push 0)) ++ b.extract i (i + n))

/-- One block, which is not the last, up to a whole byte. -/
def block (b : ByteArray) : ByteArray :=
  let size := if b.size > 8192 then 32768 else 2048
  let t := tokens b (size - 1).toUInt32 (b.size + 1) 0 ⟨.replicate size 0, .replicate b.size 0⟩ (.emptyWithCapacity (b.size / 2))
  let (lit, dist) := t.foldl (init := ((Array.replicate 286 0).set! 256 1, Array.replicate 30 0)) fun (lit, dist) x =>
    if x < 256 then (lit.modify x (· + 1), dist)
    else (lit.modify (lengthCode (x / 65536)).symbol (· + 1), dist.modify (distanceCode (x % 65536)).symbol (· + 1))
  let l := lengths 15 30 lit
  -- One code for a distance has to be there, also if there is no copy.
  let d := lengths 15 30 (if dist.all (· == 0) then dist.set! 0 1 else dist)
  let upTo (least : Nat) (a : Array Nat) := (List.range a.size).foldl (fun n i => if a[i]! > 0 then max n (i + 1) else n) least
  let ln := upTo 257 l; let dn := upTo 1 d
  let r := runs 400 ((l.extract 0 ln).toList ++ (d.extract 0 dn).toList) #[]
  let c := lengths 7 30 (r.foldl (fun a x => a.modify x.symbol (· + 1)) (Array.replicate 19 0))
  let cc := codes c
  let cn := order.length - ((order.reverse.takeWhile (c[·]! == 0)).length)
  let bits : Bits := (((({ out := .emptyWithCapacity (b.size / 2) } : Bits).put 4 3).put (ln - 257) 5).put (dn - 1) 5).put (cn - 4) 4
  let bits := (order.take cn).foldl (fun b s => b.put c[s]! 3) bits
  let bits := r.foldl (fun b x => (b.put cc[x.symbol]! c[x.symbol]!).put x.extra x.bits) bits
  let wide (a : Array Nat) : Array UInt64 := a.map (·.toUInt64)
  let lc := codes l
  let bits := write t (wide lc) (wide l) (wide (codes d)) (wide d) (8 * t.size + 8) 0 bits.out bits.left bits.count
  -- An empty block as it is brings all to a whole byte, so the other side can read everything up to here.
  let out := ((bits.put lc[256]! l[256]!).put 0 3).whole ++ ⟨#[0, 0, 255, 255]⟩
  if out.size < b.size then out else stored b (b.size + 1) 0 .empty

def blocks (b : ByteArray) : (fuel : Nat) → (i : Nat) → (out : ByteArray) → ByteArray
  | 0, _, out => out
  | fuel + 1, i, out =>
    if i ≥ b.size then out else blocks b fuel (i + 131072) (out ++ block (if b.size ≤ 131072 then b else b.extract i (i + 131072)))

/-! ## The whole -/

def crcTable : Array UInt32 := (Array.range 256).map fun (n : Nat) =>
  Nat.fold 8 (fun _ _ (c : UInt32) => if c &&& 1 == 1 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1) n.toUInt32

def crc (data : ByteArray) (sum : UInt32) : UInt32 := data.foldl (fun c x => crcTable[((c ^^^ x.toUInt32) &&& 255).toNat]! ^^^ (c >>> 8)) sum

/-- What the end has to say about all that was packed. -/
structure Packing where
  sum : UInt32 := 0xFFFFFFFF
  size : UInt32 := 0

/-- What comes first: no name and no time, and that it was made on Unix. -/
def start : ByteArray := ⟨#[31, 139, 8, 0, 0, 0, 0, 0, 0, 3]⟩
/-- A piece, packed. -/
def Packing.add (p : Packing) (data : ByteArray) : Packing × ByteArray :=
  (⟨crc data p.sum, p.size + data.size.toUInt32⟩, blocks data (data.size + 1) 0 .empty)
/-- What comes last. -/
def Packing.stop (p : Packing) : ByteArray :=
  let four (x : UInt32) : List UInt8 := [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]
  ⟨([3, 0] ++ four (p.sum ^^^ 0xFFFFFFFF) ++ four p.size).toArray⟩
/-- All at once. -/
def pack (data : ByteArray) : ByteArray :=
  let (p, out) := ({} : Packing).add data
  start ++ out ++ p.stop

/-! ## Unpacking

What comes in here may be written by anybody. So it says no to all that is not right, and it never makes more than it was told to: a few bytes can stand for a thousand times as many. A place is counted in bits from the begin. -/

def byteAt (b : ByteArray) (i : Nat) : UInt32 := if h : i < b.size then b[i].toUInt32 else 0
/-- The next 16 bits, the first one lowest. Behind the end there are zeros, so whoever goes on has to look where the end is. -/
def peek (b : ByteArray) (p : Nat) : UInt32 :=
  let i := p / 8
  (byteAt b i ||| (byteAt b (i + 1) <<< 8) ||| (byteAt b (i + 2) <<< 16)) >>> (p % 8).toUInt32 &&& 0xFFFF
def bitsAt (b : ByteArray) (p n : Nat) : Nat := (peek b p &&& ((1 <<< n.toUInt32) - 1)).toNat

structure Decoder where
  /-- For the next 8 bits, `symbol * 16 + length`, or 0 if the code is longer. -/
  short : Array Nat
  /-- How many codes there are of each length. -/
  counts : Array Nat
  /-- The symbols in the order of their codes. -/
  symbols : Array Nat

/-- For each length its first code, and where its symbols begin. `none`: more codes than there can be. -/
def firstCodes (counts : Array Nat) : (fuel : Nat) → (n left code used : Nat) → (next at_ : Array Nat) → Option (Nat × Nat × Array Nat × Array Nat)
  | 0, _, left, _, used, next, at_ => some (left, used, next, at_)
  | fuel + 1, n, left, code, used, next, at_ =>
    let c := counts[n]!
    if left * 2 < c then none else firstCodes counts fuel (n + 1) (left * 2 - c) ((code + c) * 2) (used + c) (next.push code) (at_.push used)
def fill (x step : Nat) : (fuel : Nat) → (i : Nat) → Array Nat → Array Nat
  | 0, _, a => a
  | fuel + 1, i, a => if i < 256 then fill x step fuel (i + step) (a.set! i x) else a
def place (l : Array Nat) : (fuel : Nat) → (s : Nat) → (next at_ short symbols : Array Nat) → Array Nat × Array Nat
  | 0, _, _, _, short, symbols => (short, symbols)
  | fuel + 1, s, next, at_, short, symbols =>
    let n := l[s]!
    if n == 0 then place l fuel (s + 1) next at_ short symbols else
    let c := next[n]!; let i := at_[n]!
    let short := if n ≤ 8 then fill (s * 16 + n) (reversed 1 (n + 1)) 256 (reversed c n) short else short
    place l fuel (s + 1) (next.set! n (c + 1)) (at_.set! n (i + 1)) short (symbols.set! i s)
def countLengths (l : Array Nat) : (fuel : Nat) → (s : Nat) → Array Nat → Array Nat
  | 0, _, c => c
  | fuel + 1, s, c => let n := l[s]!; countLengths l fuel (s + 1) (if n == 0 then c else c.set! n (c[n]! + 1))

/-- `none`: no such code can be. Only if `one`, a single symbol with one bit is fine, though the other bit means nothing then, and so is no symbol at all. All this is done anew for each block, and a block can be as short as twelve bytes: so it has to be quick. -/
def decoder (l : Array Nat) (one : Bool) : Option Decoder :=
  let counts := countLengths l l.size 0 (Array.replicate 16 0)
  match firstCodes counts 15 1 1 0 0 #[0] #[0] with
  | none => none
  | some (left, used, next, at_) =>
    if left > 0 && !(one && (used == 0 || (used == 1 && counts[1]! == 1))) then none else
    let (short, symbols) := place l l.size 0 next at_ (Array.replicate 256 0) (Array.replicate used 0)
    some ⟨short, counts, symbols⟩

/-- Bit by bit, for the long ones. `first`: the first code of this length, `index`: where its symbol is. -/
def Decoder.slow (d : Decoder) (x : UInt32) : (fuel : Nat) → (n code first index : Nat) → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, n, code, first, index =>
    let code := code * 2 + (x >>> n.toUInt32 &&& 1).toNat; let n := n + 1; let first := first * 2
    let count := d.counts[n]!
    if code < first + count then d.symbols[index + (code - first)]! * 16 + n
    else d.slow x fuel n code (first + count) (index + count)
/-- `symbol * 16 + length`, or 0 if this is no code. -/
def Decoder.next (d : Decoder) (x : UInt32) : Nat :=
  let s := d.short[(x &&& 255).toNat]!
  if s != 0 then s else d.slow x 15 0 0 0 0

inductive Trouble | bad | tooLong

def lengthBase : Array (Nat × Nat) := (Array.range 29).map fun s => if s == 28 then (258, 0) else if s < 8 then (s + 3, 0) else ((4 + s % 4) * 2 ^ (s / 4 - 1) + 3, s / 4 - 1)
def distanceBase : Array (Nat × Nat) := (Array.range 30).map fun s => if s < 4 then (s + 1, 0) else ((2 + s % 2) * 2 ^ (s / 2 - 1) + 1, s / 2 - 1)

def copy (d : Nat) : (fuel : Nat) → ByteArray → ByteArray
  | 0, out => out
  | fuel + 1, out => copy d fuel (out.push out[out.size - d]!)

/-- What is in a block. `start`: where this gzip file began in `out`, since a copy cannot come from before it. Each turn takes a bit or more. -/
def inside (b : ByteArray) (lit dist : Decoder) (start most : Nat) : (fuel : Nat) → (p : Nat) → (out : ByteArray) → Except Trouble (Nat × ByteArray)
  | 0, _, _ => .error .bad
  | fuel + 1, p, out =>
    if p ≥ 8 * b.size then .error .bad else
    let s := lit.next (peek b p)
    let p := p + s % 16; let s' := s / 16
    if s == 0 then .error .bad
    else if s' < 256 then
      if out.size ≥ most then .error .tooLong else inside b lit dist start most fuel p (out.push s'.toUInt8)
    else if s' == 256 then .ok (p, out)
    else if s' > 285 then .error .bad
    else
      let (n, more) := lengthBase[s' - 257]!
      let n := n + bitsAt b p more; let p := p + more
      let d := dist.next (peek b p)
      let p := p + d % 16
      if d == 0 || d / 16 > 29 then .error .bad else
      let (d, more) := distanceBase[d / 16]!
      let d := d + bitsAt b p more
      if d > out.size - start then .error .bad
      else if out.size + n > most then .error .tooLong
      else inside b lit dist start most fuel (p + more) (copy d n out)

/-- The lengths of the codes for `n` symbols, which are packed as well. -/
def readLengths (b : ByteArray) (d : Decoder) (n : Nat) : (fuel : Nat) → (p : Nat) → Array Nat → Option (Nat × Array Nat)
  | 0, _, _ => none
  | fuel + 1, p, out =>
    if out.size == n then some (p, out) else if out.size > n then none else
    let s := d.next (peek b p)
    let p := p + s % 16
    let more (x least bits : Nat) := (p + bits, out ++ Array.replicate (least + bitsAt b p bits) x)
    let on (r : Nat × Array Nat) := readLengths b d n fuel r.1 r.2
    if s == 0 then none else match s / 16 with
    | 16 => if out.isEmpty then none else on (more out.back! 3 2)
    | 17 => on (more 0 3 3)
    | 18 => on (more 0 11 7)
    | x => readLengths b d n fuel p (out.push x)

def fixedLit : Option Decoder := decoder ((Array.range 288).map fun s => if s < 144 then 8 else if s < 256 then 9 else if s < 280 then 7 else 8) false
def fixedDist : Option Decoder := decoder (Array.replicate 32 5) false

/-- The codes that stand before a block. -/
def readCodes (b : ByteArray) (p : Nat) : Option (Nat × Decoder × Decoder) := do
  let ln := bitsAt b p 5 + 257; let dn := bitsAt b (p + 5) 5 + 1; let cn := bitsAt b (p + 10) 4 + 4
  if ln > 286 || dn > 30 then none
  let c := ((order.take cn).zipIdx).foldl (fun a (s, i) => a.set! s (bitsAt b (p + 14 + 3 * i) 3)) (Array.replicate 19 0)
  let (p, l) ← readLengths b (← decoder c false) (ln + dn) (ln + dn + 1) (p + 14 + 3 * cn) (.emptyWithCapacity 330)
  if l[256]! == 0 then none
  return (p, ← decoder (l.extract 0 ln) true, ← decoder (l.extract ln (ln + dn)) true)

def readBlocks (b : ByteArray) (start most : Nat) : (fuel : Nat) → (p : Nat) → (out : ByteArray) → Except Trouble (Nat × ByteArray)
  | 0, _, _ => .error .bad
  | fuel + 1, p, out => do
    if p + 3 > 8 * b.size then throw .bad
    let (q, out) ← match bitsAt b (p + 1) 2 with
      | 0 =>
        let i := (p + 3 + 7) / 8
        let n := (byteAt b i ||| (byteAt b (i + 1) <<< 8)).toNat; let m := (byteAt b (i + 2) ||| (byteAt b (i + 3) <<< 8)).toNat
        if n + m != 65535 || i + 4 + n > b.size then throw .bad
        else if out.size + n > most then throw .tooLong
        else pure (8 * (i + 4 + n), b.copySlice (i + 4) out out.size n false)
      | 1 => match fixedLit, fixedDist with
        | some lit, some dist => inside b lit dist start most (8 * b.size) (p + 3) out
        | _, _ => throw .bad
      | 2 => match readCodes b (p + 3) with
        | some (p, lit, dist) => inside b lit dist start most (8 * b.size) p out
        | none => throw .bad
      | _ => throw .bad
    if q > 8 * b.size then throw .bad
    if bitsAt b p 1 == 1 then return (q, out) else readBlocks b start most fuel q out

/-- Behind the next zero byte. -/
def behindZero (b : ByteArray) : (fuel : Nat) → (i : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, i => if h : i < b.size then (if b[i] == 0 then some (i + 1) else behindZero b fuel (i + 1)) else none
/-- Behind the head of a gzip file at `i`. A name and the like are passed over. -/
def behindHead (b : ByteArray) (i : Nat) : Option Nat := do
  if i + 10 > b.size || b[i]! != 31 || b[i + 1]! != 139 || b[i + 2]! != 8 then none
  let flags := b[i + 3]!
  if flags &&& 0xE0 != 0 then none
  let mut j := i + 10
  if flags &&& 4 != 0 then j := j + 2 + (byteAt b j ||| (byteAt b (j + 1) <<< 8)).toNat
  if flags &&& 8 != 0 then j ← behindZero b b.size j
  if flags &&& 16 != 0 then j ← behindZero b b.size j
  if flags &&& 2 != 0 then
    let has := (byteAt b j ||| (byteAt b (j + 1) <<< 8))
    if (crc (b.extract i j) 0xFFFFFFFF ^^^ 0xFFFFFFFF) &&& 0xFFFF != has then none
    j := j + 2
  return j

/-- One gzip file after the other, as they may stand. -/
def files (b : ByteArray) (most : Nat) : (fuel : Nat) → (i : Nat) → (out : ByteArray) → Except Trouble ByteArray
  | 0, _, _ => .error .bad
  | fuel + 1, i, out => do
    let some j := behindHead b i | throw .bad
    let start := out.size
    let (p, out) ← readBlocks b start most (8 * b.size) (8 * j) out
    let i := (p + 7) / 8
    if i + 8 > b.size then throw .bad
    let four (i : Nat) := byteAt b i ||| (byteAt b (i + 1) <<< 8) ||| (byteAt b (i + 2) <<< 16) ||| (byteAt b (i + 3) <<< 24)
    if four i != crc (if start == 0 then out else out.extract start out.size) 0xFFFFFFFF ^^^ 0xFFFFFFFF || four (i + 4) != (out.size - start).toUInt32 then throw .bad
    if i + 8 == b.size then return out else files b most fuel (i + 8) out

/-- All of it, or why not. -/
def unpacked (data : ByteArray) (most : Nat) : Except Trouble ByteArray :=
  match files data most (data.size + 1) 0 .empty with
  | .ok out => if out.size ≤ most then .ok out else .error .tooLong
  | .error e => .error e

/-- **It never gives more than it was told to.** -/
theorem unpacked_most {data : ByteArray} {most : Nat} {out : ByteArray} (h : unpacked data most = .ok out) : out.size ≤ most := by
  unfold unpacked at h
  split at h
  · split at h
    · next ok => cases h; exact ok
    · cases h
  · cases h

/-! ## For parts

To pack takes time, about 4 ms for 64 KB, and the other tasks wait meanwhile. So for more than that take `begin`, `piece` for each 64 KB or so, and `finish`, and let the others go on between them. Or take `packApart`, `pieceApart` and `unpackApart`: they do the same in another thread, and only the task that asks waits. That is worth it from about a thousand bytes on. -/

/-- all of `data`, as a gzip file -/
tsu function pack (data : bytes) -> ok (data : bytes) := ok (pack data)
/-- what a gzip file begins with, and what `piece` goes on with -/
tsu function begin -> ok (packing : Packing, data : bytes) := ok {} start
/-- the next piece, packed. Whoever has it can already unpack all up to here -/
tsu function piece (packing : Packing, data : bytes) -> ok (packing : Packing, data : bytes) := let (p, out) := packing.add data; ok p out
/-- what is in a gzip file, or in some that stand one behind the other. `tooLong`: it would be more than `most` bytes, and it stops there. `bad`: it is broken, not whole, or something else -/
tsu function unpack (data : bytes, most : nat) -> ok (data : bytes) | tooLong | bad :=
  match unpacked data most with | .ok out => ok out | .error .tooLong => tooLong | .error .bad => bad
/-- `pack`, in another thread -/
tsu function packApart (data : bytes) -> ok (data : bytes) apart := ok (pack data)
/-- `piece`, in another thread -/
tsu function pieceApart (packing : Packing, data : bytes) -> ok (packing : Packing, data : bytes) apart := let (p, out) := packing.add data; ok p out
/-- `unpack`, in another thread. So a file that was made to take long keeps only one thread busy -/
tsu function unpackApart (data : bytes, most : nat) -> ok (data : bytes) | tooLong | bad apart :=
  match unpacked data most with | .ok out => ok out | .error .tooLong => tooLong | .error .bad => bad
/-- what belongs behind the last piece -/
tsu function finish (packing : Packing) -> ok (data : bytes) := ok packing.stop

end Tsunagi.gzip
