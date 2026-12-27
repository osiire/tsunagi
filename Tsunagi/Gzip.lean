module
public import Tsunagi.Syntax
/-! gzip (RFC 1951 and 1952), in plain Lean, so no other library is needed and nothing open is touched. Only the way in: nothing is unpacked here. `import Tsunagi` does not bring this.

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

def reversed (x : Nat) : (bits : Nat) → Nat
  | 0 => 0
  | n + 1 => (x % 2) * 2 ^ n + reversed (x / 2) n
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

/-- What the end has to say about all that was packed. -/
structure Packing where
  sum : UInt32 := 0xFFFFFFFF
  size : UInt32 := 0

/-- What comes first: no name and no time, and that it was made on Unix. -/
def start : ByteArray := ⟨#[31, 139, 8, 0, 0, 0, 0, 0, 0, 3]⟩
/-- A piece, packed. -/
def Packing.add (p : Packing) (data : ByteArray) : Packing × ByteArray :=
  let sum := data.foldl (fun c x => crcTable[((c ^^^ x.toUInt32) &&& 255).toNat]! ^^^ (c >>> 8)) p.sum
  (⟨sum, p.size + data.size.toUInt32⟩, blocks data (data.size + 1) 0 .empty)
/-- What comes last. -/
def Packing.stop (p : Packing) : ByteArray :=
  let four (x : UInt32) : List UInt8 := [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]
  ⟨([3, 0] ++ four (p.sum ^^^ 0xFFFFFFFF) ++ four p.size).toArray⟩
/-- All at once. -/
def pack (data : ByteArray) : ByteArray :=
  let (p, out) := ({} : Packing).add data
  start ++ out ++ p.stop

/-! ## For parts

All of it takes time, about 4 ms for 64 KB, and the other tasks wait meanwhile. So for more than that take `begin`, `piece` for each 64 KB or so, and `finish`, and let the others go on between them. -/

/-- all of `data`, as a gzip file -/
tsu function pack (data : bytes) -> ok (data : bytes) := ok (pack data)
/-- what a gzip file begins with, and what `piece` goes on with -/
tsu function begin -> ok (packing : Packing, data : bytes) := ok {} start
/-- the next piece, packed. Whoever has it can already unpack all up to here -/
tsu function piece (packing : Packing, data : bytes) -> ok (packing : Packing, data : bytes) := let (p, out) := packing.add data; ok p out
/-- what belongs behind the last piece -/
tsu function finish (packing : Packing) -> ok (data : bytes) := ok packing.stop

end Tsunagi.gzip
