module
/-! SHA-256 (FIPS 180-4), HMAC (RFC 2104) and PBKDF2 (RFC 8018), for the password. In plain Lean: 4096 rounds of PBKDF2 take about 30 ms.
That it is right is not proved; `tests/postgres.py` compares it with OpenSSL. -/

@[expose] public section
namespace Tsunagi.postgres.sha256

def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0xfc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x6ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
def start : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

@[inline] def turn (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
/-- The 64 numbers that come of the 64 bytes at `at_`. -/
def spread (b : ByteArray) (at_ : Nat) : Array UInt32 := Id.run do
  let mut w := Array.emptyWithCapacity 64
  for i in [0:16] do
    let byte := fun j => (b[at_ + 4 * i + j]!).toUInt32
    w := w.push ((byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3)
  for i in [16:64] do
    let x := w[i - 15]!; let y := w[i - 2]!
    w := w.push (w[i - 16]! + (turn x 7 ^^^ turn x 18 ^^^ (x >>> 3)) + w[i - 7]! + (turn y 17 ^^^ turn y 19 ^^^ (y >>> 10)))
  return w
/-- Takes in the 64 bytes at `at_`. -/
def block (s : Array UInt32) (bytes : ByteArray) (at_ : Nat) : Array UInt32 := Id.run do
  let w := spread bytes at_
  let mut a := s[0]!; let mut b := s[1]!; let mut c := s[2]!; let mut d := s[3]!
  let mut e := s[4]!; let mut f := s[5]!; let mut g := s[6]!; let mut h := s[7]!
  for i in [0:64] do
    let x := h + (turn e 6 ^^^ turn e 11 ^^^ turn e 25) + ((e &&& f) ^^^ (~~~e &&& g)) + constants[i]! + w[i]!
    let y := (turn a 2 ^^^ turn a 13 ^^^ turn a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    h := g; g := f; f := e; e := d + x; d := c; c := b; b := a; a := x + y
  return #[s[0]! + a, s[1]! + b, s[2]! + c, s[3]! + d, s[4]! + e, s[5]! + f, s[6]! + g, s[7]! + h]
/-- The end of the calculation: `b` is all that is left, and `before` bytes, a multiple of 64, are in `s` already. -/
def finish (s : Array UInt32) (b : ByteArray) (before : Nat) : ByteArray := Id.run do
  let bits := (before + b.size) * 8
  let mut b := b.push 0x80
  for _ in [0:(120 - b.size % 64) % 64] do b := b.push 0
  for i in [0:8] do b := b.push (.ofNat (bits >>> (8 * (7 - i))))
  let mut s := s
  for i in [0:b.size / 64] do s := block s b (64 * i)
  let mut out := ByteArray.emptyWithCapacity 32
  for x in s do out := (((out.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push x.toUInt8
  return out
def hash (b : ByteArray) : ByteArray := finish start b 0

/-- A key that is prepared, so that many can be made with it quickly. -/
structure Key where
  inside : Array UInt32
  outside : Array UInt32
def Key.of (key : ByteArray) : Key :=
  let key := if key.size > 64 then hash key else key
  let with_ (x : UInt8) := block start ⟨(Array.range 64).map fun i => (if i < key.size then key[i]! else 0) ^^^ x⟩ 0
  ⟨with_ 0x36, with_ 0x5c⟩
def Key.mac (k : Key) (b : ByteArray) : ByteArray := finish k.outside (finish k.inside b 64) 64
def mac (key b : ByteArray) : ByteArray := (Key.of key).mac b

def xor (a b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity a.size
  for i in [0:min a.size b.size] do out := out.push (a[i]! ^^^ b[i]!)
  return out
/-- PBKDF2 with HMAC-SHA-256, 32 bytes. -/
def stretch (password salt : ByteArray) (rounds : Nat) : ByteArray := Id.run do
  let key := Key.of password
  let mut last := key.mac (salt ++ ⟨#[0, 0, 0, 1]⟩)
  let mut out := last
  for _ in [1:rounds] do
    last := key.mac last
    out := xor out last
  return out

end Tsunagi.postgres.sha256
