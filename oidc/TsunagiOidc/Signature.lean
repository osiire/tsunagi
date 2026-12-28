module
public import Tsunagi.Data.Sha256
/-! Whether Entra ID has signed something: RS256, which is RSASSA-PKCS1-v1_5 with SHA-256 (RFC 8017, 8.2.2). Only public keys are used here, so there is no secret whose time of calculation could tell something.

The signature is not taken apart. What it must give is built whole, and compared as one number: so there is no room for anything that nobody looks at (the forgery of Bleichenbacher). -/

@[expose] public section
namespace Tsunagi.rs256

/-- Big-endian, as keys and signatures are written. -/
def natOf (b : ByteArray) : Nat := b.data.foldl (fun n x => n * 256 + x.toNat) 0

def powMod (base exp mod : Nat) : Nat :=
  if exp = 0 then 1 % mod else
    let half := powMod base (exp / 2) mod
    let square := half * half % mod
    if exp % 2 = 0 then square else square * base % mod
termination_by exp

/-- What stands before the hash: it says that the hash is SHA-256 (RFC 8017, 9.2). -/
def sha256Info : List UInt8 := [0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20]
/-- What a good signature of `message` gives, in `size` bytes. -/
def expected (size : Nat) (message : ByteArray) : ByteArray :=
  let tail := sha256Info ++ (sha256.hash message).data.toList
  ⟨([0x00, 0x01] ++ List.replicate (size - tail.length - 3) 0xff ++ [0x00] ++ tail).toArray⟩

/-- `modulus` and `exponent` are the public key. Keys of less than 2048 or more than 8192 bits are not taken. -/
def verify (modulus exponent message signature : ByteArray) : Bool :=
  let n := natOf modulus
  let e := natOf exponent
  let s := natOf signature
  let size := n.log2 / 8 + 1
  decide (2047 ≤ n.log2) && decide (n.log2 < 8192) && decide (3 ≤ e) && decide (e < 4294967296) && e % 2 == 1
    && signature.size == size && decide (s < n) && powMod s e n == natOf (expected size message)

end Tsunagi.rs256
