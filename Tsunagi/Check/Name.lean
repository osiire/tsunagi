module
/-! Which names of files are safe. Names are bytes, since Linux does not ask for more. -/

@[expose] public section
namespace Tsunagi.Core

def startsWith (request start : ByteArray) : Bool :=
  start.size ≤ request.size && Nat.all start.size fun i _ => request[i]! == start[i]!

/-- Whether a dot follows a `/`. `before` is the byte that comes first. -/
def hidden (before : UInt8) : List UInt8 → Bool
  | [] => false
  | c :: rest => (before == 0x2f && c == 0x2e) || hidden c rest

/-- No control characters, no part starts with a dot, and it does not begin at `/`. -/
def safe (name : List UInt8) : Bool := name.all (0x20 ≤ ·) && name.head? != some 0x2f && !hidden 0x2f name

end Tsunagi.Core
