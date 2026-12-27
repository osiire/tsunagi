module
/-! Base64 (RFC 4648), with `+`, `/` and `=`. That it is right is not proved; `tests/postgres.py` compares it with Python. -/

@[expose] public section
namespace Tsunagi.base64

def letters : Array Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
def encode (b : ByteArray) : String :=
  let rec go : List UInt8 → List Char → List Char
    | a :: b :: c :: rest, l => let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
      go rest (letters[n % 64]! :: letters[n / 64 % 64]! :: letters[n / 4096 % 64]! :: letters[n / 262144]! :: l)
    | [a, b], l => let n := a.toNat * 1024 + b.toNat * 4
      '=' :: letters[n % 64]! :: letters[n / 64 % 64]! :: letters[n / 4096]! :: l
    | [a], l => let n := a.toNat * 16
      '=' :: '=' :: letters[n % 64]! :: letters[n / 64]! :: l
    | [], l => l
  .ofList (go b.toList []).reverse
/-- Only as `encode` writes it. -/
def decode (s : String) : Option ByteArray := do
  let l := s.toList.takeWhile (· != '=')
  let (out, _, _) ← l.foldlM (init := (ByteArray.empty, 0, 0)) fun (out, kept, bits) c => do
    let n := 64 * kept + (← letters.idxOf? c)
    if bits + 6 ≥ 8 then some (out.push (.ofNat (n / 2 ^ (bits - 2))), n % 2 ^ (bits - 2), bits - 2) else some (out, n, bits + 6)
  if encode out == s then some out else none

end Tsunagi.base64
