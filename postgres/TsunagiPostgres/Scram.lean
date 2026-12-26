module
public import TsunagiPostgres.Sha256
/-! SCRAM-SHA-256 (RFC 5802, RFC 7677): both sides show that they know the password, and neither sends it. -/

@[expose] public section
namespace Tsunagi.postgres.scram

def letters : Array Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
def encode64 (b : ByteArray) : String :=
  let rec go : List UInt8 → List Char → List Char
    | a :: b :: c :: rest, l => let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
      go rest (letters[n % 64]! :: letters[n / 64 % 64]! :: letters[n / 4096 % 64]! :: letters[n / 262144]! :: l)
    | [a, b], l => let n := a.toNat * 1024 + b.toNat * 4
      '=' :: letters[n % 64]! :: letters[n / 64 % 64]! :: letters[n / 4096]! :: l
    | [a], l => let n := a.toNat * 16
      '=' :: '=' :: letters[n % 64]! :: letters[n / 64]! :: l
    | [], l => l
  .ofList (go b.toList []).reverse
/-- Only as `encode64` writes it. -/
def decode64 (s : String) : Option ByteArray := do
  let l := s.toList.takeWhile (· != '=')
  let (out, _, _) ← l.foldlM (init := (ByteArray.empty, 0, 0)) fun (out, kept, bits) c => do
    let n := 64 * kept + (← letters.idxOf? c)
    if bits + 6 ≥ 8 then some (out.push (.ofNat (n / 2 ^ (bits - 2))), n % 2 ^ (bits - 2), bits - 2) else some (out, n, bits + 6)
  if encode64 out == s then some out else none

/-- Letters, digits, signs and spaces. For others there are rules (SASLprep) that are not here. -/
def fits (password : String) : Bool := !password.isEmpty && password.toList.all fun c => 0x20 ≤ c.toNat && c.toNat < 0x7f

/-- Who it is, PostgreSQL knows already, so the name is empty here. -/
def firstBare (nonce : String) : String := s!"n=,r={nonce}"
/-- What we say first. `n`: we know nothing of TLS. -/
def first (nonce : String) : String := "n,," ++ firstBare nonce

/-- With fewer rounds, somebody who only claims to be the server could guess the password from our answer. More would hold up all tasks: this
many take almost a second. -/
def fewest : Nat := 4096
def most : Nat := 100000

/-- What we send then, and what the server has to answer. -/
structure Second where
  message : String
  expected : String

/-- `said` is the first message of the server: `r=..,s=..,i=..`. -/
def second (password nonce said : String) : Except String Second := do
  let nonsense {α} : Except String α := .error "what the server says about the password makes no sense"
  let [r, s, i] := said.splitOn "," | nonsense
  unless r.startsWith s!"r={nonce}" && r.length > nonce.length + 2 && s.startsWith "s=" && i.startsWith "i=" do nonsense
  let some salt := decode64 (s.drop 2).toString | nonsense
  let some rounds := (i.drop 2).toString.toNat? | nonsense
  if rounds < fewest || rounds > most then .error s!"the server wants {rounds} rounds for the password, and only {fewest} to {most} are allowed"
  let salted := sha256.Key.of (sha256.stretch password.toUTF8 salt rounds)
  let key := salted.mac "Client Key".toUTF8
  let ours := s!"c=biws,{r}"
  let all := s!"{firstBare nonce},{said},{ours}".toUTF8
  return { message := s!"{ours},p={encode64 (sha256.xor key (sha256.mac (sha256.hash key) all))}"
           expected := s!"v={encode64 (sha256.mac (salted.mac "Server Key".toUTF8) all)}" }

end Tsunagi.postgres.scram
