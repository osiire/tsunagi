module
public import Tsunagi.Data.Sha256
public import Tsunagi.Data.Base64
/-! SCRAM-SHA-256 (RFC 5802, RFC 7677): both sides show that they know the password, and neither sends it. -/

@[expose] public section
namespace Tsunagi.postgres.scram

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
  let some salt := base64.decode (s.drop 2).toString | nonsense
  let some rounds := (i.drop 2).toString.toNat? | nonsense
  if rounds < fewest || rounds > most then .error s!"the server wants {rounds} rounds for the password, and only {fewest} to {most} are allowed"
  let salted := sha256.Key.of (sha256.stretch password.toUTF8 salt rounds)
  let key := salted.mac "Client Key".toUTF8
  let ours := s!"c=biws,{r}"
  let all := s!"{firstBare nonce},{said},{ours}".toUTF8
  return { message := s!"{ours},p={base64.encode (sha256.xor key (sha256.mac (sha256.hash key) all))}"
           expected := s!"v={base64.encode (sha256.mac (salted.mac "Server Key".toUTF8) all)}" }

end Tsunagi.postgres.scram
