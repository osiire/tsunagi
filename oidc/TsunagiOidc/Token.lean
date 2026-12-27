module
public import TsunagiHttp
public import TsunagiHttp.Ask
public import Tsunagi.Config
public import Tsunagi.Data.Base64
public import Tsunagi.Data.Sha256
/-! What is said between the browser, Entra ID and us, and what of it we believe. All of it is plain Lean.

Two things are looked at here. What we gave to the browser ourselves comes back with a sign (HMAC-SHA-256) that only we can make. What Entra ID says of somebody (the ID token) we fetch ourselves over TLS, and the certificate shows whose words these are: so its signature is not looked at, as OpenID Connect Core 3.1.3.7 allows. **Never give a token to `userIn` that came in any other way**, such as through the browser. -/

@[expose] public section
namespace Tsunagi.oidc

/-! ## Settings -/

/-- A number of Entra ID, such as `8a1f5c1e-0d3b-4c5e-9f57-2b1f0c9d7e11`, in small letters. -/
structure Id where
  text : String
  deriving DecidableEq
def Id.read (s : String) : Option Id :=
  let s := s.toLower
  if (s.splitOn "-").map (·.length) == [8, 4, 4, 4, 12] && s.all (fun c => c == '-' || http.isDigit c || ('a' ≤ c && c ≤ 'f')) then some ⟨s⟩ else none
instance : config.Setting Id := ⟨fun s => match Id.read s with | some i => .ok i | none => .error "this must be like 8a1f5c1e-0d3b-4c5e-9f57-2b1f0c9d7e11", fun i => some i.text⟩

/-- Where browsers find this program: `https://app.example.com`, without a path. Only on the computer itself it can be `http://localhost:8080`. -/
structure Home where
  text : String
def Home.safe (h : Home) : Bool := h.text.startsWith "https://"
def Home.read (s : String) : Option Home :=
  let s := s.toLower
  let host := if s.startsWith "https://" then (s.drop 8).toString else if s.startsWith "http://" then (s.drop 7).toString else ""
  if !host.isEmpty && http.isHost host && (s.startsWith "https://" || host == "localhost" || host.startsWith "localhost:") then some ⟨s⟩ else none
instance : config.Setting Home := ⟨fun s => match Home.read s with | some h => .ok h | none => .error "this must be like https://app.example.com, without a path. http:// is only for localhost", fun h => some h.text⟩

/-- For a field `login : oidc.Config` in the settings of a program. -/
structure Config where
  /-- The directory (tenant) ID in Entra ID. Nobody from another one gets in. -/
  tenant : Id
  /-- The application (client) ID in Entra ID. -/
  client : Id
  /-- The value of the client secret in Entra ID. It has an end: note the day. -/
  secret : Secret
  /-- Where browsers find this program, such as https://app.example.com. In Entra ID, the redirect URI is this with /login/back behind it. -/
  home : Home
  /-- What the cookies are signed with, at least 32 signs that nobody can guess: openssl rand -base64 32. With another one, all have to log in again. -/
  key : Secret
  /-- How long a login lasts. -/
  lasts : Duration := .hours 8
  /-- The computer of Entra ID. Some countries have one of their own. -/
  authority : String := "login.microsoftonline.com"
  port : Port := 443
  /-- Who may vouch for that computer. -/
  trust : String := "/etc/ssl/certs/ca-certificates.crt"

/-- What cannot be seen in one setting alone, for `check`. -/
def Config.wrong (c : Config) : List String :=
  (if c.key.reveal.length < 32 then ["the key for the cookies must have at least 32 signs"] else [])
  ++ (if 60000 ≤ c.lasts.milliseconds && c.lasts.milliseconds ≤ 2592000000 then [] else ["a login can last from 1m to 30d"])
  ++ (if Linux.isHost c.authority then [] else ["the authority must be the name of a computer, such as login.microsoftonline.com"])

/-- `login.microsoftonline.com`, with the port if it is not the usual one. -/
def Config.at_ (c : Config) : String := if c.port.number == 443 then c.authority else s!"{c.authority}:{c.port.number}"
def Config.issuer (c : Config) : String := s!"https://{c.at_}/{c.tenant.text}/v2.0"
/-- Where the browser comes back to. -/
def backPath : String := "/login/back"
def Config.back (c : Config) : String := c.home.text ++ backPath

/-! ## Signed texts -/

/-- Base64 for addresses (RFC 4648, 5), without `=`. -/
def urlText (b : ByteArray) : String :=
  String.ofList ((base64.encode b).toList.filterMap fun c => if c == '=' then none else some (if c == '+' then '-' else if c == '/' then '_' else c))
def urlBytes (s : String) : Option ByteArray := do
  guard (s.all fun c => c != '+' && c != '/' && c != '=')
  let l := s.toList.map fun c => if c == '-' then '+' else if c == '_' then '/' else c
  base64.decode (String.ofList (l ++ List.replicate ((4 - l.length % 4) % 4) '='))

/-- Looks at all bytes, wherever the first difference is: so the time says nothing about where it was. -/
def same (a b : ByteArray) : Bool := a.size == b.size && (a.data.zip b.data).foldl (fun d (x, y) => d ||| (x ^^^ y)) 0 == 0

/-- Only who has the key can make it. `use` keeps what was signed for one thing from being taken for another, also between programs that have the same key. -/
def Config.sign (c : Config) (use : String) (data : ByteArray) : ByteArray :=
  sha256.mac c.key.reveal.toUTF8 (s!"tsunagi-oidc {use} {c.tenant.text} {c.client.text}\n".toUTF8 ++ data)
/-- Everybody can read what is in it, but nobody can change it. -/
def Config.seal (c : Config) (use : String) (j : json.Value) : String :=
  let said := urlText j.line.toUTF8
  s!"{said}.{urlText (c.sign use said.toUTF8)}"
def Config.unseal (c : Config) (use sealed : String) : Option json.Value :=
  match sealed.splitOn "." with
  | [said, sign] => do
    guard (same (← urlBytes sign) (c.sign use said.toUTF8))
    json.readBytes (← urlBytes said)
  | _ => none

/-! ## Who somebody is -/

/-- Somebody who has shown Entra ID who they are. -/
structure User where
  /-- The object ID: it never changes, and nobody else in this tenant ever gets it. **Know people by this and by nothing else.** In small letters, as `uuid` of PostgreSQL writes it. -/
  oid : String
  /-- For people to read. It can change, and two can have the same. -/
  name : String
  /-- What they log in with, most often like a mail address. It can change, and can go to somebody else. -/
  account : String
  deriving DecidableEq

def Config.sessionName (c : Config) : String := if c.home.safe then "__Host-session" else "session"
def Config.loginName (c : Config) : String := if c.home.safe then "__Host-login" else "login"

/-- `now` in seconds since 1970. -/
def Config.session (c : Config) (user : User) (now : Nat) : String :=
  c.seal "session" (.object [("oid", user.oid), ("name", user.name), ("account", user.account), ("until", now + c.lasts.wholeSeconds)])
def natOf (j : json.Value) (name : String) : Option Nat := (j.field name).bind (·.asInt) |>.bind fun n => if n < 0 then none else some n.toNat
def textOf (j : json.Value) (name : String) : Option String := (j.field name).bind (·.asText)
/-- Whose request this is, if the cookie is ours and not over. -/
def Config.whoAsks (c : Config) (r : http.Request) (now : Nat) : Option User := do
  let j ← c.unseal "session" (← r.cookie c.sessionName)
  guard (now < (← natOf j "until"))
  return { oid := ← textOf j "oid", name := ← textOf j "name", account := ← textOf j "account" }

/-! ## To Entra ID and back -/

/-- A place on this server and on no other: `//evil.example` and `/\evil.example` are other servers for a browser. -/
def isOurs (target : String) : Bool := match target.toList with
  | '/' :: c :: _ => c != '/' && c != '\\'
  | l => l == ['/']
/-- Where to go after the login. An address that is too long for a cookie is forgotten. -/
def backTo (target : String) : String := if isOurs target && target.utf8ByteSize ≤ 1000 then target else "/"
/-- **Whatever a browser asked for, after the login it goes to this server.** -/
theorem backTo_ours (target : String) : isOurs (backTo target) = true := by
  unfold backTo; split
  · next h => simp at h; exact h.1
  · decide

/-- What belongs to one login is made of 32 random bytes: `state` says that it was this browser that began, `nonce` that the token was made for this login, and `verifier` (PKCE) that the code is of no use for others. -/
def Config.state (c : Config) (seed : ByteArray) : String := urlText (c.sign "state" seed)
def Config.nonce (c : Config) (seed : ByteArray) : String := urlText (c.sign "nonce" seed)
def Config.verifier (c : Config) (seed : ByteArray) : String := urlText (c.sign "verifier" seed)

def fields (l : List (String × String)) : String := "&".intercalate (l.map fun (k, v) => s!"{k}={http.fieldText v}")

/-- How long somebody may take to log in. -/
def patience : Nat := 900
def private_ (a : http.Answer) : http.Answer := a.with "Cache-Control" "no-store"

/-- Sends the browser to Entra ID. -/
def Config.begin (c : Config) (target : String) (seed : ByteArray) (now : Nat) : http.Answer :=
  let place := s!"https://{c.at_}/{c.tenant.text}/oauth2/v2.0/authorize?" ++ fields [("client_id", c.client.text), ("response_type", "code"),
    ("redirect_uri", c.back), ("response_mode", "query"), ("scope", "openid profile"), ("state", c.state seed), ("nonce", c.nonce seed),
    ("code_challenge", urlText (sha256.hash (c.verifier seed).toUTF8)), ("code_challenge_method", "S256")]
  let kept := c.seal "login" (.object [("seed", urlText seed), ("back", backTo target), ("until", now + patience)])
  private_ ((http.Answer.goTo place).setCookie c.loginName kept patience c.home.safe)

/-- Whether a browser would show the answer as a page. Pictures and scripts must not begin a login: each would take the place of the one before. -/
def isPage (r : http.Request) : Bool :=
  r.reads && match r.header "sec-fetch-mode" with
    | some m => m == "navigate"
    | none => (r.header "accept").any fun a => (a.splitOn "text/html").length > 1

/-- What a login that was begun has left in the browser. -/
structure Begun where
  seed : ByteArray
  back : String
/-- `error`: why it cannot go on, for the log. -/
def Config.returned (c : Config) (r : http.Request) (now : Nat) : Except String (Begun × String) := do
  let some kept := (r.cookie c.loginName).bind (c.unseal "login") | .error "the browser has begun no login, or keeps no cookies"
  let some ends := natOf kept "until" | .error "the cookie makes no sense"
  if now ≥ ends then .error "the login took too long"
  let some seed := (textOf kept "seed").bind urlBytes | .error "the cookie makes no sense"
  let some f := r.fields | .error "the address makes no sense"
  -- Before anything else in the address is believed: anybody can send a browser here.
  if !same ((f.lookup "state").getD "").toUTF8 (c.state seed).toUTF8 then .error "this is not the login that the browser has begun last"
  if let some e := f.lookup "error" then .error s!"Entra ID says {(e.take 100).toString}: {(((f.lookup "error_description").getD "").take 300).toString}"
  let some code := f.lookup "code" | .error "there is no code"
  return (⟨seed, backTo ((textOf kept "back").getD "/")⟩, code)

def Config.tokenPath (c : Config) : String := s!"/{c.tenant.text}/oauth2/v2.0/token"
/-- To get the token for the code. The secret is in it. -/
def Config.question (c : Config) (seed : ByteArray) (code : String) : ByteArray :=
  (fields [("grant_type", "authorization_code"), ("client_id", c.client.text), ("client_secret", c.secret.reveal), ("code", code),
    ("redirect_uri", c.back), ("code_verifier", c.verifier seed), ("scope", "openid profile")]).toUTF8

/-- How far the clocks may be apart, in seconds. -/
def slack : Nat := 300
/-- What the ID token says, if it is for us, from our tenant, for this login, and not over. -/
def Config.userIn (c : Config) (token nonce : String) (now : Nat) : Except String User := do
  let [_, said, _] := token.splitOn "." | .error "the token has not three parts"
  let some j := (urlBytes said).bind json.readBytes | .error "the token makes no sense"
  if textOf j "iss" != some c.issuer then .error "the token is from somebody else"
  if textOf j "aud" != some c.client.text then .error "the token is for another program"
  if textOf j "tid" != some c.tenant.text then .error "the token is from another tenant"
  if textOf j "nonce" != some nonce then .error "the token is for another login"
  let some ends := natOf j "exp" | .error "the token has no end"
  if now ≥ ends + slack then .error "the token is over, or the clock of this computer is wrong"
  if let some start := natOf j "nbf" then
    if now + slack < start then .error "the token is not good yet, or the clock of this computer is wrong"
  let some oid := (textOf j "oid").bind Id.read | .error "the token does not say who it is"
  -- A cookie has only little room.
  let short (name : String) := (((textOf j name).getD "").take 100).toString
  return { oid := oid.text, name := short "name", account := short "preferred_username" }

/-- What Entra ID has answered to `question`. -/
def Config.identified (c : Config) (r : httpsClient.Reply) (seed : ByteArray) (now : Nat) : Except String User := do
  let j := json.readBytes r.body
  if r.status != 200 then
    let says (name : String) (most : Nat) := (((j.bind (textOf · name)).getD "").take most).toString
    .error s!"Entra ID says {r.status} {says "error" 100}: {says "error_description" 300}"
  let some token := j.bind (textOf · "id_token") | .error "Entra ID gave no token"
  c.userIn token (c.nonce seed) now

/-- Logged in: the browser gets its cookie, and goes to where it wanted to. -/
def Config.welcome (c : Config) (user : User) (back : String) (now : Nat) : http.Answer :=
  private_ (((http.Answer.goTo (backTo back)).dropCookie c.loginName c.home.safe).setCookie c.sessionName (c.session user now) c.lasts.wholeSeconds c.home.safe)
/-- The program forgets who it is, and so does Entra ID in this browser. -/
def Config.goodbye (c : Config) : http.Answer :=
  private_ ((http.Answer.goTo s!"https://{c.at_}/{c.tenant.text}/oauth2/v2.0/logout").dropCookie c.sessionName c.home.safe)
def Config.failed (c : Config) (status : Nat) : http.Answer :=
  private_ ((http.Answer.html "<!doctype html><title>Login</title><p>The login did not work. <a href=\"/\">Try again</a></p>\n" status).dropCookie c.loginName c.home.safe)

end Tsunagi.oidc
