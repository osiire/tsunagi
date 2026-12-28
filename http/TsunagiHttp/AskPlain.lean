module
public import TsunagiHttp.Get
public import TsunagiHttp.Forms
/-! For who asks another server, such as an API, and wants a whole answer: one request for each connection, with HTTP/1.1. Answers in chunks are read too. It does not follow an answer that names another place.

What is asked and how an answer is read stands here, and `httpClient.ask`, which goes without TLS. `httpsClient.ask` in `Ask.lean` does the same over TLS. -/

@[expose] public section
namespace Tsunagi.httpClient

/-- What we ask for. `url` begins with `http://` for `httpClient.ask`, and with `https://` for `httpsClient.ask`: neither takes the other, so a slip of the pen sends nothing in the clear. What goes into it from outside must go through `http.fieldText` or `http.fieldsText`. -/
structure Request where
  url : String
  method : String := "GET"
  /-- Those that say how the request is sent, such as `Host` and `Content-Length`, come by themselves, and cannot be here. -/
  headers : List (String × String) := []
  body : ByteArray := .empty
/-- One more header. -/
def Request.with (r : Request) (name value : String) : Request := { r with headers := r.headers ++ [(name, value)] }
/-- With a token, as most services want it. -/
def Request.bearer (r : Request) (token : String) : Request := r.with "Authorization" s!"Bearer {token}"
/-- Sends JSON, and wants JSON. -/
def Request.json (url : String) (j : json.Value) (method : String := "POST") : Request :=
  { url, method, headers := [("Content-Type", "application/json"), ("Accept", "application/json")], body := j.line.toUTF8 }
/-- Sends fields as a form does. -/
def Request.form (url : String) (fields : List (String × String)) (method : String := "POST") : Request :=
  { url, method, headers := [("Content-Type", "application/x-www-form-urlencoded")], body := (http.fieldsText fields).toUTF8 }

/-- These are for us to say, as they are about the connection and not about what is asked. -/
def ours : List String := ["host", "content-length", "transfer-encoding", "connection", "keep-alive", "te", "trailer", "upgrade", "expect"]
/-- Letters of ASCII, and no end of a line: else a value could add a header. -/
def goodValue (s : String) : Bool := s.toList.all fun c => (0x20 ≤ c.toNat && c.toNat < 0x7f) || c == '\t'
/-- Where it goes, and its bytes. `scheme` is what the address must begin with, and `usualPort` the usual one for that. The mistake does not show what is in a header, as that may be secret. -/
def Request.bytes (r : Request) (scheme : String) (usualPort : Nat) : Except String (String × Nat × ByteArray) := do
  let some (host, port, path) := readUrl scheme usualPort r.url | .error s!"this is no address that begins with {scheme}://"
  if !http.isToken r.method || r.method == "CONNECT" then .error "there is no such method"
  for (name, value) in r.headers do
    if !http.isToken name then .error "this is no name of a header"
    if ours.contains name.toLower then .error s!"the header {name} comes by itself"
    if !goodValue value then .error s!"the header {name} has something in it that cannot stand there"
  let usual := [("User-Agent", "tsunagi"), ("Accept", "*/*")].filter fun u => !r.headers.any (·.1.toLower == u.1.toLower)
  -- A server may refuse these if they do not say that there is nothing.
  let long := if r.body.size > 0 || ["POST", "PUT", "PATCH"].contains r.method then [("Content-Length", toString r.body.size)] else []
  let lines := [("Host", hostText host port usualPort)] ++ usual ++ r.headers ++ long ++ [("Connection", "close")]
  return (host, port, (s!"{r.method} {path} HTTP/1.1\r\n" ++ String.join (lines.map fun (n, v) => s!"{n}: {v}\r\n") ++ "\r\n").toUTF8 ++ r.body)

/-- A whole answer of another server. -/
structure Reply where
  status : Nat
  /-- The names are in small letters. -/
  headers : List (String × String) := []
  body : ByteArray := .empty
/-- The status begins with 2. -/
def Reply.good (r : Reply) : Bool := 200 ≤ r.status && r.status < 300
/-- The value of a header; `name` in small letters. If it is there more than once, all of them with `, ` between them. -/
def Reply.header (r : Reply) (name : String) : Option String :=
  match (r.headers.filter (·.1 == name)).map (·.2) with | [] => none | l => some (", ".intercalate l)
/-- The body as JSON, whatever the headers say of it. -/
def Reply.json (r : Reply) : Option json.Value := Tsunagi.json.readBytes r.body

/-- How far an answer has been read. -/
inductive Reading
  /-- What there is of the head. `alone`: we have asked with `HEAD`, so nothing comes after it, though it says how long that would be. -/
  | head (seen : ByteArray) (alone : Bool)
  /-- `rest` is not looked at yet. `pieces` is what there is of the body. -/
  | body (reply : Reply) (left : http.Body) (rest : ByteArray) (pieces : http.Pieces)
  /-- Nobody said how long the body is: it ends with the connection. -/
  | toEnd (reply : Reply) (pieces : http.Pieces)

/-- The status and the headers. -/
def replyOf (head : ByteArray) : Option Reply := do
  let first :: lines := (← String.fromUTF8? head).splitOn "\r\n" | none
  let version :: status :: _ := first.splitOn " " | none
  guard ((version == "HTTP/1.1" || version == "HTTP/1.0") && status.length == 3 && status.all http.isDigit)
  let status ← status.toNat?
  return { status, headers := ← lines.mapM http.headerOf }

inductive Next
  | more (reading : Reading)
  | whole (reply : Reply)
  | bad

/-- Takes all of the body that is there. -/
def bodyStep (reply : Reply) (most : Nat) : (fuel : Nat) → http.Body → ByteArray → http.Pieces → Next
  | 0, _, _, _ => .bad
  | fuel + 1, left, rest, pieces =>
    match ({ body := left, rest } : http.Exchange).step with
    | .bad => .bad
    | .whole _ => .whole { reply with body := pieces.together }
    | .more left at_ => .more (.body reply left (rest.extract at_ rest.size) pieces)
    | .got data left at_ =>
      if pieces.size + data.size > most then .bad else bodyStep reply most fuel left (rest.extract at_ rest.size) (pieces.add data)

/-- `fuel`: how many heads there may be at once. -/
def headStep (most : Nat) (alone : Bool) : (fuel : Nat) → (all : ByteArray) → (seen : Nat) → Next
  | 0, _, _ => .bad
  | fuel + 1, all, seen =>
    match http.scan all all.size seen with
    | .bad => .bad
    | .none => if all.size > 65536 then .bad else .more (.head all alone)
    | .end at_ =>
      match replyOf (all.extract 0 (at_ - 4)) with
      | none => .bad
      | some reply =>
        let rest := all.extract at_ all.size
        -- 100 to 199 only say that the answer will come. After 101 it would no longer be HTTP, and we never ask for that.
        if reply.status == 101 || reply.status < 100 then .bad
        else if reply.status < 200 then headStep most alone fuel rest 0
        else if alone || http.bodiless reply.status then .whole reply
        else if !reply.headers.any (fun h => h.1 == "content-length" || h.1 == "transfer-encoding") then
          if rest.size > most then .bad else .more (.toEnd reply (({} : http.Pieces).add rest))
        else match http.bodyOf false reply.headers with
          | .ok left => bodyStep reply most 4 left rest {}
          | .error _ => .bad

/-- Goes on with what came. `bad`: this is no answer, or its body has more than `most` bytes. -/
def Reading.take (r : Reading) (data : ByteArray) (most : Nat) : Next :=
  match r with
  | .toEnd reply pieces => if pieces.size + data.size > most then .bad else .more (.toEnd reply (pieces.add data))
  | .body reply left rest pieces => bodyStep reply most 4 left (rest ++ data) pieces
  | .head seen alone => headStep most alone 8 (seen ++ data) (seen.size - 1)

tsu function unread (request : Request) -> ok (reading : Reading) := ok (.head .empty (request.method == "HEAD"))
tsu function take (reading : Reading, data : bytes, most : nat) -> more (reading : Reading) | whole (reply : Reply) | bad :=
  match reading.take data most with
  | .more r => more r
  | .whole r => whole r
  | .bad => bad
/-- when the other side has said that this was all -/
tsu function atEnd (reading : Reading) -> whole (reply : Reply) | bad :=
  match reading with
  | .toEnd reply pieces => whole { reply with body := pieces.together }
  | _ => bad

tsu function noServer -> ok (text : text) := ok "DNS_SERVER must be like 127.0.0.53:53"
tsu function noAnswer -> ok (text : text) := ok "that is no answer of a web server, or it is too long"
tsu function cutOff -> ok (text : text) := ok "the answer was cut off"
tsu function late -> ok (text : text) := ok "the answer took too long"
tsu function oneLine (text : text) -> ok (text : text) := ok text.trimAscii.toString

tsu function written (request : Request) -> ok (host : text, port : nat, data : bytes) | bad (text : text) :=
  match request.bytes "http" 80 with | .ok (host, port, data) => ok host port data | .error why => bad s!"this cannot be asked: {why}"

/-- a whole answer, of at most `most` bytes. The other side has `seconds` for all of it -/
tsu part receiveReply (conn : connection, request : Request, most : nat, seconds : nat) -> got (reply : Reply) | failed (text : text)
  unread
  after
  repeat
    net.receiveBy most=65536
      | eof =>
        net.close
        atEnd
          | bad => cutOff; return failed
        return got
      | late => net.close; late; return failed
      | failed => close it=conn; reasonText; return failed
    take
      | bad => net.close; noAnswer; return failed
      | whole => net.close; return got
    isOver
      | yes => net.close; late; return failed

/-- asks another server without TLS, and gives its answer whatever its status is, with a body of at most `most` bytes. **Anybody on the way can read and change both**, so take it for this computer and for networks that you trust, and `httpsClient.ask` for all else. An answer that names another place is given like any other: its `location` is not followed.

`notAsked`: nothing of the request was sent, so to ask again does no harm. `failed`: **nobody knows whether the other side has done what was asked**. Both have a line for people. `seconds` is for each step -/
tsu part ask (request : Request, most : nat, seconds : nat) -> got (reply : Reply) | notAsked (text : text) | failed (text : text)
  written data=asked
    | bad => return notAsked
  dns.server
    | bad => noServer; return notAsked
  dns.connectTo
    | failed => oneLine; return notAsked
  -- The end of a long body goes out at once, and does not wait until the other side has said that it has the rest.
  noDelay
    | err => close it=conn; reasonText; return notAsked
  net.sendAll data=asked
    | failed => close it=conn; reasonText; return failed
  receiveReply
    | failed => return failed
  return got

end Tsunagi.httpClient
