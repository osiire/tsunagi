module
public import TsunagiHttp.Revocation
public import TsunagiHttp.Message
/-! For who asks another server over TLS, and wants a whole answer: one request for each connection, with HTTP/1.1. Answers in chunks are read too. It does not follow an answer that names another place. -/

@[expose] public section
namespace Tsunagi.httpsClient

/-- A whole answer of another server. -/
structure Reply where
  status : Nat
  /-- The names are in small letters. -/
  headers : List (String × String) := []
  body : ByteArray := .empty

/-- How far an answer has been read. -/
inductive Reading
  /-- What there is of the head. -/
  | head (seen : ByteArray)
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
  -- 100 to 199 are no whole answers, and we ask for nothing that has them.
  guard (200 ≤ status)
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

/-- Goes on with what came. `bad`: this is no answer, or its body has more than `most` bytes. -/
def Reading.take (r : Reading) (data : ByteArray) (most : Nat) : Next :=
  match r with
  | .toEnd reply pieces => if pieces.size + data.size > most then .bad else .more (.toEnd reply (pieces.add data))
  | .body reply left rest pieces => bodyStep reply most 4 left (rest ++ data) pieces
  | .head seen =>
    let all := seen ++ data
    match http.scan all all.size (seen.size - 1) with
    | .bad => .bad
    | .none => if all.size > 65536 then .bad else .more (.head all)
    | .end at_ =>
      match replyOf (all.extract 0 (at_ - 4)) with
      | none => .bad
      | some reply =>
        let rest := all.extract at_ all.size
        if http.bodiless reply.status then .whole reply
        else if !reply.headers.any (fun h => h.1 == "content-length" || h.1 == "transfer-encoding") then
          if rest.size > most then .bad else .more (.toEnd reply (({} : http.Pieces).add rest))
        else match http.bodyOf false reply.headers with
          | .ok left => bodyStep reply most 4 left rest {}
          | .error _ => .bad

tsu function nothing -> ok (reading : Reading) := ok (.head .empty)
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

/-- `bad`: `host`, `path` or `type` has something in it that cannot stand there -/
tsu function postOf (host : text, port : nat, path : text, type : text, body : bytes) -> ok (data : bytes) | bad :=
  if !(httpClient.plain host && httpClient.plain path && path.startsWith "/" && http.plainHeader type == type) then bad else
  let host := if host.contains ':' then s!"[{host}]" else host
  let host := if port == 443 then host else s!"{host}:{port}"
  ok (s!"POST {path} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: tsunagi\r\nAccept: */*\r\nContent-Type: {type}\r\nContent-Length: {body.size}\r\nConnection: close\r\n\r\n".toUTF8 ++ body)

tsu function noRequest -> ok (text : text) := ok "this cannot be asked"
tsu function noServer -> ok (text : text) := ok "DNS_SERVER must be like 127.0.0.53:53"
tsu function calledBack -> ok (text : text) := ok "the certificate was called back"
tsu function notKnown (why : reason) -> ok (text : text) := ok s!"nobody knows whether the certificate was called back: {why.text}"
tsu function noAnswer -> ok (text : text) := ok "that is no answer of a web server, or it is too long"
tsu function cutOff -> ok (text : text) := ok "the answer was cut off"
tsu function late -> ok (text : text) := ok "the answer took too long"
tsu function oneLine (text : text) -> ok (text : text) := ok text.trimAscii.toString

/-- a whole answer, of at most `most` bytes. The other side has `seconds` for all of it -/
tsu part receiveReply (conn : secure, most : nat, seconds : nat) -> got (reply : Reply) | failed (text : text)
  nothing
  after
  repeat
    receive most=65536
      | eof =>
        tls.close
        atEnd
          | bad => cutOff; return failed
        return got
      | cut => close it=conn; cutOff; return failed
      | err => close it=conn; reasonText; return failed
      | again =>
        waitRead
          | timeout => tls.close; late; return failed
          | err => close it=conn; reasonText; return failed
        continue
    take
      | bad => tls.close; noAnswer; return failed
      | whole => tls.close; return got
    isOver
      | yes => tls.close; late; return failed

/-- sends `body` to `https://host:port/path` and gives the answer, whatever its status is. The other side must have a certificate for `host` from somebody in `trust`, and it must not have been called back: if that cannot be found out, nothing is sent (see `revocation.check`; the lists come over HTTP, so port 80 must be open to the outside). `failed` has a line for people. After it, **nobody knows whether the other side has done what was asked**, unless there was no connection. `seconds` is for each step -/
tsu part post (host : text, port : nat, path : text, type : text, body : bytes, trust : trust, most : nat, seconds : nat) -> got (reply : Reply) | failed (text : text)
  postOf data=asked
    | bad => noRequest; return failed
  dns.server
    | bad => noServer; return failed
  dns.connectTo
    | failed => oneLine; return failed
  tls.agree
    | failed => reasonText; return failed
  revocation.check
    | revoked => close it=conn; calledBack; return failed
    | unknown => tls.close; notKnown; return failed
  tls.sendAll data=asked
    | failed => close it=conn; reasonText; return failed
  receiveReply
    | failed => return failed
  return got

end Tsunagi.httpsClient
