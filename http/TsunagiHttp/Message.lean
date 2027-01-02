module
public import TsunagiHttp.Words
public import Tsunagi.Gzip
public import Tsunagi.Log
public import Tsunagi.Data.Date
/-! HTTP/1.1 as RFC 9110 and RFC 9112 have it, without any connection: what a request says, where its body ends, and the bytes of an answer.

Whatever two servers could read in two ways is refused here: two lengths, a length together with chunks, a space before the colon, a line that is folded or ends without CR. If one of them stands before the other, somebody could hide a second request in such a place. -/

@[expose] public section
namespace Tsunagi.http

/-! ## Requests -/

structure Request where
  method : String := ""
  /-- The path and what comes after `?`, as the client wrote it. `*` for `OPTIONS *`. -/
  target : String := ""
  /-- In small letters, with the port if the client wrote one. Empty only if the client named none, which HTTP/1.0 allows. -/
  host : String := ""
  /-- The names are in small letters. -/
  headers : List (String × String) := []
  /-- HTTP/1.0. -/
  old : Bool := false
  /-- What a line of the log shows of this request. At first that is what the program gave to `welcomeAs`, and nothing of what the client wrote, since that may be secret. The program adds what may be seen: `{ request with context := request.context.and "path" request.path }`. -/
  context : log.Fields := {}

instance : log.Spread Request := ⟨(·.context.all.get)⟩

/-- All values of a header, in their order. The name is in small letters. -/
def Request.all (r : Request) (name : String) : List String := (r.headers.filter (·.1 == name)).map (·.2)
/-- The value of a header. If it is there more than once, all of them with `, ` between them, which means the same. -/
def Request.header (r : Request) (name : String) : Option String :=
  match r.all name with | [] => none | l => some (", ".intercalate l)
/-- What comes before `?`, as the client wrote it. -/
def Request.path (r : Request) : String := (r.target.takeWhile (· != '?')).toString
/-- What comes after `?`, or nothing. -/
def Request.query (r : Request) : String := ((r.target.dropWhile (· != '?')).drop 1).toString
/-- For logs and numbers. Clients can write anything as a method, and what is not a usual one is `other` here. -/
def usualMethod (method : String) : String := if ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"].contains method then method else "other"
/-- `GET`, or `HEAD`, which asks for the same without its body. The library leaves the body out by itself. -/
def Request.reads (r : Request) : Bool := r.method == "GET" || r.method == "HEAD"
/-- Whether a page of another site made the browser send this (CSRF). The browser adds the cookies of our site to it, so it looks as if the user wanted it. Browsers say where a request comes from, and no page can change that: in `Sec-Fetch-Site` over HTTPS and on localhost, else in `Origin`. If neither is there, it is no browser, or a very old one, and passes. `GET` and `HEAD` always pass, as links from other sites are welcome: so change nothing at one. With a `scheme`, such as `https://`, an `Origin` must begin with it. Without one both do, as behind a proxy nobody here knows which it is. -/
def Request.foreign (r : Request) (scheme : String := "") : Bool :=
  !r.reads && match r.all "sec-fetch-site" with
    -- `same-site` is another computer of the same domain, and that is not us.
    | [] => !(r.all "origin").all fun o => (if scheme.isEmpty then ["http://", "https://"] else [scheme]).any fun s => o.toLower == s ++ r.host
    | l => !l.all fun s => s == "same-origin" || s == "none"

/-- What of the body is still to come. -/
inductive Body
  | size (left : Nat)
  /-- Before the line with the size of a chunk. -/
  | chunk
  /-- Inside of a chunk. -/
  | inside (left : Nat)
  /-- Behind a chunk, before the end of its line. -/
  | behind
  /-- Behind the last chunk. There may be more headers, which are thrown away. `seen`: how long they were until now. -/
  | trailer (seen : Nat)
  | whole
  /-- It makes no sense, or came too late. So nobody knows where the next request would begin. -/
  | lost
  /-- For `readHead`, which does not look. -/
  | unread

/-- What the access log has to know of a request until its answer has ended, see `Log.lean`. -/
structure Note where
  /-- What all lines about this client show. -/
  peer : log.Fields := {}
  /-- When the request was there. `none`: there will be no line. -/
  began : Option Time := none
  /-- What the lines about this request show. -/
  made : log.Made := .nothing
instance : log.Spread Note := ⟨(·.made.fields)⟩

/-- What the library knows of a request that has no answer yet. -/
structure Exchange where
  note : Note := {}
  request : Request := {}
  /-- Whether the client wants to go on after the answer. -/
  stays : Bool := false
  /-- The client sends the body only after `100 Continue`. -/
  waits : Bool := false
  body : Body := .unread
  /-- What has come, and nobody has looked at. -/
  rest : ByteArray := .empty
  /-- How many answers the client had before. -/
  count : Nat := 0
  /-- Whether it is counted already among those who stay without a request, see `limitIdle`. -/
  counted : Bool := false

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
/-- What names of methods and headers are made of. -/
def isToken (s : String) : Bool := !s.isEmpty && s.all fun c =>
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isDigit c || c == '-' || "!#$%&'*+.^_`|~".contains c
def isBlank (c : Char) : Bool := c == ' ' || c == '\t'
def trimmed (s : String) : String := ((s.dropWhile isBlank).dropEndWhile isBlank).toString
/-- The parts of a list, in small letters. -/
def listed (values : List String) : List String :=
  (values.flatMap (·.splitOn ",")).map (fun s => (trimmed s).toLower) |>.filter (!·.isEmpty)

/-- Whether the client can unpack gzip, and wants to: `gzip;q=0` says no. -/
def Request.unpacks (r : Request) : Bool :=
  let all := (listed (r.all "accept-encoding")).map fun s => (s.replace " " "").splitOn ";"
  let wants (more : List String) := !more.any fun q => q.startsWith "q=" && (q.drop 2).all fun c => c == '0' || c == '.'
  !r.old && match all.find? fun l => l.head? == some "gzip" || l.head? == some "x-gzip" with
    | some (_ :: more) => wants more
    | _ => match all.find? fun l => l.head? == some "*" with | some (_ :: more) => wants more | _ => false

def isPort (s : String) : Bool := s.length ≤ 5 && s.all isDigit
/-- A name or an address, and perhaps a port. -/
def isHost (s : String) : Bool :=
  let plain (s : String) := s.all fun (c : Char) => c.isAlphanum || c == '.' || "-_~!$&'()*+,;=%".contains c
  -- Without a port.
  if plain s then true
  else if s.startsWith "[" then match (s.drop 1).toString.splitOn "]" with
    | [a, p] => !a.isEmpty && a.all (fun c => c.isAlphanum || c == ':' || c == '.' || c == '%') && (p.isEmpty || (p.startsWith ":" && isPort (p.drop 1).toString))
    | _ => false
  else match s.splitOn ":" with | [n] => plain n | [n, p] => !n.isEmpty && plain n && isPort p | _ => false

/-- Why a request is refused. -/
structure Refusal where
  status : Nat
  says : String

/-- The target, and the host if it is in there: a client may write `http://host/path`, and then `Host` does not count. -/
def targetOf (method target : String) : Except Refusal (String × Option String) :=
  let bad := Except.error ⟨400, "This is no address.\n"⟩
  if !(target.all fun c => 0x20 < c.toNat && c.toNat < 0x7f && c != '#') then bad
  else if target.length > 8192 then .error ⟨414, "The address is too long.\n"⟩
  else if target.startsWith "/" then .ok (target, none)
  else if target == "*" && method == "OPTIONS" then .ok (target, none)
  else
    let small := target.toLower
    let start := if small.startsWith "http://" then 7 else if small.startsWith "https://" then 8 else 0
    if start == 0 then bad else
    let rest := (target.drop start).toString
    let host := (rest.takeWhile fun c => c != '/' && c != '?').toString
    let path := (rest.drop host.length).toString
    if host.isEmpty || !isHost host then bad
    else .ok (if path.startsWith "/" then path else "/" ++ path, some host)

/-- The place of the first byte from `i` on that `p` does not want, or `stop`. -/
@[specialize] def past (p : UInt8 → Bool) (b : ByteArray) (stop : Nat) : (fuel : Nat) → (i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i => if i < stop && p b[i]! then past p b stop fuel (i + 1) else i
/-- What is there as text. Whoever cuts valid UTF-8 beside an ASCII character gets valid UTF-8. -/
def textAt (b : ByteArray) (i stop : Nat) : String := (String.fromUTF8? (b.extract i stop)).getD ""
def isTokenByte (c : UInt8) : Bool :=
  (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || (48 ≤ c && c ≤ 57) || c == 45 || "!#$%&'*+.^_`|~".contains (Char.ofNat c.toNat)
/-- The header in this line of `b`. -/
def headerIn (b : ByteArray) (line : Nat × Nat) : Option (String × String) :=
  let (start, stop) := line
  let blank (c : UInt8) := c == 32 || c == 9
  let colon := past isTokenByte b stop (stop - start) start
  -- A space before the colon, or at the begin of the line, is no part of a name.
  if colon == start || colon ≥ stop || b[colon]! != 58 then none else
  let first := past blank b stop (stop - colon) (colon + 1)
  let rec last : (fuel : Nat) → (i : Nat) → Nat
    | 0, i => i
    | fuel + 1, i => if i > first && blank b[i - 1]! then last fuel (i - 1) else i
  some ((textAt b start colon).toLower, textAt b first (last (stop - first) stop))
def headerOf (line : String) : Option (String × String) := let b := line.toUTF8; headerIn b (0, b.size)

/-- How long the body is. -/
def bodyOf (old : Bool) (headers : List (String × String)) : Except Refusal Body :=
  let values (name : String) := (headers.filter (·.1 == name)).map (·.2)
  let bad := Except.error ⟨400, "Nobody can say where this body ends.\n"⟩
  match values "transfer-encoding", values "content-length" with
  | [], [] => .ok .whole
  | [], [n] =>
    if n.isEmpty || !n.all isDigit then bad
    else if n.length > 15 then .error ⟨413, "The body is too long.\n"⟩
    else .ok (match n.toNat?.getD 0 with | 0 => .whole | n => .size n)
  | how, [] =>
    if old then bad
    else match listed how with
      | ["chunked"] => .ok .chunk
      | l => if l.getLast? == some "chunked" && !l.dropLast.contains "chunked" then .error ⟨501, "Chunks are fine, but nothing else besides.\n"⟩ else bad
  | _, _ => bad

/-- Where the lines of a head begin and end. `none`: there is a control character other than a tab, or CR and LF do not stand together. -/
def linesOf (b : ByteArray) : (fuel : Nat) → (i start : Nat) → (lines : Array (Nat × Nat)) → Option (Array (Nat × Nat))
  | 0, _, _, _ => none
  | fuel + 1, i, start, lines =>
    if h : i < b.size then
      let c := b[i]
      if (c ≥ 32 && c != 127) || c == 9 then linesOf b fuel (i + 1) start lines
      else if c == 13 && b[i + 1]? == some 10 then linesOf b fuel (i + 2) (i + 2) (lines.push (start, i))
      else none
    else some (lines.push (start, b.size))

/-- `rest`: what came behind the head. Every request comes through here, so it is read in place, and only what stays becomes a text. -/
def requestOf (head rest : ByteArray) : Except Refusal Exchange := do
  let bad := Refusal.mk 400 "This is no request.\n"
  -- An old client may have written a header in Latin-1.
  let head := if head.validateUTF8 then head else (String.ofList (head.toList.map fun b => Char.ofNat b.toNat)).toUTF8
  let some all := linesOf head (head.size + 1) 0 0 #[] | throw bad
  let some (_, stop) := all[0]? | throw bad
  let lines := (all.toList).drop 1
  let word (i : Nat) := past (· != 32) head stop (stop - i) i
  let one := word 0
  let two := word (one + 1)
  if two ≥ stop then throw bad
  let method := textAt head 0 one
  let target := textAt head (one + 1) two
  let version := two + 1
  if !isToken method then throw bad
  let digit (i : Nat) := 48 ≤ head[i]! && head[i]! ≤ 57
  if stop - version != 8 || !("HTTP/".toUTF8 == head.extract version (version + 5)) || !digit (version + 5) || head[version + 6]! != 46 || !digit (version + 7) then throw bad
  if head[version + 5]! != 49 then throw ⟨505, "Only HTTP/1.0 and HTTP/1.1.\n"⟩
  let old := head[version + 7]! == 48
  if method == "CONNECT" then throw ⟨501, "This is no proxy.\n"⟩
  let (target, inside) ← targetOf method target
  if lines.length > 100 then throw ⟨431, "There are too many headers.\n"⟩
  let some headers := lines.mapM (headerIn head) | throw ⟨400, "This is no header.\n"⟩
  let values (name : String) := (headers.filter (·.1 == name)).map (·.2)
  let host ← match values "host" with
    | [] => if old then pure "" else throw ⟨400, "There is no Host.\n"⟩
    | [h] => if isHost h then pure h else throw ⟨400, "This is no Host.\n"⟩
    | _ => throw ⟨400, "There is more than one Host.\n"⟩
  let body ← bodyOf old headers
  let connection := listed (values "connection")
  return {
    request := { method, target, headers, old, host := (inside.getD host).toLower }
    stays := !connection.contains "close" && (!old || connection.contains "keep-alive")
    waits := !old && rest.isEmpty && !(body matches .whole) && (listed (values "expect")).contains "100-continue"
    body, rest }

inductive Scan
  | none
  /-- A line without CR at its end. -/
  | bad
  /-- The first byte behind the empty line. -/
  | «end» (at_ : Nat)
/-- Looks for the empty line behind a head, from `i` on. -/
def scan (b : ByteArray) : (fuel : Nat) → (i : Nat) → Scan
  | 0, _ => .none
  | fuel + 1, i =>
    if h : i < b.size then
      if b[i] != 10 then scan b fuel (i + 1)
      else if i == 0 || b[i - 1]! != 13 then .bad
      else if i ≥ 3 && b[i - 2]! == 10 then .end (i + 1)
      else scan b fuel (i + 1)
    else .none
/-- Empty lines before a request mean nothing. Some clients send one behind a body. -/
def withoutEmpty (b : ByteArray) : (fuel : Nat) → (i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i => if b[i]? == some 13 && b[i + 1]? == some 10 then withoutEmpty b fuel (i + 2) else i

/-- How long a head may be. -/
def longestHead : Nat := 16384

/-! ## Bodies in chunks -/

def hexOf (l : List UInt8) : Option Nat :=
  if l.isEmpty || l.length > 15 then none
  else l.foldlM (fun n c => (hex.value c).map fun d => 16 * n + d.toNat) 0
def lineEnd (b : ByteArray) : (fuel : Nat) → (i : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, i => if h : i < b.size then (if b[i] == 10 then some i else lineEnd b fuel (i + 1)) else none
/-- No control character but a tab, up to the CR before `last`. -/
def lineIsPlain (b : ByteArray) (i last : Nat) : Bool :=
  last > i && b[last - 1]! == 13 && (b.extract i (last - 1)).toList.all fun c => (c ≥ 32 && c != 127) || c == 9

inductive Step
  | got (data : ByteArray) (body : Body) (at_ : Nat)
  | whole (at_ : Nat)
  | more (body : Body) (at_ : Nat)
  | bad
/-- Takes chunks out of `b`, from `i` on, as far as they are there. `out` is what they held until now. -/
def chunks (b : ByteArray) : (fuel : Nat) → (i : Nat) → Body → (out : ByteArray) → Step
  | 0, _, _, _ => .bad
  | fuel + 1, i, body, out =>
    let stop (body : Body) (i : Nat) : Step := if out.isEmpty then .more body i else .got out body i
    match body with
    | .chunk => match lineEnd b 260 i with
      | none => if b.size - i ≥ 260 then .bad else stop .chunk i
      | some last =>
        if !lineIsPlain b i last then .bad else
        -- Behind a `;` there may be more, which nobody needs to understand.
        let line := (b.extract i (last - 1)).toList
        let digits := line.takeWhile fun c => c != 0x3b && c != 32 && c != 9
        let behind := (line.drop digits.length).dropWhile fun c => c == 32 || c == 9
        if !behind.isEmpty && behind.head? != some 0x3b then .bad else
        match hexOf digits with
        | none => .bad
        | some 0 => chunks b fuel (last + 1) (.trailer 0) out
        | some n => chunks b fuel (last + 1) (.inside n) out
    | .inside n =>
      let have_ := min n (b.size - i)
      if have_ == 0 then stop (.inside n) i
      else chunks b fuel (i + have_) (if have_ == n then .behind else .inside (n - have_)) (out ++ b.extract i (i + have_))
    | .behind =>
      if b.size < i + 2 then (if b.size == i + 1 && b[i]! != 13 then .bad else stop .behind i)
      else if b[i]! == 13 && b[i + 1]! == 10 then chunks b fuel (i + 2) .chunk out else .bad
    | .trailer seen => match lineEnd b 4100 i with
      | none => if seen + (b.size - i) ≥ 4096 then .bad else stop (.trailer seen) i
      | some last =>
        if !lineIsPlain b i last || seen + (last - i) ≥ 4096 then .bad
        else if last == i + 1 then (if out.isEmpty then .whole (last + 1) else .got out .whole (last + 1))
        else chunks b fuel (last + 1) (.trailer (seen + (last + 1 - i))) out
    | _ => .bad

/-- The next piece of the body, if it is there already. -/
def Exchange.step (now : Exchange) : Step :=
  match now.body with
  | .whole => .whole 0
  | .lost | .unread => .bad
  | .size n =>
    let have_ := min n now.rest.size
    if have_ == 0 then .more now.body 0
    else .got (now.rest.extract 0 have_) (if have_ == n then .whole else .size (n - have_)) have_
  -- Each turn takes a byte or more, or goes from the inside of a chunk to what is behind it.
  | body => chunks now.rest (2 * now.rest.size + 4) 0 body .empty

/-- What belongs to the next request, if this one is all there. What the program has not read of the body is thrown away. -/
def Exchange.nextOne (now : Exchange) : Option ByteArray :=
  match now.step with
  | .whole at_ => some (now.rest.extract at_ now.rest.size)
  | .got _ .whole at_ => some (now.rest.extract at_ now.rest.size)
  | _ => none

/-- Without what is there of the body. Nobody knows where a body ends that makes no sense, so then all is thrown away. -/
def Exchange.pastBody (now : Exchange) : Exchange := go (now.rest.size + 2) now
where
  go : Nat → Exchange → Exchange
    | 0, now => now
    | n + 1, now => match now.step with
      | .got _ body i => go n { now with body, rest := now.rest.extract i now.rest.size }
      | .whole i => { now with body := .whole, rest := now.rest.extract i now.rest.size }
      | .more body i => { now with body, rest := now.rest.extract i now.rest.size }
      | .bad => { now with body := .lost, rest := .empty }
/-- Whether something of the client may still be on its way. To close then would break the connection off, and the answer could get lost. -/
def Exchange.unfinished (now : Exchange) : Bool := !(now.body matches .unread) && (match now.nextOne with | some rest => !rest.isEmpty | none => true)
/-- Whether the client will be here without a request after this answer: it stays, and has sent nothing more yet. -/
def Exchange.willIdle (now : Exchange) : Bool := now.stays && now.nextOne.any (·.isEmpty)
def Exchange.head (now : Exchange) : Bool := now.request.method == "HEAD"

/-! ## Answers -/

/-- A whole answer. The library adds the length, the date, and whether the connection stays. -/
structure Answer where
  status : Nat := 200
  /-- What is in the body, such as `text/html; charset=utf-8`. Empty: nothing is said. -/
  type : String := "text/plain; charset=utf-8"
  /-- More headers. A control character in one is left out, so whatever is in a value, it is one line. If there is an `ETag`, a client that has the same already gets a 304. -/
  headers : List (String × String) := []
  body : ByteArray := .empty
  /-- Whether it may go out packed (gzip), if the client can unpack it. Say no if there is a secret in it together with something that others can choose, such as the words of a search: from the length alone, somebody who can read along could guess the secret, also with TLS. -/
  packs : Bool := false

def Answer.text (body : String) (status : Nat := 200) : Answer := { status, body := body.toUTF8 }
def Answer.html (body : String) (status : Nat := 200) : Answer := { status, type := "text/html; charset=utf-8", body := body.toUTF8 }
def Answer.json (body : String) (status : Nat := 200) : Answer := { status, type := "application/json", body := body.toUTF8 }
/-- 303: the browser goes there with GET, also after a form. -/
def Answer.goTo (place : String) (status : Nat := 303) : Answer := { status, type := "", headers := [("Location", place)] }
/-- One more header. -/
def Answer.with (a : Answer) (name value : String) : Answer := { a with headers := a.headers ++ [(name, value)] }

/-- The same, but it may go out packed. -/
def Answer.packed (a : Answer) : Answer := { a with packs := true }

/-- Seconds since 1970, as HTTP writes them: `Sun, 06 Nov 1994 08:49:37 GMT`. -/
def dateText (seconds : Nat) : String :=
  -- Every answer has one. So the time of day is reckoned here, and only the day by `Std.Time`.
  let d := Std.Time.PlainDate.ofEpochDay (.ofNat (seconds / 86400))
  let time := seconds % 86400
  let two (s : String) (n : Nat) := (s.push (Char.ofNat (48 + n / 10))).push (Char.ofNat (48 + n % 10))
  let day := ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"][seconds / 86400 % 7]!
  let month := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][d.month.val.toNat - 1]!
  let s := two (day ++ ", ") d.day.val.toNat ++ " " ++ month ++ " " ++ toString d.year ++ " "
  two ((two ((two s (time / 3600)).push ':') (time / 60 % 60)).push ':') (time % 60) ++ " GMT"

/-- How the other side finds the end of the body. -/
inductive Length
  | size (n : Nat)
  | chunks
  /-- Where the connection ends. -/
  | close

/-- Answers that never have a body. -/
def bodiless (status : Nat) : Bool := status == 204 || status == 304
/-- What is shorter gets no smaller, or not by much. -/
def leastPacked : Nat := 1000
/-- Whether this can go out packed to those who want it. -/
def Answer.canPack (a : Answer) : Bool := a.packs && !bodiless a.status && a.status != 206 && !a.headers.any (·.1.toLower == "content-encoding")
/-- What the head says then. Whoever keeps answers for others must know that not everybody gets the same. -/
def Answer.varies (a : Answer) : Answer := a.with "Vary" "Accept-Encoding"
/-- A tag then only says that both mean the same, and not that they are the same bytes. -/
def Answer.weak (a : Answer) : Answer :=
  { a with headers := a.headers.map fun (n, v) => (n, if n.toLower == "etag" && !v.startsWith "W/" then "W/" ++ v else v) }
def Answer.isPacked (a : Answer) : Answer := a.with "Content-Encoding" "gzip"
/-- The types of files that get smaller. Pictures and films are packed already. -/
def getsSmaller (type : String) : Bool :=
  type.startsWith "text/" || ["application/json", "application/wasm", "application/manifest+json", "image/svg+xml"].contains type
/-- What a program cannot say itself, since the library does. -/
def ours : List String := ["content-length", "transfer-encoding", "connection", "date", "keep-alive", "upgrade", "trailer"]

/-- The lines of a head. -/
def headLines (a : Answer) (length : Length) (stays : Bool) (old : Bool) (today : Nat) : List String :=
  ([s!"HTTP/1.1 {statusLine a.status}", s!"Date: {dateText today}"]
  ++ (if a.type.isEmpty || a.status == 304 then [] else [s!"Content-Type: {a.type}"])
  ++ (if bodiless a.status then [] else match length with
    | .size n => [s!"Content-Length: {n}"]
    | .chunks => ["Transfer-Encoding: chunked"]
    | .close => [])
  ++ (if !stays then ["Connection: close"] else if old then ["Connection: keep-alive"] else [])
  ++ (a.headers.filter fun h => isToken h.1 && !ours.contains h.1.toLower && (a.type.isEmpty || h.1.toLower != "content-type")).map fun h => s!"{h.1}: {h.2}").map plainHeader

/-- **Whatever a program puts into an answer, no header can end its line, and so none can add another one.** -/
theorem headLines_plain (a : Answer) (length : Length) (stays old : Bool) (today : Nat) :
    ∀ l ∈ headLines a length stays old today, ∀ c ∈ l.toList, c.val ≥ 32 := by
  intro l h c hc
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
  exact plainHeader_plain s c hc

def headBytes (a : Answer) (length : Length) (stays old : Bool) (today : Nat) : ByteArray :=
  ((headLines a length stays old today).foldl (fun s l => s ++ l ++ "\r\n") "" ++ "\r\n").toUTF8

/-- A piece of a body in chunks. An empty one would mean that this was all. -/
def chunkOf (data : ByteArray) : ByteArray :=
  if data.isEmpty then .empty else (String.ofList (Nat.toDigits 16 data.size) ++ "\r\n").toUTF8 ++ data ++ "\r\n".toUTF8

/-- What became of an answer. In a line of the log it is `status=200 bytes=1234 whole=true`. -/
structure Sent where
  /-- What the client got, which is 304 if it has the same already, and not always what the program said. -/
  status : Nat := 0
  /-- What Linux took of it, with the head. If the client has gone in the middle of a piece, that piece is not in it. -/
  bytes : Nat := 0
  /-- Whether Linux took all of it. What a client that goes then has really read, nobody knows. -/
  whole : Bool := false
  deriving Repr, DecidableEq
instance : log.Spread Sent := ⟨fun s => [("status", log.shown s.status), ("bytes", log.shown s.bytes), ("whole", log.shown s.whole)]⟩

/-- An answer whose head is sent. -/
structure Out where
  /-- With the piece that goes out just now. -/
  sent : Sent := {}
  /-- How much of the body is missing, if that was said. -/
  left : Option Nat := none
  chunked : Bool := false
  /-- There is no body, since the client asked with `HEAD`, or the status has none. -/
  bare : Bool := false
  now : Exchange := {}
  pack : Option gzip.Packing := none
  /-- What has come of the next request, if the connection stays. -/
  next : Option ByteArray := none

/-- What has to be packed first, if that is worth it. -/
def Out.toPack (out : Out) (data : ByteArray) : Option gzip.Packing := if out.bare || data.size < leastPacked then none else out.pack
/-- A piece that is packed already. -/
def Out.packed (out : Out) (packing : gzip.Packing) (data : ByteArray) : Out × ByteArray :=
  ({ out with pack := some packing }, if out.chunked then chunkOf data else data)
/-- A piece of the body as it goes over the connection. -/
def Out.wrap (out : Out) (data : ByteArray) : Out × ByteArray :=
  if out.bare || data.isEmpty then (out, .empty) else
  let (out, data) := match out.pack with
    | some p => let (p, data) := p.add data; ({ out with pack := some p }, data)
    | none => (out, data)
  (out, if out.chunked then chunkOf data else data)
/-- What comes before the first piece. -/
def Out.start (out : Out) : ByteArray := if out.pack.isSome && !out.bare then chunkOf gzip.start else .empty
/-- What comes behind the last one. -/
def Out.stop (out : Out) : ByteArray :=
  (match out.pack with | some p => chunkOf p.stop | none => .empty) ++ (if out.chunked then "0\r\n\r\n".toUTF8 else .empty)
def Out.adds (out : Out) (data : ByteArray) : Out := { out with sent := { out.sent with bytes := out.sent.bytes + data.size } }
/-- After the last piece and what comes behind it. -/
def Out.ended (out : Out) : Sent := { out.sent with bytes := out.sent.bytes + (if out.chunked && !out.bare then out.stop.size else 0), whole := true }

/-! ## What the client has already -/

/-- Whether one of the tags in a header is this one. `weak`: whether `W/` makes no difference. -/
def tagIn (values : List String) (tag : String) (weak : Bool) : Bool :=
  let plain (s : String) : String := if weak && s.startsWith "W/" then (s.drop 2).toString else s
  (values.flatMap (·.splitOn ",")).any fun s => trimmed s == "*" || (plain (trimmed s) == plain tag && !(plain tag).startsWith "W/")

/-- Whether the client has what we would send. A date counts only if it is the same as ours, as nginx has it: so a file that was put back from an older copy is sent again. -/
def Request.has (r : Request) (tag changed : Option String) : Bool :=
  r.reads && match r.all "if-none-match", tag with
  | [], _ => changed.isSome && r.header "if-modified-since" == changed
  | l, some tag => tagIn l tag true
  | _, none => false
/-- Whether the client wants this only if it still is what it knows, and it is not. -/
def Request.differs (r : Request) (tag : Option String) : Bool :=
  match r.all "if-match", tag with
  | [], _ => false
  | l, some tag => !tagIn l tag false
  | l, none => !(listed l).contains "*"

/-- The same answer, but without what the client has already. -/
def Request.fresh (r : Request) (a : Answer) : Answer :=
  let value (name : String) := (a.headers.find? (·.1.toLower == name)).map (·.2)
  if a.status == 200 && r.has (value "etag") (value "last-modified") then { a with status := 304, body := .empty } else a

inductive Range
  | all
  | part (first last : Nat)
  /-- It begins behind the end. -/
  | outside
def cut (size first last : Nat) : Range :=
  let last := min last (size - 1)
  if first ≤ last ∧ last < size then .part first last else .outside
/-- What of a file of `size` bytes is asked for. More than one range at once is not done, and then the client gets all of it, which is allowed. -/
def rangeOf (r : Request) (size : Nat) (tag changed : Option String) : Range :=
  let number (s : String) : Option Nat := if s.isEmpty || s.length > 18 || !s.all isDigit then none else s.toNat?
  -- With `If-Range`, the client has a piece already, and needs the rest only if it is of the same file.
  let same := match r.all "if-range" with
    | [] => true
    | [v] => some v == tag || some v == changed
    | _ => false
  match r.method, same, r.all "range" with
  | "GET", true, [v] =>
    if !v.toLower.startsWith "bytes=" then .all else
    match (trimmed (v.drop 6).toString).splitOn "-" with
    | [a, b] => match a.isEmpty, number a, b.isEmpty, number b with
      | false, some a, true, _ => cut size a (size - 1)
      | false, some a, false, some b => if a ≤ b then cut size a b else .all
      | true, _, false, some n => if n == 0 then .outside else cut size (size - n) (size - 1)
      | _, _, _, _ => .all
    | _ => .all
  | _, _, _ => .all

theorem cut_inside {size a b first last : Nat} (h : cut size a b = .part first last) : first ≤ last ∧ last < size := by
  simp only [cut] at h; split at h
  · next ok => cases h; exact ok
  · cases h

/-- **What is sent of a file is always inside of it.** -/
theorem rangeOf_inside {r : Request} {size : Nat} {tag changed : Option String} {first last : Nat}
    (h : rangeOf r size tag changed = .part first last) : first ≤ last ∧ last < size := by
  simp only [rangeOf] at h
  repeat' first | exact cut_inside h | cases h; done | split at h

end Tsunagi.http
