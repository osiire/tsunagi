module
public import TsunagiGrpc.Hpack
public import Std.Data.HashMap
/-! HTTP/2 (RFC 9113) as gRPC needs it, without any connection: what came goes into `Link.feed`, and `Link.pull` says what to send. It is the same for both sides. There is one `Link` for each connection, and in it one `Stream` for each call. -/

@[expose] public section
namespace Tsunagi.http2

/-! ## Numbers of errors, and frames -/

namespace fault
def none := 0
def protocol := 1
def «internal» := 2
def flow := 3
def closed := 5
def size := 6
def refused := 7
def cancel := 8
def compression := 9
def calm := 11
/-- Not of HTTP/2: the connection has ended before the call had. -/
def lost := 4294967296
end fault

def put16 (n : Nat) (out : ByteArray) : ByteArray := (out.push (n / 256).toUInt8).push n.toUInt8
def put32 (n : Nat) (out : ByteArray) : ByteArray := put16 n (put16 (n / 65536) out)
def at16 (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat * 256 + b[i + 1]!.toNat
def at32 (b : ByteArray) (i : Nat) : Nat := at16 b i * 65536 + at16 b (i + 2)
/-- The number of a stream, or of bytes. The highest bit means nothing. -/
def at31 (b : ByteArray) (i : Nat) : Nat := at32 b i % 2147483648

def putHead (size kind flags id : Nat) (out : ByteArray) : ByteArray := put32 id (((put16 size (out.push (size / 65536).toUInt8)).push kind.toUInt8).push flags.toUInt8)
def putFrame (kind flags id : Nat) (body : ByteArray) (out : ByteArray) : ByteArray := putHead body.size kind flags id out ++ body
/-- The most in a frame that we take or send. More is allowed only to who asks for it. -/
def frameMost : Nat := 16384
/-- Headers, in several frames if need be. -/
def putHeaders (id : Nat) (last : Bool) (h : Headers) (out : ByteArray) : ByteArray := Id.run do
  let b := writeHeaders h
  let pieces := max 1 ((b.size + frameMost - 1) / frameMost)
  let mut out := out
  for k in [0:pieces] do
    let flags := (if k + 1 == pieces then 4 else 0) + if k == 0 && last then 1 else 0
    out := putFrame (if k == 0 then 1 else 9) flags id (b.extract (k * frameMost) ((k + 1) * frameMost)) out
  return out
def preface : ByteArray := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8

/-! ## What there is -/

/-- How much of one call may wait here until somebody takes it, unless a single message is larger. -/
def streamWindow : Nat := 262144
/-- How much may come over a connection until we say that there may be more. We say so at once, since what waits is limited for each call. -/
def linkWindow : Nat := 1048576
/-- How long our headers and theirs may be together. -/
def headersMost : Nat := 16384

structure Stream where
  /-- What the other side has begun with, and whether it has. -/
  headers : Headers := []
  heard : Bool := false
  /-- Our headers are gone, so what we end with is only the rest. -/
  said : Bool := false
  /-- What it has ended with. -/
  trailers : Headers := []
  /-- What came, from `start` on. -/
  came : ByteArray := .empty
  start : Nat := 0
  /-- The other side will send no more. -/
  ended : Bool := false
  /-- How much it may still send. -/
  window : Nat := streamWindow
  /-- How long all of it is, if it has said so, and how much came. -/
  length : Option Nat := none
  got : Nat := 0
  /-- What we have to send, from `sent` on, and how much we may. -/
  out : ByteArray := .empty
  sent : Nat := 0
  room : Int
  /-- We have ended, maybe with trailers, once all of `out` is gone. -/
  closing : Option (Option Headers) := none
  /-- And that is gone too. -/
  done : Bool := false
  /-- It is in `busy`. -/
  queued : Bool := false
  /-- One side has broken it off, for this reason. -/
  broken : Option Nat := none
  /-- The other side did it. So it cannot send any more, while after a word of ours something may still be on the way. -/
  theirs : Bool := false
  /-- The task here has said that it is done with it. -/
  left : Bool := false

def Stream.waiting (s : Stream) : Nat := s.out.size - s.sent
/-- How long the first message is, with the five bytes before it. -/
def Stream.first (s : Stream) : Option Nat := if s.start + 5 ≤ s.came.size then some (5 + at32 s.came (s.start + 1)) else none
def Stream.whole (s : Stream) : Bool := match s.first with | some n => s.start + n ≤ s.came.size | none => false

structure Link where
  server : Bool
  /-- What we call the other side, if we have called it. -/
  name : String := ""
  /-- What came and is no whole frame yet. -/
  came : ByteArray := .empty
  /-- The other side has said the first words, and then its settings. -/
  begun : Bool := false
  /-- `https` over TLS. -/
  scheme : String := "http"
  settled : Bool := false
  table : Table := {}
  /-- Headers that go on in the next frame: whose, whether they are the last of the stream, the bytes, and how many frames there were. -/
  block : Option (Nat × Bool × ByteArray × Nat) := none
  streams : Std.HashMap Nat Stream := ∅
  /-- To send before all else. -/
  control : ByteArray := .empty
  /-- Streams that have something to send and may. -/
  busy : Array Nat := #[]
  room : Int := 65535
  window : Nat := linkWindow
  peerWindow : Nat := 65535
  /-- How many calls there may be at once: for a server ours, for a client what the server says. -/
  most : Nat := 100
  /-- The highest number that the other side has used, and the next one of ours. -/
  last : Nat := 0
  next : Nat := 1
  /-- Those that we have broken off lately. What still comes for them is no mistake. -/
  dropped : List Nat := []
  /-- Frames that cost us something and bring nothing, in the second `noiseAt`. -/
  noise : Nat := 0
  noiseAt : Nat := 0
  /-- We take no new calls. -/
  leaving : Bool := false
  /-- The other side takes none after this one. -/
  gone : Option Nat := none
  /-- It has to end, once `control` is sent. -/
  over : Option String := none
  /-- There is no connection any more, only calls that nobody has looked at since. -/
  closed : Bool := false
  /-- New calls, the newest first. -/
  fresh : List Nat := []

/-- Changes a stream, if it is there. It is taken out meanwhile, so that nothing large is copied. -/
def Link.change (l : Link) (id : Nat) (f : Stream → Stream) : Link :=
  let { streams, .. } := l
  let l := { l with streams := ∅ }
  { l with streams := streams.modify id f }

/-- Says what is wrong, and ends the connection. -/
def Link.fail (l : Link) (code : Nat) (why : String) : Link :=
  if l.over.isSome then l else { l with control := putFrame 7 0 0 (put32 code (put32 l.last .empty)) l.control, over := some why }
def Link.forget (l : Link) (id : Nat) : Link := { l with dropped := (id :: l.dropped).take 200 }
/-- Breaks one call off. -/
def Link.reset (l : Link) (id code : Nat) : Link :=
  let l := (l.change id fun s => { s with broken := s.broken.or (some code), out := .empty, sent := 0 }).forget id
  { l with control := putFrame 3 0 id (put32 code .empty) l.control }
/-- Whether anybody still needs it. -/
def Link.tidy (l : Link) (id : Nat) : Link := match l.streams[id]? with
  | some s =>
    if !s.left || !(s.done || s.broken.isSome) then l else
    -- We are done, and the other side goes on: tell it not to.
    let l := if s.ended || s.broken.isSome then l else { l with control := putFrame 3 0 id (put32 (if l.server then fault.none else fault.cancel) .empty) l.control }.forget id
    { l with streams := l.streams.erase id }
  | none => l
def Link.queue (l : Link) (id : Nat) : Link := match l.streams[id]? with
  | some s => if s.queued || s.broken.isSome || s.done || (s.waiting == 0 && s.closing.isNone) || (s.waiting > 0 && s.room ≤ 0) then l else
      { (l.change id ({ · with queued := true })) with busy := l.busy.push id }
  | none => l
/-- Something that costs us work. Nobody needs many of these in a second. -/
def Link.annoyed (l : Link) (now : Nat) : Link :=
  let l := if l.noiseAt == now then { l with noise := l.noise + 1 } else { l with noise := 1, noiseAt := now }
  if l.noise > 5000 then l.fail fault.calm "too many frames that say nothing" else l

/-! ## The beginning -/

def settings (l : List (Nat × Nat)) : ByteArray := l.foldl (fun out (k, v) => put32 v (put16 k out)) .empty
def Link.hello (l : Link) : Link :=
  let mine := settings ((if l.server then [(3, l.most)] else [(2, 0)]) ++ [(4, streamWindow), (6, headersMost)])
  { l with control := putFrame 8 0 0 (put32 (linkWindow - 65535) .empty) (putFrame 4 0 0 mine (if l.server then .empty else preface)) }
def Link.start (server : Bool) (name : String) (most : Nat) : Link := { server, name, most, begun := !server : Link }.hello

/-! ## Headers that make sense -/

def nameChar (c : Char) : Bool := c.isAlphanum && !c.isUpper || "!#$%&'*+-.^_`|~".contains c
def goodName (s : String) : Bool := !s.isEmpty && s.all nameChar
def goodValue (s : String) : Bool := s.all fun c => c != '\r' && c != '\n' && c != '\x00'
def goodHeader : String × String → Bool
  | (n, v) => goodName n && goodValue v && !["connection", "keep-alive", "proxy-connection", "transfer-encoding", "upgrade"].contains n && (n != "te" || v == "trailers")
/-- Those that begin with `:` come first, and each once. -/
def pseudo (h : Headers) : Headers × Headers := h.span (·.1.startsWith ":")
def goodRequest (h : Headers) : Bool :=
  let (p, rest) := pseudo h
  rest.all goodHeader && p.all (goodValue ·.2) && p.all (fun (n, _) => [":method", ":scheme", ":path", ":authority"].contains n && (p.filter (·.1 == n)).length == 1) &&
    [":method", ":scheme", ":path"].all fun n => (p.lookup n).any (!·.isEmpty)
def goodAnswer (h : Headers) : Bool :=
  let (p, rest) := pseudo h
  rest.all goodHeader && match p with | [(":status", v)] => v.length == 3 && v.all Char.isDigit | _ => false
/-- The length, if all that say one say the same. `none`: they do not. -/
def lengthOf (h : Headers) : Option (Option Nat) := match (h.filter (·.1 == "content-length")).map (·.2) with
  | [] => some none
  | v :: more => if more.all (· == v) && v.length ≤ 18 && v.all Char.isDigit then v.toNat?.map some else none

/-! ## Frames that came -/

/-- Lets the other side send more to this call: until enough waits here, or until its first message is whole. `messageMost` is how long that may be. -/
def Link.allow (l : Link) (id messageMost : Nat) : Link := match l.streams[id]? with
  | none => l
  | some s =>
    if s.ended || s.broken.isSome || s.left then l else
    let here := s.came.size - s.start
    let missing := match s.first with | some n => if n ≤ messageMost + 5 then n - here else 0 | none => 0
    let want := max (streamWindow - here) missing
    -- Not a frame for each little piece.
    if want ≥ s.window + streamWindow / 2 || (s.window == 0 && want > 0) then
      { (l.change id ({ · with window := want })) with control := putFrame 8 0 id (put32 (want - s.window) .empty) l.control }
    else l

/-- No more comes for this call. -/
def Link.ended (l : Link) (id : Nat) (trailers : Headers) : Link := match l.streams[id]? with
  | none => l
  | some s => if s.length.any (· != s.got) then l.reset id fault.protocol else l.change id ({ · with ended := true, trailers })

/-- What is in a frame without what is there only to hide its length. -/
def unpadded (flags : Nat) (b : ByteArray) : Option ByteArray :=
  if flags / 8 % 2 == 0 then some b else if b.size == 0 then none else
  let n := b[0]!.toNat; if n + 1 > b.size then none else some (b.extract 1 (b.size - n))

/-- A number that nobody has used yet. -/
def Link.idle (l : Link) (id : Nat) : Bool := if l.server then id > l.last || id % 2 == 0 else id ≥ l.next || id % 2 == 0

def Link.data (l : Link) (id flags : Nat) (b : ByteArray) (messageMost now : Nat) : Link :=
  if id == 0 || l.idle id then l.fail fault.protocol "data for no call" else
  if b.size > l.window then l.fail fault.flow "more data than we allowed" else
  let l := { l with window := l.window - b.size }
  let l := if l.window > linkWindow / 2 then l else { l with window := linkWindow, control := putFrame 8 0 0 (put32 (linkWindow - l.window) .empty) l.control }
  let l := if b.size == 0 && flags % 2 == 0 then l.annoyed now else l
  match unpadded flags b with
  | none => l.fail fault.protocol "a frame that is shorter than it says"
  | some d => match l.streams[id]? with
    | none => if l.dropped.contains id then l else { l with control := putFrame 3 0 id (put32 fault.closed .empty) l.control }.forget id
    | some s =>
      if s.broken.isSome then (if s.theirs then l.reset id fault.closed else l) else
      if s.ended then l.reset id fault.closed else
      if !s.heard then l.reset id fault.protocol else
      if b.size > s.window then l.reset id fault.flow else
      let keep := !s.left
      let l := l.change id fun s => { s with came := if keep then s.came ++ d else s.came, window := s.window - b.size, got := s.got + d.size }
      if flags % 2 == 1 then l.ended id [] else l.allow id messageMost

/-- All headers of a block are there. -/
def Link.headers (l : Link) (id : Nat) (last : Bool) (block : ByteArray) (now : Nat) : Link :=
  match readHeaders block l.table (4 * headersMost) with
  | .bad => l.fail fault.compression "headers that cannot be read"
  | .tooMuch => l.fail fault.calm "too many headers"
  | .ok h table =>
    let l := { l with table }
    match l.streams[id]? with
    | some s =>
      if s.broken.isSome then (if s.theirs then l.reset id fault.closed else l) else
      if s.ended then l.reset id fault.closed else
      if s.heard then
        if last && h.all goodHeader then l.ended id h else l.reset id fault.protocol
      else if !goodAnswer h then l.reset id fault.protocol
      -- `100 Continue` and the like. The answer comes after it.
      else if (h.head?.any fun (_, v) => v.startsWith "1") then (if last then l.reset id fault.protocol else l.annoyed now)
      else match lengthOf h with
        | none => l.reset id fault.protocol
        | some length =>
          let l := l.change id ({ · with heard := true, headers := h, length })
          if last then l.ended id [] else l
    | none =>
      if l.dropped.contains id then l else
      if !l.server then (if l.idle id then l.fail fault.protocol "an answer to nothing" else l) else
      if id % 2 == 0 then l.fail fault.protocol "a call with a wrong number" else
      if id ≤ l.last then l.fail fault.closed "headers for a call that is over" else
      let l := { l with last := id }
      if l.leaving then l.forget id else
      let refuse (code : Nat) := ({ l with control := putFrame 3 0 id (put32 code .empty) l.control }.forget id).annoyed now
      match goodRequest h, lengthOf h with
      | true, some length =>
        if last && length.any (· != 0) then refuse fault.protocol else
        if l.streams.size ≥ l.most then refuse fault.refused else
        { l with streams := l.streams.insert id { headers := h, heard := true, ended := last, length, room := l.peerWindow }, fresh := id :: l.fresh }
      | _, _ => refuse fault.protocol

/-- More headers of the same block. -/
def Link.more (l : Link) (id : Nat) (last : Bool) (block : ByteArray) (frames : Nat) (whole : Bool) (now : Nat) : Link :=
  if whole then { l with block := none }.headers id last block now else
  if block.size > 4 * headersMost || frames > 16 then l.fail fault.calm "headers without an end" else { l with block := some (id, last, block, frames) }

def Link.setting (l : Link) (k v : Nat) : Link := match k with
  | 2 => if v > 1 || (!l.server && v == 1) then l.fail fault.protocol "a wrong setting" else l
  | 3 => if l.server then l else { l with most := v }
  | 4 => if v > 2147483647 then l.fail fault.flow "a wrong setting" else
      let more : Int := v - l.peerWindow
      let ids := l.streams.toList.map (·.1)
      let { streams, .. } := l
      let l := { l with peerWindow := v, streams := streams.map fun _ (s : Stream) => ({ s with room := s.room + more } : Stream) }
      if l.streams.any fun _ s => s.room > 2147483647 then l.fail fault.flow "a wrong setting" else ids.foldl (·.queue ·) l
  | 5 => if v < 16384 || v > 16777215 then l.fail fault.protocol "a wrong setting" else l
  | _ => l

def Link.frame (l : Link) (kind flags id : Nat) (b : ByteArray) (messageMost now : Nat) : Link :=
  if !l.settled && kind != 4 then l.fail fault.protocol "no settings" else
  if l.block.any (fun (i, _) => kind != 9 || i != id) then l.fail fault.protocol "something within headers" else
  match kind with
  | 0 => l.data id flags b messageMost now
  | 1 =>
    if id == 0 then l.fail fault.protocol "headers for no call" else
    match unpadded flags b with
    | none => l.fail fault.protocol "a frame that is shorter than it says"
    | some b =>
      if flags / 32 % 2 == 0 then l.more id (flags % 2 == 1) b 1 (flags / 4 % 2 == 1) now else
      if b.size < 5 then l.fail fault.size "a short frame" else
      if at31 b 0 == id then l.fail fault.protocol "a call that depends on itself" else l.more id (flags % 2 == 1) (b.extract 5 b.size) 1 (flags / 4 % 2 == 1) now
  | 2 =>
    let l := l.annoyed now
    if id == 0 then l.fail fault.protocol "a priority for no call" else
    if b.size != 5 then l.reset id fault.size else if at31 b 0 == id then l.reset id fault.protocol else l
  | 3 =>
    if id == 0 || l.idle id then l.fail fault.protocol "breaks off no call" else
    if b.size != 4 then l.fail fault.size "a short frame" else
    let l := (l.change id fun s => { s with theirs := s.broken.isNone, broken := s.broken.or (some (at32 b 0)), out := .empty, sent := 0 }).annoyed now
    l.tidy id
  | 4 =>
    if id != 0 then l.fail fault.protocol "settings for a call" else
    if flags % 2 == 1 then (if b.size == 0 then l else l.fail fault.size "a wrong frame") else
    if b.size % 6 != 0 then l.fail fault.size "a wrong frame" else
    let l := { (l.annoyed now) with settled := true }
    let l := (List.range (b.size / 6)).foldl (fun l k => l.setting (at16 b (6 * k)) (at32 b (6 * k + 2))) l
    { l with control := putFrame 4 1 0 .empty l.control }
  | 5 => l.fail fault.protocol "a promise that nobody wants"
  | 6 =>
    if id != 0 then l.fail fault.protocol "a ping for a call" else
    if b.size != 8 then l.fail fault.size "a wrong frame" else
    if flags % 2 == 1 then l else { (l.annoyed now) with control := putFrame 6 1 0 b l.control }
  | 7 =>
    if id != 0 then l.fail fault.protocol "a farewell for a call" else
    if b.size < 8 then l.fail fault.size "a short frame" else
    let last := at31 b 0
    let l := { l with gone := some last }
    if l.server then l else
    l.streams.toList.foldl (fun l (id, _) => if id > last then l.change id fun s => { s with broken := s.broken.or (some fault.refused) } else l) l
  | 8 =>
    if b.size != 4 then l.fail fault.size "a wrong frame" else
    let n := at31 b 0
    if id == 0 then
      if n == 0 then l.fail fault.protocol "room for nothing" else
      if l.room + n > 2147483647 then l.fail fault.flow "too much room" else { l with room := l.room + n }
    else if l.idle id then l.fail fault.protocol "room for no call" else
    match l.streams[id]? with
    | none => l
    | some s =>
      if s.broken.isSome then l else
      if n == 0 then l.reset id fault.protocol else
      if s.room + n > 2147483647 then l.reset id fault.flow else (l.change id fun s => { s with room := s.room + n }).queue id
  | 9 => match l.block with
    | none => l.fail fault.protocol "headers that go on without a beginning"
    | some (_, last, block, frames) => l.more id last (block ++ b) (frames + 1) (flags / 4 % 2 == 1) now
  | _ => l.annoyed now

/-- All whole frames from `i` on. -/
def Link.frames (b : ByteArray) (messageMost now : Nat) : (fuel i : Nat) → Link → Link
  | 0, _, l => l
  | fuel + 1, i, l =>
    let rest (l : Link) := { l with came := b.extract i b.size }
    if l.over.isSome then l else if i + 9 > b.size then rest l else
    let size := b[i]!.toNat * 65536 + at16 b (i + 1)
    if size > frameMost then l.fail fault.size "a frame that is too long" else
    if i + 9 + size > b.size then rest l else
    Link.frames b messageMost now fuel (i + 9 + size) (l.frame b[i + 3]!.toNat b[i + 4]!.toNat (at31 b (i + 5)) (b.extract (i + 9) (i + 9 + size)) messageMost now)

/-- What came. `messageMost`: how long a message may be. `now` are seconds of any clock. -/
def Link.feed (l : Link) (data : ByteArray) (messageMost now : Nat) : Link :=
  if l.over.isSome then l else
  let b := l.came ++ data
  let l := { l with came := .empty }
  let l :=
    if l.begun then l.frames b messageMost now (b.size / 9 + 2) 0
    else
      let n := min b.size preface.size
      if b.extract 0 n != preface.extract 0 n then l.fail fault.protocol "this is not HTTP/2"
      else if b.size < preface.size then { l with came := b }
      else { l with begun := true }.frames b messageMost now (b.size / 9 + 2) preface.size
  -- We take what comes also while the other side takes nothing. Then our answers must not pile up.
  if l.control.size > 1000000 then { l with control := .empty }.fail fault.calm "nobody takes our answers" else l

/-! ## What to send -/

/-- A little of each that has something, one after the other, until there is enough. -/
def Link.fill (most : Nat) : (fuel : Nat) → ByteArray → Link → ByteArray × Link
  | 0, out, l => (out, l)
  | fuel + 1, out, l =>
    if out.size ≥ most then (out, l) else
    match l.busy[0]? with
    | none => (out, l)
    | some id =>
      let l := { l with busy := l.busy.extract 1 l.busy.size }
      match l.streams[id]? with
      | none => Link.fill most fuel out l
      | some s =>
        let l := l.change id ({ · with queued := false })
        if s.broken.isSome || s.done then Link.fill most fuel out l else
        let end_ (out : ByteArray) (trailers : Option Headers) (l : Link) :=
          let out := match trailers with | some h => putHeaders id true h out | none => out
          (out, (l.change id ({ · with done := true })).tidy id)
        if s.waiting == 0 then match s.closing with
          | none => Link.fill most fuel out l
          | some (some h) => let (out, l) := end_ out (some h) l; Link.fill most fuel out l
          | some none => let (out, l) := end_ (putFrame 0 1 id .empty out) none l; Link.fill most fuel out l
        else
          let before := s.waiting
          let n := min (min before frameMost) (min s.room l.room).toNat
          -- The whole connection may send no more. The others would wait for the same.
          if l.room ≤ 0 then (out, { (l.change id ({ · with queued := true })) with busy := #[id] ++ l.busy }) else
          if n == 0 then Link.fill most fuel out l else
          let last := n == before && s.closing == some none
          let out := putHead n 0 (if last then 1 else 0) id out ++ s.out.extract s.sent (s.sent + n)
          let l := { l with room := l.room - n }
          let l := l.change id fun s =>
            let sent := s.sent + n
            -- What is sent takes no place, but is not thrown away byte by byte.
            if sent == s.out.size then { s with out := .empty, sent := 0, room := s.room - n }
            else if sent > 65536 && 2 * sent > s.out.size then { s with out := s.out.extract sent s.out.size, sent := 0, room := s.room - n }
            else { s with sent, room := s.room - n }
          if last then let (out, l) := end_ out none l; Link.fill most fuel out l
          else Link.fill most fuel out (l.queue id)

/-- The next piece to send, or nothing. -/
def Link.pull (l : Link) (most : Nat := 65536) : Option ByteArray × Link :=
  let { control, .. } := l
  let l := { l with control := .empty }
  let (out, l) := if l.over.isSome then (control, l) else Link.fill most (l.busy.size + most / 8 + 2) control l
  if out.size == 0 then (if l.control.size == 0 then (none, l) else (some l.control, { l with control := .empty })) else (some out, l)

/-- Whether `pull` has something to do. What stays in `busy` because the other side lets us send no more is nothing to do: that changes only when something comes. -/
def Link.hasWork (l : Link) : Bool := l.control.size != 0 || match l.busy[0]? with
  | none => false
  | some id => l.room > 0 || match l.streams[id]? with | none => true | some s => s.waiting == 0 || s.broken.isSome || s.done
/-- **Whoever waits while there is no work misses nothing.** -/
theorem Link.pull_idle (l : Link) (most : Nat) (h : l.hasWork = false) : (l.pull most).1 = none := by
  simp only [Link.hasWork, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  obtain ⟨empty, h⟩ := h
  have still : (Link.fill most (l.busy.size + most / 8 + 2) l.control { l with control := .empty }).1 = l.control ∧
      (Link.fill most (l.busy.size + most / 8 + 2) l.control { l with control := .empty }).2.control = .empty := by
    rw [Link.fill]
    split
    · exact ⟨rfl, rfl⟩
    · cases b : l.busy[0]? with
      | none => simp
      | some id =>
        simp only [b] at h ⊢
        cases t : l.streams[id]? with
        | none => simp [t] at h
        | some s =>
          simp only [t, Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt] at h
          obtain ⟨room, ⟨some_, whole⟩, done⟩ := h
          simp [Link.change, whole, done, some_, room]
  simp only [Link.pull]
  split
  · simp [empty]
  · simp [still.1, still.2, empty]

/-! ## What the tasks of the program do -/

/-- A new call to the other side. -/
def Link.open (l : Link) (h : Headers) : Option (Nat × Link) :=
  if l.server || l.gone.isSome || l.leaving || l.over.isSome || l.streams.size ≥ l.most || l.next > 2000000000 then none else
  let id := l.next
  some (id, { l with next := id + 2, control := putHeaders id false h l.control, streams := l.streams.insert id { room := l.peerWindow } })
/-- Something to send for a call. -/
def Link.say (l : Link) (id : Nat) (b : ByteArray) : Link := (l.change id fun s => if s.broken.isSome || s.closing.isSome then s else { s with out := s.out ++ b }).queue id
/-- And that was all. -/
def Link.finish (l : Link) (id : Nat) (trailers : Option Headers) : Link := (l.change id fun s => { s with closing := s.closing.or (some trailers) }).queue id
/-- Nobody here needs it any more. -/
def Link.leave (l : Link) (id : Nat) : Link := (l.change id ({ · with left := true, came := .empty, start := 0 })).tidy id
/-- Takes no new calls, but goes on with those that are there. -/
def Link.retire (l : Link) : Link :=
  if l.leaving || l.over.isSome then l else { l with leaving := true, control := if l.server then putFrame 7 0 0 (put32 fault.none (put32 l.last .empty)) l.control else l.control }
def Stream.lose (s : Stream) (server : Bool) : Stream := if s.broken.isSome || (!server && s.ended) then s else { s with broken := some fault.lost, out := .empty, sent := 0 }
/-- The connection has ended. What has come is still there for those who wait for it, such as a whole answer, or that the other side has not seen a call. -/
def Link.close (l : Link) : Link :=
  let { streams, .. } := l
  -- Nobody knows of these yet, or any more.
  let streams := (l.fresh.foldl (·.erase ·) streams).filter fun _ s => !s.left
  let streams := streams.map fun _ s => s.lose l.server
  { l with closed := true, over := l.over.or (some "it has ended"), control := .empty, busy := #[], fresh := [], streams }

inductive Message
  | ok (flag : UInt8) (data : ByteArray)
  /-- It is longer than allowed. -/
  | long (size : Nat)
  /-- There is no other. -/
  | last
  /-- It ends in the middle. -/
  | cut
/-- Whether the next message is not there yet. One that is too long never gets whole, and must be refused. -/
def Stream.waits (s : Stream) (messageMost : Nat) : Bool := !s.ended && match s.first with
  | none => true
  | some n => n ≤ messageMost + 5 && !s.whole
/-- Takes the next message of a call. Ask `Stream.waits` before: of a part of a message this says `cut`. -/
def Link.message (l : Link) (id messageMost : Nat) : Message × Link := match l.streams[id]? with
  | none => (.last, l)
  | some s => match s.first with
    | none => (if s.start == s.came.size then .last else .cut, l)
    | some n =>
      if n > messageMost + 5 then (.long (n - 5), l) else
      if !s.whole then (.cut, l) else
      let flag := s.came[s.start]!
      let data := s.came.extract (s.start + 5) (s.start + n)
      let l := l.change id fun s =>
        let start := s.start + n
        if start == s.came.size then { s with came := .empty, start := 0 }
        else if 2 * start > s.came.size then { s with came := s.came.extract start s.came.size, start := 0 }
        else { s with start }
      (.ok flag data, l.allow id messageMost)

end Tsunagi.http2
