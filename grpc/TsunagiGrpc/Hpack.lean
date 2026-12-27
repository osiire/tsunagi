module
/-! HPACK (RFC 7541): how HTTP/2 writes headers. Both sides keep a table of what was there before, and then send only a number for it. We read all of that. What we write never needs a table of its own: only the fixed one, and texts as they are. That is a little longer, but nothing can get out of step. -/

@[expose] public section
namespace Tsunagi.http2

/-- Names in small letters, and values. -/
abbrev Headers := List (String × String)

/-! ## The code for texts -/

/-- How many bits each byte has. Shorter codes come first, and those of the same length in the order of the bytes, so the lengths say it all. -/
def lengths : Array Nat :=
  #[13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28,
   6, 10, 10, 12, 13, 6, 8, 11, 10, 10, 8, 11, 8, 6, 6, 6, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 15, 6, 12, 10,
   13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14, 6,
   15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6, 6, 5, 6, 7, 6, 5, 5, 6, 7, 7, 7, 7, 7, 15, 11, 14, 13, 28,
   20, 22, 20, 20, 22, 22, 22, 23, 22, 23, 23, 23, 23, 23, 24, 23, 24, 24, 22, 23, 24, 23, 23, 23, 23, 21, 22, 23, 22, 23, 23, 24,
   22, 21, 20, 22, 22, 23, 23, 21, 23, 22, 22, 24, 21, 22, 23, 23, 21, 21, 22, 21, 23, 22, 23, 23, 20, 22, 22, 22, 23, 22, 22, 23,
   26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25, 19, 21, 26, 27, 27, 26, 27, 24, 21, 21, 26, 26, 28, 27, 27, 27,
   20, 24, 20, 21, 22, 21, 21, 23, 22, 22, 25, 25, 24, 24, 26, 23, 26, 27, 26, 26, 27, 27, 27, 27, 27, 28, 27, 27, 27, 27, 27, 26]
/-- For each length from 0 to 30: the first code, how many there are, and where they begin in `inOrder`. -/
structure Codes where
  first : Array Nat := #[]
  count : Array Nat := #[]
  begin_ : Array Nat := #[]
  inOrder : Array UInt8 := #[]
def codes : Codes := Id.run do
  let mut c : Codes := {}
  let mut code := 0
  for bits in [0:31] do
    let all := (Array.range 256).filter fun b => lengths[b]! == bits
    code := code * 2
    c := { first := c.first.push code, count := c.count.push all.size, begin_ := c.begin_.push c.inOrder.size, inOrder := c.inOrder ++ all.map (·.toUInt8) }
    code := code + all.size
  return c
/-- Bit after bit: `code` are the last `bits` ones that are no byte yet. At the end there may be up to seven ones, and nothing else. -/
def unpackFrom (b : ByteArray) : (fuel i : Nat) → (code bits : Nat) → (ones : Bool) → ByteArray → Option ByteArray
  | 0, _, _, _, _, _ => none
  | fuel + 1, i, code, bits, ones, out =>
    if i ≥ 8 * b.size then (if bits < 8 && ones then some out else none) else
    let one := (b[i / 8]! >>> (7 - i % 8).toUInt8) &&& 1 == 1
    let code := 2 * code + if one then 1 else 0
    let bits := bits + 1
    let ones := ones && one
    if bits > 30 then none else
    let first := codes.first[bits]!
    if code ≥ first && code < first + codes.count[bits]! then unpackFrom b fuel (i + 1) 0 0 true (out.push codes.inOrder[codes.begin_[bits]! + (code - first)]!)
    else unpackFrom b fuel (i + 1) code bits ones out
def unpackText (b : ByteArray) : Option ByteArray := unpackFrom b (8 * b.size + 1) 0 0 0 true .empty

/-! ## Numbers and texts -/

/-- A number of which the first byte has `bits` bits. No more than about 2^28: nothing here is larger. -/
def numberAt (b : ByteArray) (bits i : Nat) : Option (Nat × Nat) :=
  let rec more : Nat → Nat → Nat → Nat → Option (Nat × Nat)
    | 0, _, _, _ => none
    | fuel + 1, i, unit, n => if h : i < b.size then
        let c := b[i].toNat
        if c < 128 then some (n + c * unit, i + 1) else more fuel (i + 1) (unit * 128) (n + (c - 128) * unit)
      else none
  if h : i < b.size then
    let most := 2 ^ bits - 1
    let n := b[i].toNat % 2 ^ bits
    if n < most then some (n, i + 1) else more 4 (i + 1) 1 most
  else none
def numberTo (kind bits n : Nat) (out : ByteArray) : ByteArray :=
  let rec more : Nat → Nat → ByteArray → ByteArray
    | 0, _, out => out
    | fuel + 1, n, out => if n < 128 then out.push n.toUInt8 else more fuel (n / 128) (out.push (n % 128 + 128).toUInt8)
  let most := 2 ^ bits - 1
  if n < most then out.push (kind + n).toUInt8 else more 10 (n - most) (out.push (kind + most).toUInt8)
def textAt (b : ByteArray) (i : Nat) : Option (ByteArray × Nat) := do
  let packed := b[i]?.getD 0 ≥ 128
  let (n, i) ← numberAt b 7 i
  if i + n > b.size then none else
  let t := b.extract i (i + n)
  if packed then (unpackText t).map (·, i + n) else some (t, i + n)
def textTo (s : String) (out : ByteArray) : ByteArray := let b := s.toUTF8; numberTo 0 7 b.size out ++ b

/-! ## Headers -/

def fixed : Array (String × String) :=
  #[(":authority", ""), (":method", "GET"), (":method", "POST"), (":path", "/"), (":path", "/index.html"), (":scheme", "http"),
   (":scheme", "https"), (":status", "200"), (":status", "204"), (":status", "206"), (":status", "304"), (":status", "400"),
   (":status", "404"), (":status", "500"), ("accept-charset", ""), ("accept-encoding", "gzip, deflate"), ("accept-language", ""), ("accept-ranges", ""),
   ("accept", ""), ("access-control-allow-origin", ""), ("age", ""), ("allow", ""), ("authorization", ""), ("cache-control", ""),
   ("content-disposition", ""), ("content-encoding", ""), ("content-language", ""), ("content-length", ""), ("content-location", ""), ("content-range", ""),
   ("content-type", ""), ("cookie", ""), ("date", ""), ("etag", ""), ("expect", ""), ("expires", ""),
   ("from", ""), ("host", ""), ("if-match", ""), ("if-modified-since", ""), ("if-none-match", ""), ("if-range", ""),
   ("if-unmodified-since", ""), ("last-modified", ""), ("link", ""), ("location", ""), ("max-forwards", ""), ("proxy-authenticate", ""),
   ("proxy-authorization", ""), ("range", ""), ("referer", ""), ("refresh", ""), ("retry-after", ""), ("server", ""),
   ("set-cookie", ""), ("strict-transport-security", ""), ("transfer-encoding", ""), ("user-agent", ""), ("vary", ""), ("via", ""),
   ("www-authenticate", "")]

/-- What the other side has put into its table, the newest last. -/
structure Table where
  entries : Array (String × String) := #[]
  size : Nat := 0
  most : Nat := 4096
def weight (e : String × String) : Nat := e.1.utf8ByteSize + e.2.utf8ByteSize + 32
/-- The oldest go, until there is room. -/
def Table.fit (t : Table) (most : Nat) : Table := Id.run do
  let mut size := t.size; let mut gone := 0
  while size > most && gone < t.entries.size do
    size := size - weight t.entries[gone]!; gone := gone + 1
  return { t with entries := if gone == 0 then t.entries else t.entries.extract gone t.entries.size, size }
def Table.add (t : Table) (e : String × String) : Table :=
  if weight e > t.most then { t with entries := #[], size := 0 } else
  let t := t.fit (t.most - weight e)
  { t with entries := t.entries.push e, size := t.size + weight e }
def Table.get (t : Table) (i : Nat) : Option (String × String) :=
  if i == 0 then none else if i ≤ 61 then fixed[i - 1]? else
  let k := i - 61
  if k ≤ t.entries.size then t.entries[t.entries.size - k]? else none

/-- Bytes above 127 are kept as they are, each as one character: HTTP does not say what they mean. -/
def ofBytes (b : ByteArray) : String := match String.fromUTF8? b with | some s => s | none => .ofList (b.toList.map fun c => .ofNat c.toNat)

inductive Read
  | ok (headers : Headers) (table : Table)
  /-- Nobody can go on after that: the tables are not the same any more. -/
  | bad
  /-- More than we want to have. A few bytes can stand for much. -/
  | tooMuch

/-- All headers in a block. `room`: how much they may be together, with 32 for each. -/
def readFrom (b : ByteArray) : (fuel i : Nat) → (room : Nat) → Table → Headers → Read
  | 0, _, _, _, _ => .bad
  | fuel + 1, i, room, t, done =>
    if h : i < b.size then
      let c := b[i].toNat
      if c ≥ 128 then match numberAt b 7 i with
        | none => .bad
        | some (n, i) => match t.get n with
          | none => .bad
          | some e => if weight e > room then .tooMuch else readFrom b fuel i (room - weight e) t (e :: done)
      else if c ≥ 32 && c < 64 then match numberAt b 5 i with
        -- A new size of the table comes before all headers.
        | some (n, i) => if n > 4096 || !done.isEmpty then .bad else readFrom b fuel i room { t.fit n with most := n } done
        | none => .bad
      else
        let keeps := c ≥ 64
        match numberAt b (if keeps then 6 else 4) i with
        | none => .bad
        | some (n, i) =>
          let name := if n == 0 then (textAt b i).map fun (s, i) => (ofBytes s, i) else (t.get n).map fun e => (e.1, i)
          match name with
          | none => .bad
          | some (name, i) => match textAt b i with
            | none => .bad
            | some (value, i) =>
              let e := (name, ofBytes value)
              if weight e > room then .tooMuch else readFrom b fuel i (room - weight e) (if keeps then t.add e else t) (e :: done)
    else .ok done.reverse t
def readHeaders (b : ByteArray) (t : Table) (room : Nat) : Read := readFrom b (b.size + 1) 0 room t []

/-- One header. What is not to be known to others is marked, so that nobody on the way puts it into a table. -/
def headerTo (e : String × String) (out : ByteArray) : ByteArray :=
  match fixed.findIdx? (· == e) with
  | some i => numberTo 128 7 (i + 1) out
  | none =>
    let kind := if e.1 == "authorization" || e.1 == "cookie" then 16 else 0
    match fixed.findIdx? (·.1 == e.1) with
    | some i => textTo e.2 (numberTo kind 4 (i + 1) out)
    | none => textTo e.2 (textTo e.1 (out.push kind.toUInt8))
def writeHeaders (h : Headers) : ByteArray := h.foldl (fun out e => headerTo e out) .empty

end Tsunagi.http2
