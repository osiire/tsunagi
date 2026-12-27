module
public import Tsunagi.Syntax
/-! Which file a request names, and the head of an answer. That a name is safe is proved here. -/

@[expose] public section
namespace Tsunagi.http

/-! `safe` is what a `path` must be: no control characters, no part starts with a dot, and it does not begin at `/`. -/
export Core (safe startsWith)

/-- What comes after `start`, up to a space or `?`. -/
def rawName (start : String) (request : ByteArray) : Option (List UInt8) :=
  let start := start.toUTF8
  if startsWith request start then
    (request.findIdx? (fun c => c == 0x20 || c == 0x3f) start.size).map fun e =>
      (request.extract start.size e).toList
  else none

/-- The name as it is. One with a `%` is refused. -/
def plain (raw : List UInt8) : Option (List UInt8) :=
  if safe raw && !raw.contains 0x25 then some raw else none

def digitValue (c : UInt8) : Option UInt8 :=
  if 0x30 ≤ c && c ≤ 0x39 then some (c - 0x30)
  else if 0x41 ≤ c && c ≤ 0x46 then some (c - 0x37)
  else if 0x61 ≤ c && c ≤ 0x66 then some (c - 0x57)
  else none

/-- Replaces each `%` and its two digits by the byte that they stand for. -/
def decode : List UInt8 → Option (List UInt8)
  | [] => some []
  | 0x25 :: a :: b :: rest => do
    let byte := 16 * (← digitValue a) + (← digitValue b)
    return byte :: (← decode rest)
  | c :: rest => if c == 0x25 then none else (decode rest).map (c :: ·)

/-- The checks come after decoding, so `%2e` cannot hide a dot. -/
def decoded (raw : List UInt8) : Option (List UInt8) :=
  (decode raw).filter safe

def plainName (start : String) (request : ByteArray) : Option ByteArray :=
  ((rawName start request).bind plain).map fun name => ⟨name.toArray⟩

def decodedName (start : String) (request : ByteArray) : Option ByteArray :=
  ((rawName start request).bind decoded).map fun name => ⟨name.toArray⟩

/-- Whatever the client writes, the name that is opened is safe. -/
theorem decodedName_safe {start request name} (h : decodedName start request = some name) :
    safe name.data.toList = true := by
  simp only [decodedName, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    decoded, Option.filter_eq_some_iff] at h
  obtain ⟨_, ⟨_, _, _, ok⟩, rfl⟩ := h
  simpa using ok

def digit (n : UInt8) : UInt8 := if n < 10 then 0x30 + n else 0x37 + n

/-- How a client may write a name: every byte as `%` and two digits. -/
def encode : List UInt8 → List UInt8
  | [] => []
  | c :: rest => 0x25 :: digit (c / 16) :: digit (c % 16) :: encode rest

theorem digits_value : ∀ n : Fin 256,
    digitValue (digit (UInt8.ofNat n / 16)) = some (UInt8.ofNat n / 16) ∧
    digitValue (digit (UInt8.ofNat n % 16)) = some (UInt8.ofNat n % 16) ∧
    16 * (UInt8.ofNat n / 16) + UInt8.ofNat n % 16 = UInt8.ofNat n := by decide +kernel

/-- Every name can be written so, and is understood. -/
theorem decode_encode (name : List UInt8) : decode (encode name) = some name := by
  induction name with
  | nil => rfl
  | cons c rest ih =>
    have := digits_value ⟨c.toNat, c.toNat_lt⟩
    simp only [UInt8.ofNat_toNat] at this
    simp [encode, decode, this, ih]

theorem every_safe_name (name : List UInt8) (h : safe name = true) :
    decoded (encode name) = some name := by
  simp [decoded, decode_encode, h]

def statusLine (n : Nat) : String :=
  match [(200, "OK"), (201, "Created"), (202, "Accepted"), (204, "No Content"), (206, "Partial Content"),
    (301, "Moved Permanently"), (302, "Found"), (303, "See Other"), (304, "Not Modified"), (307, "Temporary Redirect"), (308, "Permanent Redirect"),
    (400, "Bad Request"), (401, "Unauthorized"), (403, "Forbidden"),
    (404, "Not Found"), (405, "Method Not Allowed"), (406, "Not Acceptable"), (408, "Request Timeout"), (409, "Conflict"), (410, "Gone"),
    (411, "Length Required"), (412, "Precondition Failed"), (413, "Content Too Large"), (414, "URI Too Long"), (415, "Unsupported Media Type"),
    (416, "Range Not Satisfiable"), (417, "Expectation Failed"), (422, "Unprocessable Content"),
    (429, "Too Many Requests"), (431, "Request Header Fields Too Large"), (500, "Internal Server Error"), (501, "Not Implemented"),
    (502, "Bad Gateway"), (503, "Service Unavailable"), (504, "Gateway Timeout"), (505, "HTTP Version Not Supported")].lookup n with
  | some s => s!"{n} {s}"
  | none => s!"{n} Status"

/-- No line may end in a header, or a value could add headers. -/
def plainHeader (s : String) : String := String.ofList (s.toList.filter fun c => c.val ≥ 32)

/-- The head of an answer. The connection is closed after it. -/
def headOf (status size : Nat) (type : String) : ByteArray :=
  s!"HTTP/1.1 {statusLine status}\r\nContent-Type: {plainHeader type}\r\nContent-Length: {size}\r\nConnection: close\r\n\r\n".toUTF8

def contentType (name : List UInt8) : String :=
  let ends (s : String) : Bool := s.toUTF8.toList.isSuffixOf name
  ((contentTypes.find? fun (s, _) => ends s).map (·.2)).getD "application/octet-stream"
where contentTypes := [(".html", "text/html; charset=utf-8"), (".txt", "text/plain; charset=utf-8"),
  (".css", "text/css; charset=utf-8"), (".js", "text/javascript; charset=utf-8"), (".json", "application/json"),
  (".png", "image/png"), (".jpg", "image/jpeg"), (".svg", "image/svg+xml"), (".jpeg", "image/jpeg"), (".gif", "image/gif"), (".webp", "image/webp"),
  (".avif", "image/avif"), (".ico", "image/x-icon"), (".htm", "text/html; charset=utf-8"), (".mjs", "text/javascript; charset=utf-8"),
  (".md", "text/markdown; charset=utf-8"), (".csv", "text/csv; charset=utf-8"), (".xml", "text/xml; charset=utf-8"), (".wasm", "application/wasm"),
  (".webmanifest", "application/manifest+json"), (".pdf", "application/pdf"), (".zip", "application/zip"), (".gz", "application/gzip"),
  (".woff2", "font/woff2"), (".woff", "font/woff"), (".ttf", "font/ttf"), (".mp4", "video/mp4"), (".webm", "video/webm"), (".mp3", "audio/mpeg"),
  (".ogg", "audio/ogg"), (".wav", "audio/wav")]

/-- What came until now, in pieces: to put them together each time would take long. -/
structure Pieces where
  all : Array ByteArray := #[]
  size : Nat := 0
def Pieces.add (p : Pieces) (data : ByteArray) : Pieces := ⟨p.all.push data, p.size + data.size⟩
def Pieces.together (p : Pieces) : ByteArray := p.all.foldl (· ++ ·) (.emptyWithCapacity p.size)

theorem plain_safe {raw l : List UInt8} (h : plain raw = some l) : safe l = true := by
  unfold plain at h; split at h
  · next ok => cases h; simp at ok; exact ok.1
  · cases h

theorem decoded_safe {raw l : List UInt8} (h : decoded raw = some l) : safe l = true := by
  simp only [decoded, Option.filter_eq_some_iff] at h; exact h.2

/-- The file that a request names after `start`. Its type says that the name is safe. -/
def nameIn (request : ByteArray) (start : String) (read : List UInt8 → Option (List UInt8))
    (good : ∀ {a b}, read a = some b → safe b = true) :
    Option { b : ByteArray // safe b.data.toList = true } :=
  match rawName start request with
  | none => none
  | some raw => match h : read raw with
    | some l => some ⟨⟨l.toArray⟩, by simpa using good h⟩
    | none => none

end Tsunagi.http
