module
public import TsunagiHttp.Forms
/-! Forms with files (`multipart/form-data`, RFC 7578): what is in them, and how they are cut apart while they come. `Uploads.lean` has the parts that receive one. -/

@[expose] public section
namespace Tsunagi.http

/-- A file that came with a form. All but `size` and `stored` is only what the client says. -/
structure Upload where
  /-- The name of the field. -/
  field : String
  /-- As it was called there, without the directories. Do not make the name of a file of it here. -/
  name : String
  type : String := "application/octet-stream"
  size : Nat := 0
  /-- What is in it, from `takeForm`. -/
  body : ByteArray := .empty
  /-- What it is called in the directory, from `storeForm`. -/
  stored : String := ""
/-- A form, with or without files. A name can be there more than once. A place for a file that was left empty is not in it. -/
structure Form where
  fields : List (String × String) := []
  files : List Upload := []
/-- The first field with this name. -/
def Form.field (f : Form) (name : String) : Option String := f.fields.lookup name
/-- The first file that came in this field. -/
def Form.file (f : Form) (field : String) : Option Upload := f.files.find? (·.field == field)

/-! ## `form-data; name="x"; filename="y"` -/

/-- Up to the quotation mark that ends it. Browsers write `%22` for one that is part of the value, and others `\"`. But a name may also end in `\`, so that counts only if one more follows. -/
def quotedValue : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '"' :: rest, out => some (out.reverse, rest)
  | '\\' :: '"' :: rest, out => if rest.contains '"' then quotedValue rest ('"' :: out) else some (('\\' :: out).reverse, rest)
  | c :: rest, out => quotedValue rest (c :: out)
def valuesIn : (fuel : Nat) → List Char → Option (List (String × String))
  | 0, _ => none
  | fuel + 1, l => match l.dropWhile fun c => isBlank c || c == ';' with
    | [] => some []
    | l =>
      let name := trimmed (String.ofList (l.takeWhile fun c => c != '=' && c != ';'))
      match l.dropWhile fun c => c != '=' && c != ';' with
      | '=' :: rest => match rest.dropWhile isBlank with
        | '"' :: rest => do
          let (value, rest) ← quotedValue rest []
          return (name.toLower, String.ofList value) :: (← valuesIn fuel rest)
        | rest => return (name.toLower, trimmed (String.ofList (rest.takeWhile (· != ';')))) :: (← valuesIn fuel (rest.dropWhile (· != ';')))
      | _ => none
/-- The first word of a header in small letters, and what is said besides. -/
def wordAndValues (s : String) : Option (String × List (String × String)) :=
  let word := (s.takeWhile (· != ';')).toString
  (valuesIn 50 (s.drop word.length).toString.toList).map fun l => ((trimmed word).toLower, l)

/-- Marks that turn the letters behind them around, so that `gpj.exe` could look like `exe.jpg`. -/
def turnsAround (c : Char) : Bool := (0x202a ≤ c.toNat && c.toNat ≤ 0x202e) || (0x2066 ≤ c.toNat && c.toNat ≤ 0x2069) || c.toNat == 0x200e || c.toNat == 0x200f
/-- A name to show and to give back: no directories, no control characters, at most 200 letters. -/
def tidyName (s : String) : String :=
  let l := (s.toList.reverse.takeWhile fun c => c != '/' && c != '\\').reverse.filter fun c => c.toNat ≥ 32 && !(127 ≤ c.toNat && c.toNat < 160) && !turnsAround c
  let s := trimmed (String.ofList (l.take 200))
  if s.isEmpty || s.all (· == '.') then "file" else s

/-- Where the parts of this body begin and end. `none`: this is no such form. -/
def boundaryOf (type : String) : Option ByteArray := do
  let (word, values) ← wordAndValues type
  guard (word == "multipart/form-data")
  let b ← values.lookup "boundary"
  guard (0 < b.length && b.length ≤ 70 && b.all fun c => 0x20 ≤ c.toNat && c.toNat < 0x7f)
  return s!"\r\n--{b}".toUTF8

/-- Browsers write what would end a value in this way, and nothing else. -/
def unmasked (s : String) : String := ((s.replace "%22" "\"").replace "%0D" "\r").replace "%0A" "\n"
/-- The name of a field, and what is known of the file if it is one. -/
def partOf (head : ByteArray) : Option (String × Option (String × String)) := do
  let lines ← ((← String.fromUTF8? head).splitOn "\r\n" |>.filter (!·.isEmpty)).mapM headerOf
  let (word, values) ← wordAndValues (← lines.lookup "content-disposition")
  guard (word == "form-data")
  let name ← values.lookup "name"
  return (unmasked name, (values.lookup "filename").map fun f => (unmasked f, (lines.lookup "content-type").getD "application/octet-stream"))

/-! ## A body that comes in pieces -/

inductive Spot
  /-- Before the first part. What stands there means nothing. -/
  | before
  /-- Behind a boundary. -/
  | head
  | field (name : String) (pieces : Pieces)
  /-- A place for a file that was left empty. -/
  | nothing
  | file
  /-- Behind the last boundary. -/
  | done

structure Cutter where
  /-- With the end of the line before it. -/
  boundary : ByteArray
  buffer : ByteArray := "\r\n".toUTF8
  /-- What is before it in the buffer is dealt with. -/
  start : Nat := 0
  /-- How many bytes may still come. -/
  room : Nat
  /-- How many bytes of fields may still come, and how many parts: fields are in memory. -/
  fieldRoom : Nat := 1000000
  parts : Nat := 1000
  spot : Spot := .before
  /-- The last ones first. -/
  form : Form := {}

inductive Cut
  /-- More has to come first. -/
  | more (c : Cutter)
  /-- Here begins a file. Its bytes come next. -/
  | file (c : Cutter) (upload : Upload)
  | piece (c : Cutter) (data : ByteArray)
  /-- The file is at its end. -/
  | ended (c : Cutter)
  | bad
  | large

/-- Whether the boundary stands at `i`, as far as there is something. -/
def standsAt (b boundary : ByteArray) (i : Nat) : (k : Nat) → Bool
  | 0 => true
  | k + 1 => (match b[i + k]? with | some c => c == boundary[k]! | none => true) && standsAt b boundary i k
/-- The first place from `i` on at which the boundary stands, or could stand if more comes. -/
def seek (b boundary : ByteArray) : (fuel : Nat) → (i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i => if h : i < b.size then (if b[i] == 13 && standsAt b boundary i boundary.size then i else seek b boundary fuel (i + 1)) else i

def Cutter.step (c : Cutter) : (fuel : Nat) → Cut
  | 0 => .bad
  | fuel + 1 => match c.spot with
    | .done => .more { c with buffer := .empty, start := 0 }
    | .head =>
      match c.buffer[c.start]?, c.buffer[c.start + 1]? with
      | some 0x2d, some 0x2d => step { c with spot := .done } fuel
      | some _, some _ => match scan c.buffer longestHead c.start with
        | .bad => .bad
        | .none => if c.buffer.size - c.start ≥ longestHead then .bad else .more c
        | .end i =>
          let head := c.buffer.extract c.start i
          -- What stands behind the boundary in its line can only be blanks.
          let blanks := head.toList.takeWhile (· != 13)
          if c.parts == 0 then .large else
          if !blanks.all fun b => b == 32 || b == 9 then .bad else
          let c := { c with start := i, parts := c.parts - 1 }
          match partOf (head.extract blanks.length head.size) with
          | none => .bad
          | some (name, none) => step { c with spot := .field name {} } fuel
          -- A browser sends this if nobody has chosen a file.
          | some (_, some ("", _)) => step { c with spot := .nothing } fuel
          | some (field, some (name, type)) => .file { c with spot := .file } { field, name := tidyName name, type := plainHeader type }
      | _, _ => .more c
    | spot =>
      let i := seek c.buffer c.boundary (c.buffer.size - c.start) c.start
      let found := i + c.boundary.size ≤ c.buffer.size
      let data := c.buffer.extract c.start i
      let behind : Cutter := { c with start := i + c.boundary.size, spot := .head }
      match spot with
      | .file =>
        if i > c.start then .piece { c with start := i } data
        else if found then .ended behind else .more c
      | .field name pieces =>
        if data.size > c.fieldRoom then .large else
        let pieces := pieces.add data
        if !found then .more { c with start := i, spot := .field name pieces, fieldRoom := c.fieldRoom - data.size } else
        match String.fromUTF8? pieces.together with
        | none => .bad
        | some value => step { behind with fieldRoom := c.fieldRoom - data.size, form := { c.form with fields := (name, value) :: c.form.fields } } fuel
      | _ => if found then step behind fuel else .more { c with start := i }

def cutter (boundary : ByteArray) (most : Nat) : Cutter := { boundary, room := most }
/-- With what came. `none`: that is too much. -/
def Cutter.feed (c : Cutter) (data : ByteArray) : Option Cutter :=
  if data.size > c.room then none
  else some { c with buffer := c.buffer.extract c.start c.buffer.size ++ data, start := 0, room := c.room - data.size }
/-- Enough for all parts, and it ends whatever comes. -/
def Cutter.next (c : Cutter) : Cut := c.step (2 * c.parts + 8)
/-- With a file that is whole. -/
def Cutter.keep (c : Cutter) (u : Upload) : Cutter := { c with form := { c.form with files := u :: c.form.files } }
/-- What was in it, if that was all. -/
def Cutter.whole (c : Cutter) : Option Form := match c.spot with
  | .done => some { fields := c.form.fields.reverse, files := c.form.files.reverse }
  | _ => none

inductive Read
  | form (form : Form)
  | bad
  | large
/-- All of a body that is there as a whole. -/
def readParts : (fuel : Nat) → Cutter → Option (Upload × Pieces) → Read
  | 0, _, _ => .bad
  | fuel + 1, c, now => match c.next, now with
    | .more c, _ => match c.whole with | some f => .form f | none => .bad
    | .file c u, _ => readParts fuel c (some (u, {}))
    | .piece c data, some (u, pieces) => readParts fuel c (some (u, pieces.add data))
    | .ended c, some (u, pieces) => readParts fuel (c.keep { u with size := pieces.size, body := pieces.together }) none
    | .large, _ => .large
    | _, _ => .bad
/-- A form of either kind. `none`: `type` is that of something else. -/
def readForm (type : String) (body : ByteArray) : Option Read :=
  if ((type.takeWhile (· != ';')).toString |> trimmed).toLower == "application/x-www-form-urlencoded" then
    some (match formOf body with | some fields => .form { fields } | none => .bad)
  else (boundaryOf type).map fun b => match (cutter b body.size).feed body with
    | some c => readParts (3 * c.parts + 8) c none
    | none => .bad

/-! ## Files to give out -/

/-- For programs that know only ASCII: all else is `_`. -/
def asciiName (s : String) : String := String.ofList (s.toList.map fun c => if 0x20 ≤ c.toNat && c.toNat < 0x7f && c != '"' && c != '\\' && c != '%' then c else '_')
/-- **Whatever a file is called, its name ends neither the quotation marks nor the header.** -/
theorem asciiName_safe (s : String) : ∀ c ∈ (asciiName s).toList, c ≠ '"' ∧ c ≠ '\\' ∧ 0x20 ≤ c.toNat ∧ c.toNat < 0x7f := by
  intro c h
  simp only [asciiName, String.toList_ofList, List.mem_map] at h
  obtain ⟨a, _, rfl⟩ := h
  split
  · next ok => simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ok; exact ⟨ok.1.1.2, ok.1.2, ok.1.1.1.1, ok.1.1.1.2⟩
  · decide
def disposition (kind name : String) : String :=
  let name := tidyName name
  s!"{kind}; filename=\"{asciiName name}\"; filename*=UTF-8''{fieldText name}"
/-- For a file that the browser saves under this name, and does not open: with `replyPlace`, `reply` or `replyStream`. A page in it can do nothing on our site. `cache` is for the header `Cache-Control`: if nothing is said, only the browser of this user may keep it, and it asks each time whether it is still so. -/
def Answer.download (name : String) (type : String := "application/octet-stream") (cache : String := "private, no-cache") : Answer :=
  { type, headers := [("Content-Disposition", disposition "attachment" name), ("X-Content-Type-Options", "nosniff"), ("Cache-Control", cache)] }
/-- What a browser may show without running anything of it. So neither HTML nor SVG. -/
def showsSafely : List String := ["image/png", "image/jpeg", "image/gif", "image/webp", "image/avif", "application/pdf", "text/plain",
  "audio/mpeg", "audio/ogg", "audio/wav", "video/mp4", "video/webm"]
/-- For a file that the browser shows, if that is safe whoever has sent it: pictures, PDF, plain text, sound and films. All else is as with `download`. -/
def Answer.shown (name type : String) (cache : String := "private, no-cache") : Answer :=
  let word := (trimmed (type.takeWhile (· != ';')).toString).toLower
  if !showsSafely.contains word then .download name type cache else
  { type := if word == "text/plain" then "text/plain; charset=utf-8" else word
    headers := [("Content-Disposition", disposition "inline" name), ("X-Content-Type-Options", "nosniff"), ("Cache-Control", cache)] }

end Tsunagi.http
