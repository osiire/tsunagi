module
public import Std.Data.TreeMap
/-! TrueType fonts: what a PDF needs to know of one, and a smaller font with only the glyphs that are used. How it is taken apart follows `TTFSubsetter` of Apache PDFBox.

A font is a file from outside. Behind its end everything reads as 0, and everything counts down a `fuel`, so a broken one can give wrong glyphs, but it cannot stop the program. -/

@[expose] public section
namespace Tsunagi.pdf

def byteAt (b : ByteArray) (i : Nat) : Nat := if h : i < b.size then b[i].toNat else 0
def twoAt (b : ByteArray) (i : Nat) : Nat := byteAt b i * 256 + byteAt b (i + 1)
def fourAt (b : ByteArray) (i : Nat) : Nat := twoAt b i * 65536 + twoAt b (i + 2)
/-- Two bytes with a sign. -/
def signedAt (b : ByteArray) (i : Nat) : Int := let n := twoAt b i; if n < 32768 then n else (n : Int) - 65536
def two (n : Nat) : ByteArray := ⟨#[(n / 256).toUInt8, n.toUInt8]⟩
def four (n : Nat) : ByteArray := two (n / 65536) ++ two n
def setTwo (b : ByteArray) (i n : Nat) : ByteArray := (b.set! i (n / 256).toUInt8).set! (i + 1) n.toUInt8

structure Font where
  data : ByteArray
  /-- Where each table begins, and how long it is. -/
  tables : List (String × Nat × Nat)
  /-- The name as PostScript has it. -/
  name : String
  /-- All lengths in the font are parts of this. -/
  unitsPerEm : Nat
  glyphs : Nat
  /-- Where the table from characters to glyphs begins, and its format: 4 or 12. -/
  cmap : Nat
  format : Nat

namespace Font

def tableIn (tables : List (String × Nat × Nat)) (tag : String) : Option (Nat × Nat) := tables.lookup tag
/-- Where a table begins. One that is not there begins behind the end, and so reads as 0. -/
def start (f : Font) (tag : String) : Nat := ((tableIn f.tables tag).map (·.1)).getD f.data.size
def table (f : Font) (tag : String) : ByteArray := match tableIn f.tables tag with
  | some (at_, size) => f.data.extract at_ (at_ + size)
  | none => .empty

/-- The name for PostScript, of which only what may stand in the name of a PDF object is kept. -/
def nameIn (b : ByteArray) (at_ : Nat) : String :=
  let texts := at_ + twoAt b (at_ + 4)
  let found := (List.range (twoAt b (at_ + 2))).findSome? fun i =>
    let r := at_ + 6 + 12 * i
    if twoAt b r == 3 && twoAt b (r + 6) == 6 then
      let begins := texts + twoAt b (r + 10)
      some (String.ofList (((List.range (min 63 (twoAt b (r + 8) / 2))).map fun k => Char.ofNat (twoAt b (begins + 2 * k))).filter fun c => c.isAlphanum || c == '-'))
    else none
  match found with
  | some name => if name.isEmpty then "Font" else name
  | none => "Font"

/-- Reads a font, or says why it cannot be used. `index`: which one, in a file with several (`.ttc`). -/
def read (b : ByteArray) (index : Nat := 0) : Except String Font := do
  let first ← if fourAt b 0 == 0x74746366 then
      if index < fourAt b 8 then pure (fourAt b (12 + 4 * index)) else throw s!"There are only {fourAt b 8} fonts in this file."
    else if index == 0 then pure 0 else throw "There is only one font in this file."
  if fourAt b first == 0x4F54544F then throw "The outlines of this font are of the kind CFF (most .otf files, and Noto CJK). Take one with TrueType outlines, such as IPAex."
  if fourAt b first != 0x00010000 && fourAt b first != 0x74727565 then throw "This is not a TrueType font."
  let tables := (List.range (twoAt b (first + 4))).map fun i =>
    let r := first + 12 + 16 * i
    (String.ofList ((List.range 4).map fun k => Char.ofNat (byteAt b (r + k))), fourAt b (r + 8), fourAt b (r + 12))
  for (tag, least) in [("head", 54), ("hhea", 36), ("hmtx", 4), ("maxp", 6), ("loca", 4), ("glyf", 0), ("cmap", 4)] do
    match tableIn tables tag with
    | none => throw s!"The font has no table '{tag}'."
    | some (at_, size) =>
      if at_ + size > b.size then throw s!"The table '{tag}' of the font goes past its end."
      if size < least then throw s!"The table '{tag}' of the font is too short."
  let begins (tag : String) := ((tableIn tables tag).map (·.1)).getD b.size
  -- What the maker of the font allows.
  let allowed := twoAt b (begins "OS/2" + 8)
  if allowed % 16 == 2 || allowed &&& 0x200 != 0 then throw "The maker of this font does not allow to put it into documents."
  if allowed &&& 0x100 != 0 then throw "The maker of this font does not allow to put only a part of it into documents."
  let unitsPerEm := twoAt b (begins "head" + 18)
  if unitsPerEm == 0 then throw "The font does not say how large it is."
  let at_ := begins "cmap"
  let subtables := (List.range (twoAt b (at_ + 2))).filterMap fun i =>
    let r := at_ + 4 + 8 * i
    let place := at_ + fourAt b (r + 4)
    let unicode := twoAt b r == 0 || (twoAt b r == 3 && (twoAt b (r + 2) == 1 || twoAt b (r + 2) == 10))
    if unicode && (twoAt b place == 4 || twoAt b place == 12) then some (place, twoAt b place) else none
  -- Format 12 has the characters above U+FFFF too, such as 𠮷.
  let some (cmap, format) := subtables.find? (·.2 == 12) <|> subtables.head? | throw "The font does not say which glyph belongs to which character of Unicode."
  return { data := b, tables, name := nameIn b (begins "name"), unitsPerEm, glyphs := twoAt b (begins "maxp" + 4), cmap, format }

/-- The first of the rows from `low` to `high` that ends at `c` or later. They are in order. -/
def firstRow (ends : Nat → Nat) (c : Nat) : (fuel : Nat) → (low high : Nat) → Nat
  | 0, low, _ => low
  | fuel + 1, low, high =>
    if low ≥ high then low else
    let middle := (low + high) / 2
    if ends middle < c then firstRow ends c fuel (middle + 1) high else firstRow ends c fuel low middle

/-- The glyph for a character, or none if the font does not have it. -/
def glyph (f : Font) (char : Char) : Option Nat :=
  let b := f.data; let c := char.toNat; let t := f.cmap
  let g := if f.format == 12 then
      let n := fourAt b (t + 12)
      let r := t + 16 + 12 * firstRow (fun i => fourAt b (t + 16 + 12 * i + 4)) c 32 0 n
      if r < t + 16 + 12 * n && fourAt b r ≤ c then fourAt b (r + 8) + (c - fourAt b r) else 0
    else if c > 0xFFFF then 0 else
      let n := twoAt b (t + 6) / 2
      let i := firstRow (fun i => twoAt b (t + 14 + 2 * i)) c 17 0 n
      let begins := twoAt b (t + 16 + 2 * n + 2 * i)
      if i ≥ n || begins > c then 0 else
      let delta := twoAt b (t + 16 + 4 * n + 2 * i)
      let place := t + 16 + 6 * n + 2 * i
      let offset := twoAt b place
      if offset == 0 then (c + delta) % 65536 else
      let g := twoAt b (place + offset + 2 * (c - begins))
      if g == 0 then 0 else (g + delta) % 65536
  if g == 0 || g ≥ f.glyphs then none else some g

/-- How far a glyph moves on, and where it begins, in units of the font. The last widths of the table hold for all behind them. -/
def metrics (f : Font) (g : Nat) : Nat × Nat :=
  let n := twoAt f.data (f.start "hhea" + 34)
  let t := f.start "hmtx"
  if g < n then (twoAt f.data (t + 4 * g), twoAt f.data (t + 4 * g + 2))
  else (twoAt f.data (t + 4 * (n - 1)), twoAt f.data (t + 4 * n + 2 * (g - n)))

/-- The characters of a text that the font does not have, each once. -/
def missing (f : Font) (text : String) : List Char := text.toList.eraseDups.filter fun c => (f.glyph c).isNone
/-- How wide a character is, in units of the font. One that is not there counts as nothing. -/
def units (f : Font) (c : Char) : Nat := ((f.glyph c).map fun g => (f.metrics g).1).getD 0
/-- How far letters reach above the line they stand on, and below it (less than 0), in units of the font. -/
def ascent (f : Font) : Int := signedAt f.data (f.start "hhea" + 4)
def descent (f : Font) : Int := signedAt f.data (f.start "hhea" + 6)

/-- The outline of a glyph. A space has none. -/
def outline (f : Font) (g : Nat) : ByteArray :=
  let t := f.start "loca"
  let place (g : Nat) := if twoAt f.data (f.start "head" + 50) == 0 then 2 * twoAt f.data (t + 2 * g) else fourAt f.data (t + 4 * g)
  let glyf := f.start "glyf"
  if g < f.glyphs then f.data.extract (glyf + place g) (glyf + place (g + 1)) else .empty

/-- Where in an outline the numbers of other glyphs stand, of which it is made: `é` is often an `e` and an accent. -/
def partsFrom (b : ByteArray) : (fuel : Nat) → (i : Nat) → List Nat
  | 0, _ => []
  | fuel + 1, i =>
    if i + 4 > b.size then [] else
    let flags := twoAt b i
    let next := i + 4 + (if flags &&& 1 != 0 then 4 else 2) + (if flags &&& 0x80 != 0 then 8 else if flags &&& 0x40 != 0 then 4 else if flags &&& 8 != 0 then 2 else 0)
    (i + 2) :: (if flags &&& 0x20 != 0 then partsFrom b fuel next else [])
def parts (b : ByteArray) : List Nat := if signedAt b 0 < 0 then partsFrom b b.size 10 else []

/-- `glyphs`, and behind them all of which they are made. -/
def withParts (f : Font) : (fuel : Nat) → (i : Nat) → (glyphs : Array Nat) → (seen : Std.TreeMap Nat Nat) → Array Nat × Std.TreeMap Nat Nat
  | 0, _, glyphs, seen => (glyphs, seen)
  | fuel + 1, i, glyphs, seen =>
    if h : i < glyphs.size then
      let b := f.outline glyphs[i]
      let (glyphs, seen) := (parts b).foldl (init := (glyphs, seen)) fun (glyphs, seen) p =>
        let g := twoAt b p
        if seen.contains g then (glyphs, seen) else (glyphs.push g, seen.insert g glyphs.size)
      withParts f fuel (i + 1) glyphs seen
    else (glyphs, seen)

def padded (b : ByteArray) : ByteArray := b ++ ⟨Array.replicate ((4 - b.size % 4) % 4) 0⟩
def checksum (b : ByteArray) : Nat := ((List.range ((b.size + 3) / 4)).foldl (fun (sum : UInt32) i => sum + (fourAt b (4 * i)).toUInt32) 0).toNat

/-- A font in which glyph 0 is the one for what is missing, and glyph `i + 1` is `used[i]`. A glyph may be there twice. What finds a glyph by its character is left out: in a PDF nobody asks for it. -/
def subset (f : Font) (used : Array Nat) : ByteArray :=
  let glyphs := #[0] ++ used
  let seen := (List.range glyphs.size).foldl (fun (m : Std.TreeMap Nat Nat) i => m.insertIfNew glyphs[i]! i) {}
  let (glyphs, seen) := f.withParts (glyphs.size + f.glyphs) 0 glyphs seen
  let (glyf, loca) := glyphs.foldl (init := (ByteArray.empty, four 0)) fun (glyf, loca) g =>
    let b := f.outline g
    let b := (parts b).foldl (fun out p => setTwo out p (seen.getD (twoAt b p) 0)) b
    let glyf := glyf ++ padded b
    (glyf, loca ++ four glyf.size)
  let hmtx := glyphs.foldl (fun out g => let (wide, left) := f.metrics g; out ++ two wide ++ two left) .empty
  let head := setTwo (setTwo (setTwo (f.table "head") 8 0) 10 0) 50 1
  let tables := [("cvt ", f.table "cvt "), ("fpgm", f.table "fpgm"), ("glyf", glyf), ("head", head), ("hhea", setTwo (f.table "hhea") 34 glyphs.size),
    ("hmtx", hmtx), ("loca", loca), ("maxp", setTwo (f.table "maxp") 4 glyphs.size), ("prep", f.table "prep")].filter (·.2.size > 0)
  let n := tables.length
  let power := n.log2
  let begin_ := four 0x00010000 ++ two n ++ two (16 * 2 ^ power) ++ two power ++ two (16 * n - 16 * 2 ^ power)
  let (rows, _) := tables.foldl (init := (begin_, 12 + 16 * n)) fun (rows, at_) (tag, b) =>
    (rows ++ tag.toUTF8 ++ four (checksum b) ++ four at_ ++ four b.size, at_ + (padded b).size)
  let sum := checksum rows + tables.foldl (fun sum (_, b) => sum + checksum b) 0
  let whole := (0xB1B0AFBA + 2 ^ 32 - sum % 2 ^ 32) % 2 ^ 32
  tables.foldl (init := rows) fun out (tag, b) => out ++ padded (if tag == "head" then setTwo (setTwo b 8 (whole / 65536)) 10 (whole % 65536) else b)

end Font
end Tsunagi.pdf
