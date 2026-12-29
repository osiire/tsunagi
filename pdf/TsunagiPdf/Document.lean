module
public import TsunagiPdf.Image
public import Tsunagi.Gzip
public import Tsunagi.Data.Decimal
public import Tsunagi.Data.Hex
public import Std.Data.TreeSet
/-! A PDF file of pages with texts, lines, boxes and pictures at their places. The fonts are put into the file, so it looks the same everywhere, and what is copied out of it is the text that was put in. How a font is described follows `PDCIDFontType2Embedder` of Apache PDFBox.

One thing is done otherwise. PDFBox writes the glyph numbers of the font and has a table from them to the smaller font. Here all text is known before anything is written, so each character gets a number of its own. No table is needed, and two characters with the same glyph stay two when they are copied. -/

@[expose] public section
namespace Tsunagi.pdf

/-- Millimetres, in points. All lengths here are in points, 1/72 inch. -/
def mm (n : Decimal) : Decimal := ((n * 72).div 25.4 3).getD 0

structure Color where
  red : UInt8
  green : UInt8
  blue : UInt8
  deriving Repr, DecidableEq, Inhabited
namespace Color
def black : Color := ⟨0, 0, 0⟩
def white : Color := ⟨255, 255, 255⟩
/-- 0 is black, and 255 is white. -/
def gray (n : UInt8) : Color := ⟨n, n, n⟩
end Color

/-- How a text looks. -/
structure Style where
  /-- Which of the fonts of the document. The first is 0. -/
  font : Nat := 0
  size : Decimal := 10
  color : Color := .black
  /-- From one line to the next, in sizes of the letters. -/
  leading : Decimal := 1.5

/-- The line around something. -/
structure Border where
  width : Decimal := 0.5
  color : Color := .black

/-- What stands on a page. Places are from the left and from the top. What comes later lies above. -/
inductive Mark
  /-- One line of text. The letters stand on `y`. -/
  | text (x y : Decimal) (style : Style) (text : String)
  | line (x y toX toY : Decimal) (border : Border := {})
  | box (x y width height : Decimal) (fill : Option Color := none) (border : Option Border := some {})
  /-- Which of the images of the document. It is drawn out to this width and height. -/
  | image (x y width height : Decimal) (index : Nat)

def Mark.moved (x y : Decimal) : Mark → Mark
  | .text a b style t => .text (a + x) (b + y) style t
  | .line a b c d border => .line (a + x) (b + y) (c + x) (d + y) border
  | .box a b w h fill border => .box (a + x) (b + y) w h fill border
  | .image a b w h i => .image (a + x) (b + y) w h i

structure Page where
  /-- A4, if nothing else is said. -/
  width : Decimal := 595.28
  height : Decimal := 841.89
  marks : List Mark := []

structure Document where
  fonts : Array Font
  /-- Each is in the file once, however often it is shown. -/
  images : Array Image := #[]
  pages : List Page
  title : String := ""
  author : String := ""
  subject : String := ""

/-- How wide a text is, in points. A character that the font does not have counts as nothing. -/
def Font.width (f : Font) (size : Decimal) (text : String) : Decimal :=
  ((size * ((text.foldl (fun n c => n + f.units c) 0 : Nat) : Decimal)).div (f.unitsPerEm : Decimal) 3).getD 0

/-! ## Writing -/

/-- The check at the end of zlib (RFC 1950). -/
def adler (b : ByteArray) : Nat :=
  let (x, y) := b.foldl (fun ((x, y) : UInt32 × UInt32) c => let x := (x + c.toUInt32) % 65521; (x, (y + x) % 65521)) (1, 0)
  y.toNat * 65536 + x.toNat
def packed (b : ByteArray) : ByteArray := two 0x789C ++ gzip.blocks b (b.size + 1) 0 .empty ++ ⟨#[3, 0]⟩ ++ four (adler b)
def raw (b : ByteArray) (about : String) : ByteArray := s!"<< /Length {b.size} {about} >>\nstream\n".toUTF8 ++ b ++ "\nendstream".toUTF8
def stream (b : ByteArray) (more : String := "") : ByteArray := raw (packed b) s!"/Filter /FlateDecode{more}"

def hexadecimal (b : ByteArray) : String := String.ofList ((hex.encode b).toList.map fun c => Char.ofNat c.toNat)
/-- A length as PDF has it, without an exponent. -/
def number (d : Decimal) : String := (d.round 3).short.text
def Color.numbers (c : Color) : String :=
  let one (n : UInt8) := number (((n.toNat : Decimal).div 255 3).getD 0)
  s!"{one c.red} {one c.green} {one c.blue}"
/-- UTF-16, the way PDF has all text that is not shown on a page. -/
def utf16 (n : Nat) : ByteArray := if n < 65536 then two n else two (0xD800 + (n - 65536) / 1024) ++ two (0xDC00 + (n - 65536) % 1024)
def aboutText (s : String) : String := s!"<feff{hexadecimal (s.foldl (fun out c => out ++ utf16 c.toNat) .empty)}>"

/-- The characters of a document in one font, each with its number in the file and its glyph in the font. -/
abbrev Used := Std.TreeMap Nat (Nat × Nat)
def usedOf (f : Font) (chars : List Nat) : Except String Used := do
  let missing := chars.filter fun c => (f.glyph (Char.ofNat c)).isNone
  unless missing.isEmpty do
    throw s!"The font {f.name} does not have {", ".intercalate ((missing.take 20).map fun n => s!"{repr (Char.ofNat n)} (U+{hexadecimal (if n > 0xFFFF then four n else two n)})")}{if missing.length > 20 then " and others" else ""}."
  if chars.length > 65000 then throw "There are too many different characters in one font."
  return (chars.foldl (init := ((∅ : Used), 1)) fun (m, i) c => (m.insert c (i, (f.glyph (Char.ofNat c)).getD 0), i + 1)).1

/-- What each font has to show, or what is asked for and not there. -/
def Document.used (d : Document) : Except String (Array Used) := do
  let mut chars : Array (Std.TreeSet Nat) := Array.replicate d.fonts.size ∅
  for p in d.pages do
    for m in p.marks do
      match m with
      | .text _ _ style t =>
        if style.font ≥ d.fonts.size then throw s!"There is no font {style.font}: the document has {d.fonts.size}, and the first is 0."
        chars := chars.modify style.font fun set => t.foldl (fun set c => set.insert c.toNat) set
      | .image _ _ _ _ i => if i ≥ d.images.size then throw s!"There is no image {i}: the document has {d.images.size}, and the first is 0."
      | _ => pure ()
  (d.fonts.zip chars).mapM fun (f, set) => usedOf f set.toList

def Mark.written (used : Array Used) (height : Decimal) : Mark → String
  | .text x y style t =>
    let u := used.getD style.font ∅
    let codes := t.foldl (fun out c => out ++ two (((u.get? c.toNat).map (·.1)).getD 0)) ByteArray.empty
    s!"BT {style.color.numbers} rg /F{style.font} {number style.size} Tf {number x} {number (height - y)} Td <{hexadecimal codes}> Tj ET\n"
  | .line x y toX toY border => s!"{border.color.numbers} RG {number border.width} w {number x} {number (height - y)} m {number toX} {number (height - toY)} l S\n"
  | .box x y w h fill border =>
    let place := s!"{number x} {number (height - y - h)} {number w} {number h} re"
    (match fill with | some c => s!"{c.numbers} rg {place} f\n" | none => "")
    ++ (match border with | some b => s!"{b.color.numbers} RG {number b.width} w {place} S\n" | none => "")
  | .image x y w h i => s!"q {number w} 0 0 {number h} {number x} {number (height - y - h)} cm /I{i} Do Q\n"

/-- `l` in pieces of 100, more than which may not stand in one part of a table. -/
def hundreds (l : List α) : (fuel : Nat) → List (List α)
  | 0 => []
  | fuel + 1 => if l.isEmpty then [] else l.take 100 :: hundreds (l.drop 100) fuel
/-- Which character each number is. With this, text can be searched and copied. -/
def toUnicode (used : Used) : String :=
  let rows := used.toList.map fun (n, i, _) => s!"<{hexadecimal (two i)}> <{hexadecimal (utf16 n)}>\n"
  "/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def\n/CMapName /Adobe-Identity-UCS def\n/CMapType 2 def\n1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n"
  ++ String.join ((hundreds rows (rows.length + 1)).map fun l => s!"{l.length} beginbfchar\n{String.join l}endbfchar\n")
  ++ "endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n"

/-- Six letters that differ from one choice of glyphs to another, as a part of a font must have them before its name. -/
def tag (index : Nat) (used : Used) : String :=
  let n := used.foldl (fun sum n _ => (sum * 1000003 + n + 1) % 26 ^ 6) (7 + index)
  String.ofList ((List.range 6).map fun i => Char.ofNat (65 + n / 26 ^ i % 26))

/-- The five objects of a font. The first of them gets the number `at_`. -/
def Font.objects (f : Font) (index at_ : Nat) (used : Used) : List ByteArray :=
  let glyphs := used.toList.map (·.2.2)
  let thousandth (n : Int) : Int := Rounding.halfUp.divide (n * 1000) f.unitsPerEm
  let small := f.subset glyphs.toArray
  let name := s!"/{tag index used}+{f.name}"
  let widths := " ".intercalate ((0 :: glyphs).map fun g => toString (thousandth (f.metrics g).1))
  let box := " ".intercalate ([36, 38, 40, 42].map fun i => toString (thousandth (signedAt f.data (f.start "head" + i))))
  [s!"<< /Type /Font /Subtype /Type0 /BaseFont {name} /Encoding /Identity-H /DescendantFonts [{at_ + 1} 0 R] /ToUnicode {at_ + 4} 0 R >>".toUTF8,
   s!"<< /Type /Font /Subtype /CIDFontType2 /BaseFont {name} /CIDSystemInfo << /Registry (Adobe) /Ordering (Identity) /Supplement 0 >> /FontDescriptor {at_ + 2} 0 R /CIDToGIDMap /Identity /W [0 [{widths}]] >>".toUTF8,
   s!"<< /Type /FontDescriptor /FontName {name} /Flags 4 /FontBBox [{box}] /ItalicAngle {signedAt f.data (f.start "post" + 4)} /Ascent {thousandth f.ascent} /Descent {thousandth f.descent} /CapHeight {thousandth f.ascent} /StemV 80 /FontFile2 {at_ + 3} 0 R >>".toUTF8,
   stream small s!" /Length1 {small.size}",
   stream (toUnicode used).toUTF8]

def Image.object (i : Image) : ByteArray :=
  let color := if i.colors == 1 then "/DeviceGray" else if i.colors == 3 then "/DeviceRGB" else "/DeviceCMYK"
  let decode := if i.colors == 4 && i.adobe then " /Decode [1 0 1 0 1 0 1 0]" else ""
  raw i.data s!"/Type /XObject /Subtype /Image /Width {i.width} /Height {i.height} /ColorSpace {color} /BitsPerComponent 8{decode} /Filter /DCTDecode"

/-- The whole file. The same document always gives the same bytes. It says so if a font does not have a character, and does not leave a gap in the text. -/
def Document.file (d : Document) : Except String ByteArray := do
  if d.pages.isEmpty then throw "A PDF needs a page."
  let used ← d.used
  -- A font that shows nothing is left out.
  let fonts := ((List.range d.fonts.size).zip (d.fonts.toList.zip used.toList)).filter fun (_, _, u) => !u.isEmpty
  let firstImage := 4 + 5 * fonts.length
  let firstPage := firstImage + d.images.size
  let n := d.pages.length
  let fontNames := String.join ((List.range fonts.length).zip fonts |>.map fun (k, i, _) => s!" /F{i} {4 + 5 * k} 0 R")
  let imageNames := String.join ((List.range d.images.size).map fun i => s!" /I{i} {firstImage + i} 0 R")
  let about := String.join ([("Title", d.title), ("Author", d.author), ("Subject", d.subject)].filterMap fun (k, v) => if v.isEmpty then none else some s!" /{k} {aboutText v}")
  let objects := [
      "<< /Type /Catalog /Pages 2 0 R >>".toUTF8,
      s!"<< /Type /Pages /Count {n} /Kids [{" ".intercalate ((List.range n).map fun i => s!"{firstPage + 2 * i} 0 R")}] /Resources << /Font <<{fontNames} >> /XObject <<{imageNames} >> >> >>".toUTF8,
      s!"<< /Producer (Tsunagi){about} >>".toUTF8]
    ++ ((List.range fonts.length).zip fonts |>.flatMap fun (k, i, f, u) => f.objects i (4 + 5 * k) u)
    ++ d.images.toList.map Image.object
    ++ ((List.range n).zip d.pages |>.flatMap fun (i, p) => [
      s!"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {number p.width} {number p.height}] /Contents {firstPage + 2 * i + 1} 0 R >>".toUTF8,
      stream (String.join (p.marks.map (Mark.written used p.height))).toUTF8])
  -- The bytes above 127 tell others that this is not text.
  let begin_ : ByteArray := "%PDF-1.7\n%".toUTF8 ++ ⟨#[0xE2, 0xE3, 0xCF, 0xD3, 10]⟩
  let (out, places, _) := objects.foldl (init := (begin_, #[], 1)) fun (out, places, i) (o : ByteArray) =>
    (out ++ s!"{i} 0 obj\n".toUTF8 ++ o ++ "\nendobj\n".toUTF8, places.push out.size, i + 1)
  let ten (n : Nat) : String := let l := Nat.toDigits 10 n; String.ofList (List.replicate (10 - l.length) '0' ++ l)
  let rows := String.join (places.toList.map fun p => s!"{ten p} 00000 n \n")
  return out ++ s!"xref\n0 {places.size + 1}\n0000000000 65535 f \n{rows}trailer\n<< /Size {places.size + 1} /Root 1 0 R /Info 3 0 R >>\nstartxref\n{out.size}\n%%EOF\n".toUTF8

end Tsunagi.pdf
