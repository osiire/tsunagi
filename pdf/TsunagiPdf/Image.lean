module
public import TsunagiPdf.Font
/-! Pictures. A JPEG goes into a PDF as it is, so only its size and its colours are looked for here. -/

@[expose] public section
namespace Tsunagi.pdf

structure Image where
  data : ByteArray
  /-- In pixels. -/
  width : Nat
  height : Nat
  /-- How many colours: 1 is gray, 3 is colour, 4 is for printing. -/
  colors : Nat
  /-- Adobe writes the four colours for printing the other way round. -/
  adobe : Bool

namespace Image

def segments (b : ByteArray) : (fuel : Nat) → (i : Nat) → (adobe : Bool) → Except String Image
  | 0, _, _ => throw "This JPEG does not say how large it is."
  | fuel + 1, i, adobe =>
    if i + 9 > b.size || byteAt b i != 0xFF then throw "This JPEG does not say how large it is." else
    let kind := byteAt b (i + 1)
    if kind == 0xFF then segments b fuel (i + 1) adobe
    else if kind == 0xC0 || kind == 0xC1 || kind == 0xC2 then
      let image : Image := { data := b, height := twoAt b (i + 5), width := twoAt b (i + 7), colors := byteAt b (i + 9), adobe }
      if byteAt b (i + 4) != 8 then throw "Only a JPEG with 8 bits for each colour can be shown."
      else if image.width == 0 || image.height == 0 then throw "This JPEG does not say how large it is."
      else if image.colors != 1 && image.colors != 3 && image.colors != 4 then throw s!"A JPEG with {image.colors} colours cannot be shown."
      else return image
    else if 0xC3 ≤ kind && kind ≤ 0xCF && kind != 0xC4 && kind != 0xC8 && kind != 0xCC then throw "This kind of JPEG cannot be shown in a PDF."
    else segments b fuel (i + 2 + twoAt b (i + 2)) (adobe || (kind == 0xEE && b.extract (i + 4) (i + 9) == "Adobe".toUTF8))

/-- Reads a JPEG, or says why it cannot be used. Cameras may only note that a picture is to be turned: that is not looked at. -/
def jpeg (b : ByteArray) : Except String Image := if twoAt b 0 == 0xFFD8 then segments b b.size 2 false else throw "This is not a JPEG."

end Image
end Tsunagi.pdf
