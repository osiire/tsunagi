# PDF files for Tsunagi

For what a business prints or sends: invoices, delivery notes, certificates, lists. A program makes a **new** PDF from its own data, with text in any language that is written from left to right, tables that go on over several pages, lines, boxes and JPEG pictures. All of it is plain Lean: it calls no other program and no C library, and asks Linux for nothing.

It does not read, change or join PDFs that are there already.

[![An invoice in Japanese on three pages. The table goes on from page to page with its titles, long names are in two lines, amounts stand on the right, and the sums and the tax are at the end.](../assets/invoice.png)](../assets/invoice.pdf)

[This invoice](../assets/invoice.pdf) is made by [`programs/Invoice/Main.lean`](../programs/Invoice/Main.lean), with the font IPAex Gothic. All names and amounts are made up. To make it yourself, with `ipaexg.ttf` from [here](https://moji.or.jp/ipafont/):

```sh
cd programs && lake build invoice
.lake/build/bin/invoice ipaexg.ttf invoice.pdf
```

```toml
[[require]]
name = "tsunagi-pdf"
git = "https://github.com/osiire/tsunagi"
subDir = "pdf"
rev = "main"
```

It is newer than `v0.4.0`, so there is no tag with it yet. This brings `tsunagi` along. A whole program, `list FONT TO`:

```lean
module
public import Tsunagi
public import TsunagiPdf
public section
open Tsunagi

def list (font : pdf.Font) : Except String ByteArray := do
  let fonts := #[font]
  let table : pdf.Table := {
    columns := [{ title := "What", width := 200 }, { title := "Price", width := 80, align := .right }]
    rows := [["Tea", "3.50"], ["A cake with a long name, which goes on in the next line if it has to", "12.00"]]
    foot := [["Sum", "15.50"]] }
  let pages ← pdf.flow fonts .a4 [.text "Order 42" { size := 20 }, .space 10, .table table]
    fun page pages => (·.1) <$> pdf.paragraph fonts { size := 8 } .center 0 800 595 s!"{page} / {pages}"
  ({ fonts, pages, title := "Order 42" } : pdf.Document).file

tsu function draw (font : bytes) -> ok (data : bytes) | bad (why : text) apart :=
  match pdf.Font.read font >>= list with | .ok data => ok data | .error e => bad (e ++ "\n")
tsu function names (arguments : texts) -> ok (font : text, to : text) | bad := match arguments with | [font, to] => ok font to | _ => bad

tsu main (outside : outside)
  arguments
    | err => exit status=9
  names
    | bad => print text="list FONT TO\n"; exit status=2
  placeOf text=font path=from_
    | bad => exit status=2
  placeOf text=to path=to_
    | bad => exit status=2
  loadFile path=from_ data=font
    | missing | err => print text="cannot read FONT\n"; exit status=1
  draw
    | bad => print text=why; exit status=1
  saveFile path=to_
    | err => print text="cannot write TO\n"; exit status=1
  exit status=0
```

A web server sends the bytes with `http.Answer.shown "invoice.pdf" "application/pdf"` or `.download`. To calculate holds up the other tasks, so do it `apart`, as here. 1,000 rows on 53 pages took 0.08 seconds, and 10,000 rows 0.8.

## Fonts

A PDF needs a font, and none comes with this package. `pdf.Font.read bytes` takes a TrueType font: a `.ttf`, or one of several in a `.ttc` with `index`. Read it once when the program starts, and keep it in a cell.

- For Japanese, [IPAex](https://moji.or.jp/ipafont/) works, Gothic and Mincho. **Noto CJK and most `.otf` files do not**: their outlines are of another kind (CFF), and `read` says so.
- Only the glyphs that are used go into the file, so an invoice has about 40 kB and not 6 MB.
- What is copied out of the PDF, or searched in it, is the text that was put in.
- **A character that the font does not have is an error**, which names it. There is no gap in the text that nobody notices. If people write the text, ask `font.missing text` before.
- `read` refuses a font whose maker does not allow to put it into documents. What else its licence says is for you to read.
- A document has several fonts, `fonts := #[gothic, mincho]`, and a `Style` says which: `{ font := 1, size := 12, color := ⟨180, 0, 0⟩ }`. For bold letters take a bold font.

## Pages that follow each other: `pdf.flow`

`pdf.flow fonts paper blocks every` puts blocks below each other, on as many pages as it takes.

| Block | |
|---|---|
| `.text "..." style align` | broken into lines. Between Japanese characters a line may end anywhere, but does not begin with `、` or `）` or end with `（`. Words of other languages stay whole |
| `.space 10` | |
| `.table t` | see below |
| `.marks height marks` | what you place yourself, and what stays together, such as the head of an invoice |
| `.newPage` | |

All lengths are in points, 1/72 inch, and `pdf.mm 20` makes them from millimetres. `paper` is `.a4`, `pdf.Paper.a4.turned`, or your own `{ width := .., left := .. }`. `every` says what stands on each page besides, and knows how many there are.

A `Table` has `columns`, `rows`, and `foot` for sums. The titles are there again on each page. A row goes to the next page if it does not fit, and is only cut if no page has room for it.

**A column on the right does not break its texts.** `1,234,567` in two lines could be read as another amount, so what is too wide there is an error. `breaks := true` changes that.

## At places of your own

A `Page` is a list of `Mark`s: `.text x y style "..."`, `.line`, `.box` with `fill` and `border`, and `.image x y width height index`. Places are from the left and from the **top**. For a text, `y` is the line that the letters stand on. `pdf.paragraph fonts style align x y width text` makes the marks of a text in lines, with `y` as its top, and says how high it is. `font.width size text` says how wide a text is. Nobody looks whether marks of your own lie on each other or beyond the page.

A picture is `pdf.Image.jpeg bytes`, in the `images` of the `Document`. It is in the file once, however often it is shown.

What is missing is in [`LIMITS.md`](../LIMITS.md#pdf). How fonts are taken apart and described follows [Apache PDFBox](https://pdfbox.apache.org/).
