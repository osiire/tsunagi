module
public import TsunagiPdf.Document
/-! Where things go: texts that are broken into lines, tables, and pages that follow each other when one is full. All of this only makes `Mark`s, which `Document.file` writes.

What does not fit where it has to go is an error, and is never cut off. Only marks that one places oneself are not looked at. -/

@[expose] public section
namespace Tsunagi.pdf

inductive Align
  | left | center | right
  deriving Repr, DecidableEq, Inhabited

/-! ## Lines -/

def isSpace (c : Char) : Bool := c == ' ' || c == '\u3000'
/-- Characters between which a line may be broken without a space: Chinese, Japanese and what is written with them. -/
def isWide (c : Char) : Bool := let n := c.toNat; (0x2E80 ≤ n && n < 0xA4D0) || (0xAC00 ≤ n && n < 0xD7B0) || (0xF900 ≤ n && n < 0xFB00) || (0xFE30 ≤ n && n < 0xFE50) || (0xFF00 ≤ n && n < 0xFFF0) || 0x20000 ≤ n
/-- What may not begin a line. -/
def notFirst : List Char := "、。，．・：；？！ー）〕］｝〉》」』】〙〗々ゝゞヽヾぁぃぅぇぉっゃゅょゎァィゥェォッャュョヮヵヶ｡｣､･ｧｨｩｪｫｬｭｮｯｰﾞﾟ,.:;?!)]}%‐–—…‥’”℃％".toList
/-- What may not end a line. -/
def notLast : List Char := "（〔［｛〈《「『【〘〖｢([{‘“$¥￥＄".toList
def mayBreak (a b : Char) : Bool :=
  if isSpace b then false else if isSpace a then true
  else if notFirst.contains b || notLast.contains a then false else isWide a || isWide b

/-- Pieces that stay together, each with the spaces behind it. -/
def pieces (l : List Char) : List (List Char) :=
  let (last, done) := l.foldl (init := (([] : List Char), ([] : List (List Char)))) fun (now, done) c => match now with
    | a :: _ => if mayBreak a c then ([c], now.reverse :: done) else (c :: now, done)
    | [] => ([c], done)
  (if last.isEmpty then done else last.reverse :: done).reverse

/-- The lines that are there already. A tab counts as a space. -/
def ownLines (text : String) : List String := (((text.replace "\r\n" "\n").replace "\r" "\n").replace "\t" " ").splitOn "\n"

/-- Without the spaces at the end. `l` is the wrong way round, and so is what comes out. -/
def bare (l : List Char) : List Char := l.dropWhile isSpace

/-- `text` in lines that are not wider than `width`. A word that is too wide for a line of its own is cut. If even one character is too wide, it stands alone and is too wide: `tooWide` finds it. -/
def wrapped (f : Font) (size width : Decimal) (text : String) : List String :=
  let most := (((width * (f.unitsPerEm : Decimal)).div size 0 .floor).bind Decimal.whole).getD 0
  let wide (l : List Char) : Int := l.foldl (fun n c => n + f.units c) 0
  let line (now : List Char) := String.ofList (bare now).reverse
  (ownLines text).flatMap fun own =>
    -- `now` is the line that is being filled, the wrong way round, and `n` how wide it is with all its spaces.
    let (now, _, done) := (pieces own.toList).foldl (init := (([] : List Char), (0 : Int), ([] : List String))) fun (now, n, done) p =>
      let seen := wide (bare p.reverse)
      if n + seen ≤ most then (p.reverse ++ now, n + wide p, done) else
      let done := if (bare now).isEmpty then done else line now :: done
      p.foldl (init := (([] : List Char), (0 : Int), done)) fun (now, n, done) c =>
        let w := f.units c
        if now.isEmpty || isSpace c || n + w ≤ most then (c :: now, n + w, done) else ([c], w, line now :: done)
    (line now :: done).reverse
def tooWide (f : Font) (size width : Decimal) (lines : List String) : Option String := lines.find? fun l => width < f.width size l

/-- How high a line is. -/
def Style.height (s : Style) : Decimal := s.size * s.leading
/-- Lines below each other in a column that is `width` wide. `y` is the top of the first. -/
def linesAt (f : Font) (style : Style) (align : Align) (x y width : Decimal) (lines : List String) : List Mark :=
  let part (n : Int) : Decimal := ((style.size * (n : Decimal)).div (f.unitsPerEm : Decimal) 3).getD 0
  -- The letters are in the middle of the height of a line.
  let base := (style.height - part (f.ascent - f.descent)) * 0.5 + part f.ascent
  (List.range lines.length).zip lines |>.filterMap fun (i, l) =>
    if l.isEmpty then none else
    let left := match align with
      | .left => 0
      | .center => (width - f.width style.size l) * 0.5
      | .right => width - f.width style.size l
    some (.text ((x + left).round 3) ((y + base + style.height * (i : Decimal)).round 3) style l)

def fontOf (fonts : Array Font) (style : Style) : Except String Font := do
  let some f := fonts[style.font]? | throw s!"There is no font {style.font}: there are {fonts.size}, and the first is 0."
  if style.size ≤ 0 || style.leading ≤ 0 then throw "The size of letters, and the way from line to line, must be more than 0."
  return f
/-- A text at a place of its own, broken into lines. Gives how high it is too. -/
def paragraph (fonts : Array Font) (style : Style) (align : Align) (x y width : Decimal) (text : String) : Except String (List Mark × Decimal) := do
  let f ← fontOf fonts style
  let lines := wrapped f style.size width text
  if let some l := tooWide f style.size width lines then throw s!"There is too little room for '{l}'."
  return (linesAt f style align x y width lines, style.height * (lines.length : Decimal))

/-! ## Tables -/

structure Column where
  title : String
  width : Decimal
  align : Align := .left
  /-- Whether a text that is too wide goes on in the next line. If not, it is an error. So it is for what stands on the right, since an amount that is cut in two can be read as another one. -/
  breaks : Bool := align != .right

structure Table where
  columns : List Column
  /-- One text for each column. -/
  rows : List (List String)
  /-- Rows at the end that look like the titles, such as a sum. -/
  foot : List (List String) := []
  style : Style := {}
  /-- For the titles, which are there again on each page. -/
  head : Style := style
  headFill : Option Color := some (.gray 230)
  padding : Decimal := 3
  border : Option Border := some {}

/-- A row whose texts are in lines. -/
structure Row where
  font : Font
  style : Style
  fill : Option Color := none
  /-- Titles are in the middle, whatever is below them. -/
  title : Bool := false
  cells : List (Column × List String)
def Row.lines (r : Row) : Nat := r.cells.foldl (fun n (_, l) => max n l.length) 1
def Row.height (r : Row) (padding : Decimal) : Decimal := r.style.height * (r.lines : Decimal) + padding * 2
def Row.marks (r : Row) (t : Table) (x y : Decimal) : List Mark :=
  let height := r.height t.padding
  (r.cells.foldl (init := (x, ([] : List Mark))) fun (x, out) (c, lines) =>
    let align := if r.title then .center else c.align
    (x + c.width, out ++ .box x y c.width height r.fill t.border :: linesAt r.font r.style align (x + t.padding) (y + t.padding) (c.width - t.padding * 2) lines)).2

def Table.row (t : Table) (fonts : Array Font) (style : Style) (fill : Option Color) (what : String) (texts : List String) : Except String Row := do
  let f ← fontOf fonts style
  if texts.length != t.columns.length then throw s!"{what} of the table has {texts.length} texts, and there are {t.columns.length} columns."
  let cells ← (t.columns.zip texts).mapM fun (c, text) => do
    let width := c.width - t.padding * 2
    let lines := if c.breaks then wrapped f style.size width text else ownLines text
    if let some l := tooWide f style.size width lines then throw s!"{what} of the table: the column '{c.title}' is too narrow for '{l}'."
    return (c, lines)
  return { font := f, style, fill, cells }

/-! ## Pages that follow each other -/

structure Paper where
  width : Decimal := 595.28
  height : Decimal := 841.89
  left : Decimal := mm 20
  right : Decimal := mm 20
  top : Decimal := mm 20
  bottom : Decimal := mm 20
namespace Paper
def a4 : Paper := {}
/-- The long side below. The borders stay as they are. -/
def turned (p : Paper) : Paper := { p with width := p.height, height := p.width }
/-- How much room there is between the borders. -/
def room (p : Paper) : Decimal := p.width - p.left - p.right
end Paper

inductive Block
  /-- It may go on on the next page. -/
  | text (text : String) (style : Style := {}) (align : Align := .left)
  | space (height : Decimal)
  /-- What stays together on one page. Places are from the left border and from where the block begins. -/
  | marks (height : Decimal) (marks : List Mark)
  /-- It may go on on the next page, with its titles. -/
  | table (table : Table)
  | newPage

/-- The pages that are done, and the one that is being filled down to `y`. -/
structure Flow where
  done : List (List Mark) := []
  now : List (List Mark) := []
  y : Decimal

namespace Flow
def next (s : Flow) (p : Paper) : Flow := { done := s.now.reverse.flatten :: s.done, y := p.top }
def add (s : Flow) (height : Decimal) (marks : List Mark) : Flow := { s with now := marks :: s.now, y := s.y + height }
/-- How much is left of the page. -/
def left (s : Flow) (p : Paper) : Decimal := p.height - p.bottom - s.y

def lines (p : Paper) (f : Font) (style : Style) (align : Align) (s : Flow) (l : List String) : Except String Flow :=
  l.foldlM (init := s) fun s line => do
    let s := if s.left p < style.height then s.next p else s
    if s.left p < style.height then throw "The page is too low for one line of text."
    return s.add style.height (linesAt f style align p.left s.y p.room [line])

/-- `again` begins a new page of the table, with its titles. `full` is the room below them. A row goes to the next page if it does not fit here, and is only cut if no page has room for all of it. -/
def row (p : Paper) (t : Table) (full : Decimal) (again : Flow → Flow) : (fuel : Nat) → Row → Flow → Except String Flow
  | 0, _, _ => throw "The page is too low for the table."
  | fuel + 1, r, s =>
    let height := r.height t.padding
    if height ≤ s.left p then return s.add height (r.marks t p.left s.y)
    else if height ≤ full then row p t full again fuel r (again s)
    else
      let n := (((s.left p - t.padding * 2).div r.style.height 0 .floor).bind Decimal.whole).getD 0 |>.toNat
      if n == 0 then row p t full again fuel r (again s) else
      let part : Row := { r with cells := r.cells.map fun (c, l) => (c, l.take n) }
      row p t full again fuel { r with cells := r.cells.map fun (c, l) => (c, l.drop n) } (again (s.add (part.height t.padding) (part.marks t p.left s.y)))

def table (p : Paper) (fonts : Array Font) (t : Table) (s : Flow) : Except String Flow := do
  let width := (t.columns.map (·.width)).sum
  if p.room < width then throw s!"The table is {number width} points wide, and there are {number p.room} between the borders."
  let head ← t.row fonts t.head t.headFill "The head" (t.columns.map (·.title))
  let head := { head with title := true }
  let numbered (l : List (List String)) := (List.range l.length).zip l
  let rows ← (numbered t.rows).mapM fun (i, r) => t.row fonts t.style none s!"Row {i + 1}" r
  let foot ← (numbered t.foot).mapM fun (i, r) => t.row fonts t.head t.headFill s!"Row {i + 1} of the foot" r
  let headHeight := head.height t.padding
  let full := p.height - p.top - p.bottom - headHeight
  let titled (s : Flow) := s.add headHeight (head.marks t p.left s.y)
  let again (s : Flow) := titled (s.next p)
  if full ≤ 0 then throw "The page is too low for the titles of the table."
  -- The titles do not stand alone at the end of a page.
  let first := match rows ++ foot with | r :: _ => let h := r.height t.padding; if h ≤ full then h else r.style.height + t.padding * 2 | [] => 0
  let s := titled (if s.left p < headHeight + first && p.top < s.y then s.next p else s)
  (rows ++ foot).foldlM (init := s) fun s r => row p t full again (2 * r.lines + 2) r s

def block (p : Paper) (fonts : Array Font) (s : Flow) : Block → Except String Flow
  | .text text style align => do
    let f ← fontOf fonts style
    let l := wrapped f style.size p.room text
    if let some l := tooWide f style.size p.room l then throw s!"There is too little room for '{l}'."
    s.lines p f style align l
  -- At the end of a page, the space ends with it.
  | .space height => return if s.left p < height then s.next p else s.add height []
  | .marks height marks => do
    let s := if s.left p < height then s.next p else s
    if s.left p < height then throw s!"A block is {number height} points high, and there are {number (s.left p)} on a page."
    return s.add height (marks.map (·.moved p.left s.y))
  | .table t => s.table p fonts t
  | .newPage => return s.next p
end Flow

/-- Puts the blocks below each other, on as many pages as it takes. `every page pages` is what stands on each page besides, such as `1/3`. Its places are from the corner of the page. -/
def flow (fonts : Array Font) (paper : Paper) (blocks : List Block) (every : (page pages : Nat) → Except String (List Mark) := fun _ _ => pure []) : Except String (List Page) := do
  let s ← blocks.foldlM (init := ({ y := paper.top } : Flow)) (Flow.block paper fonts)
  let pages := (s.next paper).done.reverse
  (List.range pages.length).zip pages |>.mapM fun (i, marks) => return { width := paper.width, height := paper.height, marks := marks ++ (← every (i + 1) pages.length) }

end Tsunagi.pdf
