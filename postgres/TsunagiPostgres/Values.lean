module
public import TsunagiPostgres.Words
/-! What goes to the server beside the question, and the rows that come back. All goes as text, as PostgreSQL writes it. -/

@[expose] public section
namespace Tsunagi.postgres

/-- What stands for `$1`, `$2` and so on. It never becomes a part of the SQL text. A number with a point goes as `.text`. For dates
and times see `Time.lean`. -/
inductive Value
  | null
  | text (s : String)
  | nat (n : Nat)
  | int (n : Int)
  | bool (b : Bool)
  | bytes (b : ByteArray)
abbrev Values := List Value

def digit (n : UInt8) : UInt8 := if n < 10 then 0x30 + n else 0x57 + n
def digitValue (c : UInt8) : Option UInt8 :=
  if 0x30 ≤ c && c ≤ 0x39 then some (c - 0x30) else if 0x61 ≤ c && c ≤ 0x66 then some (c - 0x57) else none
def hex (b : ByteArray) : ByteArray := b.foldl (fun out c => (out.push (digit (c / 16))).push (digit (c % 16))) (.emptyWithCapacity (2 * b.size))

/-- `none` is NULL. -/
def Value.written : Value → Option ByteArray
  | .null => none
  | .text s => some s.toUTF8
  | .nat n => some (toString n).toUTF8
  | .int n => some (toString n).toUTF8
  | .bool b => some (if b then "t" else "f").toUTF8
  | .bytes b => some ("\\x".toUTF8 ++ hex b)

/-- What a column can be read as. `none`: it is something else. NULL is only an `Option`. -/
class Column (α : Type) where
  read : Option ByteArray → Option α
def textIn (b : Option ByteArray) : Option String := b.bind String.fromUTF8?
def intIn (s : String) : Option Int := s.toInt?
def bytesIn (b : ByteArray) : Option ByteArray :=
  if b.size % 2 != 0 || b.size < 2 || b[0]! != 0x5c || b[1]! != 0x78 then none else
  let rec go : Nat → Nat → ByteArray → Option ByteArray
    | 0, _, out => some out
    | n + 1, i, out => match digitValue b[i]!, digitValue b[i + 1]! with
      | some x, some y => go n (i + 2) (out.push (16 * x + y))
      | _, _ => none
  go (b.size / 2 - 1) 2 (.emptyWithCapacity (b.size / 2))
instance : Column String := ⟨textIn⟩
instance : Column Nat := ⟨fun b => (textIn b).bind String.toNat?⟩
instance : Column Int := ⟨fun b => (textIn b).bind intIn⟩
instance : Column Bool := ⟨fun b => match textIn b with | some "t" => some true | some "f" => some false | _ => none⟩
instance : Column ByteArray := ⟨fun b => b.bind bytesIn⟩
instance {α} [Column α] : Column (Option α) := ⟨fun | none => some none | b => (Column.read b).map some⟩

abbrev Row := Array (Option ByteArray)
/-- Column `i`, from 0, as what is wanted there: `let name : String ← row.get 0`. -/
def Row.get {α} [Column α] (row : Row) (i : Nat) : Option α := row[i]?.bind Column.read

structure Rows where
  names : Array String := #[]
  rows : Array Row := #[]
  /-- What the server calls it, such as `INSERT 0 1`. -/
  tag : String := ""
  deriving Inhabited
/-- Reads every row, or gives `none` if one is not as expected. -/
def Rows.all {α} (r : Rows) (read : Row → Option α) : Option (List α) := r.rows.toList.mapM read
/-- The only row. `none` also if there are more, or none. -/
def Rows.one {α} (r : Rows) (read : Row → Option α) : Option α := if h : r.rows.size = 1 then read r.rows[0] else none
/-- How many rows were changed or found. -/
def Rows.count (r : Rows) : Nat := ((r.tag.splitOn " ").getLast?.bind String.toNat?).getD 0

/-! ## A question -/

/-- Parse, Bind, Describe, Execute, for one statement. The server refuses a text with more than one. -/
def statement (sql : String) (values : Values) : Except Problem ByteArray :=
  match ended sql with
  | none => .error { message := "there is a zero in the SQL text" }
  | some text =>
    if values.length > 65535 then .error { message := "there are more than 65535 values" } else
    let body := values.foldl (init := zero ++ zero ++ number2 0 ++ number2 values.length) fun out v => match v.written with
      | none => out ++ number4 4294967295
      | some b => out ++ number4 b.size ++ b
    if body.size > 1000000000 then .error { message := "the values are too long" } else
    .ok (message 0x50 (zero ++ text ++ number2 0) ++ message 0x42 (body ++ number2 0) ++ message 0x44 (⟨#[0x50]⟩ ++ zero)
      ++ message 0x45 (zero ++ number4 0))
/-- Sync: the server answers, and what was asked since the last one is done as a whole, or not at all. -/
def sync : ByteArray := message 0x53 .empty
def question (sql : String) (values : Values) : Except Problem ByteArray := (statement sql values).map (· ++ sync)

/-! ## What the server says unasked -/

/-- What somebody has said with `NOTIFY`. -/
structure Notice where
  channel : String
  text : String
  deriving Repr, DecidableEq, Inhabited
abbrev Notices := List Notice
/-- The body of a `NotificationResponse`: who has said it, where, and what. -/
def noticeIn (b : ByteArray) : Option Notice := do
  let (channel, next) ← endedAt b 4
  let (text, next) ← endedAt b next
  if next != b.size then none else return { channel := ← String.fromUTF8? channel, text := ← String.fromUTF8? text }

/-! ## Its answer, which can come in pieces of any size -/

/-- What belongs to a connection between two questions. -/
structure Session where
  /-- What the server has said unasked. -/
  rest : ByteArray := .empty
  /-- How many bytes an answer may have. All of it is kept in memory, so there must be an end. -/
  most : Nat := 16777216
  /-- What others have said meanwhile. `none`: this connection does not listen, and it is thrown away. -/
  heard : Option (Array Notice) := none

/-- How it stands with the transaction after an answer. -/
inductive Status | idle | inside | failed
  deriving DecidableEq, Repr

structure Answer where
  most : Nat
  /-- The beginning of a message whose end is not here yet, in pieces, the last one first. They are put together only once it is
  whole: with each piece again, a long value would take very long. -/
  pieces : List ByteArray := []
  held : Nat := 0
  /-- How long this message is, as far as one knows. -/
  need : Nat := 0
  size : Nat := 0
  names : Array String := #[]
  /-- In pieces, the last one first, so that nothing long is copied each time. -/
  rows : List (Array Row) := []
  /-- The server has said that it is done. -/
  tag : Option String := none
  problem : Option Problem := none
  heard : Option (Array Notice) := none

inductive Read
  | more (a : Answer)
  | whole (session : Session) (status : Status) (result : Except Problem Rows)
  | bad (why : String)

def namesIn (b : ByteArray) : Option (Array String) :=
  let rec go : Nat → Nat → Array String → Option (Array String)
    | 0, i, l => if i == b.size then some l else none
    | n + 1, i, l => match endedAt b i with
      | none => none
      | some (name, next) => if next + 18 > b.size then none else go n (next + 18) (l.push (String.fromUTF8Lossy name))
  if b.size < 2 then none else go (number2At b 0) 2 #[]
def rowIn (b : ByteArray) : Option Row :=
  let rec go : Nat → Nat → Row → Option Row
    | 0, i, l => if i == b.size then some l else none
    | n + 1, i, l => if i + 4 > b.size then none else
      let size := number4At b i
      if size == 4294967295 then go n (i + 4) (l.push none)
      else if i + 4 + size > b.size then none else go n (i + 4 + size) (l.push (some (b.extract (i + 4) (i + 4 + size))))
  if b.size < 2 then none else go (number2At b 0) 2 #[]

def Answer.whole (a : Answer) (status : UInt8) (rest : ByteArray) : Read :=
  let session := { rest, most := a.most, heard := a.heard }
  let status := match status with | 0x49 => some Status.idle | 0x54 => some .inside | 0x45 => some .failed | _ => none
  match status, a.problem, a.tag with
  | some s, some p, _ => .whole session s (.error p)
  | some s, none, some tag => .whole session s (.ok { names := a.names, rows := a.rows.reverse.foldl (· ++ ·) #[], tag })
  | _, _, _ => .bad "the server has not answered the question"

/-- Reads the messages that are whole. `new` are the rows of this piece. -/
def Answer.read (a : Answer) (data : ByteArray) : Read :=
  let rec go (b : ByteArray) : Nat → Nat → Answer → Array Row → Read
    | 0, _, _, _ => .bad "this cannot be"
    | fuel + 1, i, a, new => match take b i a.most with
      | .bad => .bad "the server does not speak as PostgreSQL does"
      | .tooLong => .bad s!"the answer is longer than {a.most} bytes"
      | .part => .more { a with
          pieces := [b.extract i b.size], held := b.size - i, need := if b.size < i + 5 then 0 else 1 + number4At b (i + 1)
          rows := if new.isEmpty then a.rows else new :: a.rows }
      | .message kind body next => match kind with
        -- What can come at any time, and what only says that all is well.
        | 0x4e | 0x53 | 0x31 | 0x32 | 0x6e => go b fuel next a new
        | 0x41 => match a.heard with
          | none => go b fuel next a new
          | some heard => match noticeIn body with
            | some notice => go b fuel next { a with heard := some (heard.push notice) } new
            | none => .bad "what somebody has said makes no sense"
        | 0x54 => match namesIn body with
          | some names => go b fuel next { a with names } new
          | none => .bad "the names of the columns make no sense"
        | 0x44 => match rowIn body with
          | some row => if row.size == a.names.size then go b fuel next a (new.push row) else .bad "a row is not as long as the others"
          | none => .bad "a row makes no sense"
        | 0x43 => match endedAt body 0 with
          | some (tag, _) => go b fuel next { a with tag := some (String.fromUTF8Lossy tag) } new
          | none => .bad "the end of the rows makes no sense"
        | 0x49 => go b fuel next { a with tag := some "" } new
        | 0x45 => go b fuel next { a with problem := a.problem <|> some (problemIn body) } new
        | 0x5a => if body.size != 1 then .bad "the end of the answer makes no sense" else
          { a with rows := if new.isEmpty then a.rows else new :: a.rows }.whole body[0]! (b.extract next b.size)
        | 0x47 | 0x48 | 0x57 => .bad "COPY is not for this library"
        | _ => .bad "the server does not speak as PostgreSQL does"
  let size := a.size + data.size
  if size > a.most then .bad s!"the answer is longer than {a.most} bytes" else
  let held := a.held + data.size; let pieces := data :: a.pieces
  if held < a.need then .more { a with size, held, pieces } else
  let b := pieces.reverse.foldl (· ++ ·) (.emptyWithCapacity held)
  go b (b.size / 5 + 1) 0 { a with size } #[]

end Tsunagi.postgres
