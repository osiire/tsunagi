module
public import TsunagiPostgres.Values
/-! The text of a question together with its values. It is written as `sql!"select name from guest where id = {id}"`. What stands in `{}` is a value: it goes to the
server beside the text, as `$1`, and is never read as SQL. A `String` that was put together while the program runs is no `Sql`, so it cannot be asked by mistake. -/

@[expose] public section
namespace Tsunagi.postgres

/-- A question, or a part of one. Better write it with `sql!`. -/
inductive Sql
  /-- **Takes the text as it is.** If anything of it comes from outside, whoever sent it can do all that the program may do in the database. -/
  | unchecked (text : String)
  | value (v : Value)
  | append (a b : Sql)
namespace Sql
instance : Append Sql := ⟨append⟩
instance : Inhabited Sql := ⟨unchecked ""⟩

/-- What could go on with a name or a number that stands before it. -/
def joins (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c.toNat > 127
structure Written where
  text : String := ""
  /-- How many values there are up to here. -/
  count : Nat := 0
  /-- Whether the last thing was a value. Then a digit must not come right after it. -/
  open_ : Bool := false
def write : Sql → Written → Written
  | unchecked s, w => if s.isEmpty then w else { w with text := w.text ++ (if w.open_ && joins s.front then " " else "") ++ s, open_ := false }
  | value _, w => { text := w.text ++ (if !w.text.isEmpty && joins w.text.back then " $" else "$") ++ toString (w.count + 1), count := w.count + 1, open_ := true }
  | append a b, w => b.write (a.write w)
/-- What the server gets as the text, with `$1`, `$2` and so on for the values. -/
def text (s : Sql) : String := (s.write {}).text
def valuesBefore : Sql → Values → Values
  | unchecked _, l => l
  | value v, l => v :: l
  | append a b, l => a.valuesBefore (b.valuesBefore l)
/-- What `$1`, `$2` and so on stand for. -/
def values (s : Sql) : Values := s.valuesBefore []

/-- Other values in the same places. -/
def with_ (f : Value → Value) : Sql → Sql
  | unchecked s => unchecked s
  | value v => value (f v)
  | append a b => append (a.with_ f) (b.with_ f)
theorem write_with (f : Value → Value) (s : Sql) : ∀ w, (s.with_ f).write w = s.write w := by
  induction s with
  | unchecked | value => intro; rfl
  | append a b ha hb => intro w; simp only [with_, write, ha, hb]
/-- **Whatever the values are, the text is the same.** So nothing in them can become a part of it. -/
theorem text_with (f : Value → Value) (s : Sql) : (s.with_ f).text = s.text := by simp only [text, write_with]
theorem values_before (s : Sql) : ∀ l, s.valuesBefore l = s.values ++ l := by
  induction s with
  | unchecked | value => intro; rfl
  | append a b ha hb => intro l; simp only [values, valuesBefore] at *; rw [ha, hb, ha (b.valuesBefore []), hb []]; simp
/-- There is a value for each `$`, and none is left over. -/
theorem count_values (s : Sql) : ∀ w, (s.write w).count = w.count + s.values.length := by
  induction s with
  | unchecked s => intro w; simp only [write, values, valuesBefore]; split <;> rfl
  | value => intro; rfl
  | append a b ha hb => intro w; simp only [write, hb, ha, values, valuesBefore, values_before a (b.valuesBefore []), List.length_append]; omega

/-- All of them, with `between` between them: `Sql.join sql!" and " conditions`. -/
def join (between : Sql) : List Sql → Sql
  | [] => unchecked ""
  | [s] => s
  | s :: rest => rest.foldl (fun a b => a ++ between ++ b) s
end Sql

/-- What can be a value: it stands in `{}`. -/
class Param (α : Type) where
  value : α → Value
instance : Param Value := ⟨id⟩
instance : Param String := ⟨.text⟩
instance : Param Nat := ⟨.nat⟩
instance : Param Int := ⟨.int⟩
instance : Param Bool := ⟨.bool⟩
instance : Param ByteArray := ⟨.bytes⟩
/-- `none` is NULL. -/
instance {α} [Param α] : Param (Option α) := ⟨fun | some a => Param.value a | none => .null⟩
instance {α} [Param α] : Param (List α) := ⟨fun l => .list (l.map Param.value)⟩
instance {α} [Param α] : Param (Array α) := ⟨fun l => .list (l.toList.map Param.value)⟩
/-- What can stand in `{}`: a value, or another `Sql`, which becomes a part of the text with its own values. -/
class Part (α : Type) where
  sql : α → Sql
instance {α} [Param α] : Part α := ⟨fun a => .value (Param.value a)⟩
instance : Part Sql := ⟨id⟩

/-- The name of a table or a column, for one that is known only when the program runs: `sql!"select * from guest order by {column}"`. It is taken as it stands, so `Guest` is not
`guest`, and nothing in it is read as SQL. `none`: it is empty, has a zero, or more than 63 bytes, of which PostgreSQL would drop the end and take another name. -/
def quoted (name : String) : Option Sql :=
  if name.isEmpty || name.utf8ByteSize > 63 || name.contains '\x00' then none else some (.unchecked (marked name))

/-! ## `sql!`, and what is wrong in it -/

/-- Where one is in the text. -/
meta inductive Inside
  | nothing
  /-- `escapes`: in `E'..'`, a `\` takes the next one with it. -/
  | marks (mark : Char) (escapes : Bool)
  | line
  | comment (depth : Nat)
  | dollars (tag : List Char)
meta def nameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat > 127
/-- Goes through a piece of the text. `before`: the two signs before it, the last one first. -/
meta partial def goThrough (at_ : Inside) (before : List Char) (l : List Char) : Except String Inside :=
  let next (at_ : Inside) (taken rest : List Char) := goThrough at_ ((taken.reverse ++ before).take 2) rest
  match at_, l with
  | at_, [] => .ok at_
  | .marks m true, '\\' :: c :: rest => next (.marks m true) ['\\', c] rest
  | .marks m _, c :: rest =>
    if c != m then next at_ [c] rest else match rest with
    | c' :: rest' => if c' == m then next at_ [c, c'] rest' else next .nothing [c] rest
    | [] => .ok .nothing
  | .line, c :: rest => next (if c == '\n' then .nothing else .line) [c] rest
  | .comment n, '/' :: '*' :: rest => next (.comment (n + 1)) ['/', '*'] rest
  | .comment n, '*' :: '/' :: rest => next (if n ≤ 1 then .nothing else .comment (n - 1)) ['*', '/'] rest
  | .comment n, c :: rest => next (.comment n) [c] rest
  | .dollars tag, c :: rest => if tag.isPrefixOf l then next .nothing tag (l.drop tag.length) else next at_ [c] rest
  | .nothing, '-' :: '-' :: rest => next .line ['-', '-'] rest
  | .nothing, '/' :: '*' :: rest => next (.comment 1) ['/', '*'] rest
  | .nothing, '\'' :: rest =>
    let escapes := match before with | [c] => c == 'e' || c == 'E' | c :: b :: _ => (c == 'e' || c == 'E') && !nameChar b && b != '$' | [] => false
    next (.marks '\'' escapes) ['\''] rest
  | .nothing, '"' :: rest => next (.marks '"' false) ['"'] rest
  | .nothing, '$' :: rest =>
    if before.head?.any fun c => nameChar c || c == '$' then next at_ ['$'] rest else
    if rest.head?.any Char.isDigit then .error "there are no `$1` here: write the value itself, such as `{name}`" else
    let tag := rest.takeWhile nameChar
    match rest.drop tag.length with
    | '$' :: rest => next (.dollars ('$' :: tag ++ ['$'])) ('$' :: tag ++ ['$']) rest
    | _ => next at_ ['$'] rest
  | .nothing, c :: rest => next .nothing [c] rest

end Tsunagi.postgres
namespace Tsunagi
/-- A question to the database: `sql!"select name from guest where id = {id}"`. What stands in `{}` is a value of Lean, and goes to the server beside the text, so nobody can write SQL with it. It
can be another `Sql` too, which becomes a part of this one. For a `{` in the text write `\{`. -/
scoped syntax:max (name := sqlText) "sql!" interpolatedStr(term) : term
end Tsunagi
namespace Tsunagi.postgres
macro_rules
  | `(sql! $s:interpolatedStr) => do
    let mut out ← `(Sql.unchecked "")
    let mut at_ := Inside.nothing
    let mut before : List Char := []
    let mut first := true
    for piece in s.raw.getArgs do
      let one ← match piece.isInterpolatedStrLit? with
        | some text =>
          match goThrough at_ before text.toList with
          | .error why => Lean.Macro.throwErrorAt piece why
          | .ok now => at_ := now; before := text.toList.reverse.take 2
          if text.isEmpty then continue
          `(Sql.unchecked $(Lean.quote text))
        | none =>
          match at_ with
          | .nothing => pure ()
          | .marks .. | .dollars _ => Lean.Macro.throwErrorAt piece "this stands between quotation marks, and there it would be only text. A value needs none: write `= {name}` and not `= '{name}'`"
          | _ => Lean.Macro.throwErrorAt piece "this stands in a comment"
          before := []
          `(Part.sql $(⟨piece⟩))
      out ← if first then pure one else `(Sql.append $out $one)
      first := false
    match at_ with
    | .nothing => return out
    | .marks m _ => Lean.Macro.throwErrorAt s s!"a {m} is not closed"
    | .dollars tag => Lean.Macro.throwErrorAt s s!"a {String.ofList tag} is not closed"
    | _ => Lean.Macro.throwErrorAt s "it ends in a comment, and what is put behind it would be a part of that"

end Tsunagi.postgres
