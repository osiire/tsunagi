module
public import TsunagiPostgres.Sql
public import Tsunagi.Data.ReadJson
/-! Arrays of PostgreSQL as lists, and `json` and `jsonb` as `json.Value`. How a list is written is in `Values.lean`. -/

@[expose] public section
namespace Tsunagi.postgres

/-- For a `json` or a `jsonb`. `.json .null` is the `null` of JSON, and `.null` is NULL. -/
def Value.json (j : Tsunagi.json.Value) : Value := .text j.line
instance : Param Tsunagi.json.Value := ⟨.json⟩
instance : Column Tsunagi.json.Value where read b := (textIn b).bind Tsunagi.json.read

/-- Where the element that begins at `i` ends: the next `,` or `}` that is neither in marks nor in an array within this one. -/
def elementEnd (b : ByteArray) (i : Nat) : Option Nat :=
  let rec go : Nat → Nat → Nat → Bool → Option Nat
    | 0, _, _, _ => none
    | fuel + 1, i, depth, inMarks =>
      if i ≥ b.size then none else
      let c := b[i]!
      if inMarks then (if c == 0x5c then go fuel (i + 2) depth true else go fuel (i + 1) depth (c != 0x22))
      else if c == 0x22 then go fuel (i + 1) depth true
      else if c == 0x7b then go fuel (i + 1) (depth + 1) false
      else if c == 0x7d then (if depth == 0 then some i else go fuel (i + 1) (depth - 1) false)
      else if c == 0x2c && depth == 0 then some i else go fuel (i + 1) depth false
  go (b.size + 1) i 0 false

/-- What stands between two marks, without the `\`. -/
def unmarked (b : ByteArray) : Option ByteArray :=
  let last := b.size - 1
  let rec go : Nat → Nat → ByteArray → Option ByteArray
    | 0, _, _ => none
    | fuel + 1, i, out =>
      if i == last then (if b[i]! == 0x22 then some out else none) else
      if i > last || b[i]! == 0x22 then none else
      if b[i]! == 0x5c then (if i + 1 < last then go fuel (i + 2) (out.push b[i + 1]!) else none) else go fuel (i + 1) (out.push b[i]!)
  if b.size < 2 then none else go b.size 1 (.emptyWithCapacity b.size)

/-- Something in an array. An array within an array is `nested`, and stays as it is written. -/
structure Element where
  nested : Bool := false
  value : Option ByteArray
def elementIn (b : ByteArray) : Option Element :=
  if b.isEmpty then none
  else if b[0]! == 0x22 then (unmarked b).map fun b => { value := some b }
  else if b[0]! == 0x7b then some { nested := true, value := some b }
  else if b.toList.any fun c => c == 0x22 || c == 0x5c || c == 0x7b then none
  -- The text `NULL` stands in marks.
  else some { value := if b == "NULL".toUTF8 then none else some b }

/-- `{1,NULL,"a b"}`. Before it can stand where it begins to count, `[0:2]=`, if that is not 1. That is not kept. -/
def elementsIn (b : ByteArray) : Option (Array Element) :=
  let rec go : Nat → Nat → Array Element → Option (Array Element)
    | 0, _, _ => none
    | fuel + 1, i, l => do
      let e ← elementEnd b i
      let l := l.push (← elementIn (b.extract i e))
      if b[e]! == 0x2c then go fuel (e + 1) l else if e + 1 == b.size then some l else none
  do
    let i ← if b.size > 0 && b[0]! == 0x5b then (b.findIdx? (· == 0x3d) 0).map (· + 1) else some 0
    if i + 2 > b.size || b[i]! != 0x7b then none
    else if b[i + 1]! == 0x7d then (if i + 2 == b.size then some #[] else none)
    else go b.size (i + 1) #[]

/-- An array with NULL in it is a `List (Option _)`, and one with two dimensions a `List (List _)`. -/
instance {α} [Column α] : Column (Array α) where
  read b := b.bind fun b => do (← elementsIn b).mapM fun e => if e.nested == Column.nested α then Column.read e.value else none
  nested := true
instance {α} [Column α] : Column (List α) where
  read b := (Column.read b : Option (Array α)).map (·.toList)
  nested := true

end Tsunagi.postgres
