module
public import Tsunagi.Data.ReadJson
public import Tsunagi.Data.Decimal
/-! What a Lean type is in JSON: how a value is written, how it is read again, and what it is in TypeScript. `tsu json` in `Tsunagi/Json.lean` makes all of it for a `structure`, and for an `inductive` whose values are only words. -/

@[expose] public section
namespace Tsunagi.json

/-- What a value is in TypeScript. -/
inductive Ty
  | word (name : String)
  /-- One of these texts. -/
  | oneOf (name : String) (all : List String)
  | option (ty : Ty)
  | list (ty : Ty)
  | object (name : String) (fields : List (String × Ty))

/-- Where in a value we are, the innermost first. It becomes a text only if something is wrong there. -/
inductive Step
  | name (s : String)
  | item (n : Nat)
def pathText (path : List Step) : String := path.reverse.foldl (init := "") fun done s => match s with
  | .name s => if done.isEmpty then s else s!"{done}.{s}"
  | .item n => s!"{done}[{n}]"
/-- `what`: such as "must be a text". What came is not repeated, as it may be secret or long. -/
def problem {α : Type} (path : List Step) (what : String) : Except (List String) α :=
  .error [s!"{if path.isEmpty then "the value" else pathText path} {what}"]

/-- How `α` stands in JSON. -/
class Shape (α : Type) where
  ty : Ty
  write : α → Value
  /-- All that is wrong, each with its place, such as `items[2].price must be a number`. -/
  read : List Step → Value → Except (List String) α
  /-- What it is if an object does not have it at all. `none`: then something is missing. -/
  absent : Option α := none
/-- What was written is read as the same again. -/
class Same (α : Type) [Shape α] : Prop where
  read_write : ∀ path (a : α), Shape.read path (Shape.write a) = .ok a
/-- It is never written as `null`. So with an `Option` around it one can see whether it is there. -/
class NotNull (α : Type) [Shape α] : Prop where
  not_null : ∀ a : α, Shape.write a ≠ .null

instance : Shape String := { ty := .word "string", write := .text, read := fun path j => match j with | .text s => .ok s | _ => problem path "must be a text" }
instance : Same String := ⟨fun _ _ => rfl⟩
instance : NotNull String := ⟨fun _ => nofun⟩
instance : Shape Bool := { ty := .word "boolean", write := .bool, read := fun path j => match j with | .bool b => .ok b | _ => problem path "must be true or false" }
instance : Same Bool := ⟨fun _ _ => rfl⟩
instance : NotNull Bool := ⟨fun _ => nofun⟩
instance : Shape Int := { ty := .word "number", write := .int, read := fun path j => match j with | .int n => .ok n | _ => problem path "must be a whole number" }
instance : Same Int := ⟨fun _ _ => rfl⟩
instance : NotNull Int := ⟨fun _ => nofun⟩
instance : Shape Nat where
  ty := .word "number"
  write n := .int n
  read path j := match j with | .int (.ofNat n) => .ok n | _ => problem path "must be a whole number, and not less than 0"
instance : Same Nat := ⟨fun _ _ => rfl⟩
instance : NotNull Nat := ⟨fun _ => nofun⟩
/-- As a text, since a browser would make a number of it that is only near. A number is read as well. -/
instance : Shape Decimal where
  ty := .word "string"
  write a := .text a.text
  read path j := match (match j with | .text s => Decimal.readAny s | j => j.asDecimal) with | some a => .ok a | none => problem path "must be a number, best as a text such as \"12.50\""
instance : Same Decimal := ⟨fun path a => by simp [Shape.read, Shape.write, Decimal.readAny_text]⟩
instance : NotNull Decimal := ⟨fun _ => nofun⟩
/-- Any JSON. It can be `null`, so better do not put an `Option` around it. -/
instance : Shape Value := { ty := .word "unknown", write := id, read := fun _ j => .ok j }
instance : Same Value := ⟨fun _ _ => rfl⟩

instance {α : Type} [Shape α] : Shape (Option α) where
  ty := .option (Shape.ty α)
  write a := .option (a.map Shape.write)
  read path j := match j with | .null => .ok none | j => (Shape.read path j).map some
  absent := some none
instance {α : Type} [Shape α] [Same α] [NotNull α] : Same (Option α) := ⟨fun path a => by
  cases a with
  | none => rfl
  | some a =>
    have full := NotNull.not_null a; have same := Same.read_write path a
    simp only [Shape.read, Shape.write, Option.map_some, Value.option]
    rw [same]; rfl⟩

/-- How many problems of one list are said. Whoever sends a long one would get a long answer else. -/
def mostProblems : Nat := 20
/-- `n`: the number of the next one. `done` and `bad` are backwards. -/
def readItems {α : Type} [Shape α] (path : List Step) (n : Nat) (done : List α) (bad : List String) : List Value → Except (List String) (List α)
  | [] => if bad.isEmpty then .ok done.reverse else .error bad.reverse
  | j :: l => match Shape.read (.item n :: path) j with
    | .ok a => readItems path (n + 1) (a :: done) bad l
    | .error e => if mostProblems ≤ bad.length then .error bad.reverse else readItems path (n + 1) done (e.reverse ++ bad) l
instance {α : Type} [Shape α] : Shape (List α) where
  ty := .list (Shape.ty α)
  write l := .list (l.map Shape.write)
  read path j := match j with | .list l => readItems path 0 [] [] l | _ => problem path "must be a list"
theorem readItems_write {α : Type} [Shape α] [Same α] (path : List Step) (l : List α) : ∀ n done, readItems path n done [] (l.map Shape.write) = .ok (done.reverse ++ l) := by
  induction l with
  | nil => intro n done; simp [readItems]
  | cons a l ih => intro n done; simp [readItems, Same.read_write, ih]
instance {α : Type} [Shape α] [Same α] : Same (List α) := ⟨fun path l => by simp [Shape.read, Shape.write, readItems_write]⟩
instance {α : Type} [Shape α] : NotNull (List α) := ⟨fun _ => nofun⟩

/-! ## Objects -/

/-- The member `name`, whatever else there is. -/
def member (α : Type) [Shape α] (path : List Step) (l : List (String × Value)) (name : String) : Except (List String) α := match l.lookup name with
  | some j => Shape.read (.name name :: path) j
  | none => match Shape.absent (α := α) with | some a => .ok a | none => problem (.name name :: path) "is missing"
/-- Both, or what is wrong with either. -/
def both {α β : Type} (f : Except (List String) (α → β)) (a : Except (List String) α) : Except (List String) β := match f, a with
  | .ok f, .ok a => .ok (f a)
  | .error e, .ok _ | .ok _, .error e => .error e
  | .error e, .error e' => .error (e ++ e')
theorem member_same {α : Type} [Shape α] [Same α] {path : List Step} {l : List (String × Value)} {name : String} {a : α} (h : l.lookup name = some (Shape.write a)) : member α path l name = .ok a := by
  simp [member, h, Same.read_write]

/-! ## TypeScript -/

/-- Whether it can stand in TypeScript without quotes. -/
def isPlainName (s : String) : Bool := match s.toList with
  | [] => false
  | c :: l => let begins (c : Char) := c.isAlpha || c == '_' || c == '$'; begins c && l.all fun c => begins c || c.isDigit
def nameText (s : String) : String := if isPlainName s then s else quoted s
/-- How one speaks of it, by its name if it has one. -/
def Ty.text : Ty → String
  | .word s | .oneOf s _ | .object s _ => s
  | .option t => s!"{t.text} | null"
  | .list t => match t with | .option _ => s!"({t.text})[]" | _ => s!"{t.text}[]"
/-- What its name stands for. -/
def Ty.meaning : Ty → Option (String × String)
  | .oneOf s all => some (s, " | ".intercalate (all.map quoted))
  | .object s fields => some (s, "{ " ++ "; ".intercalate (fields.map fun (n, t) => s!"{nameText n}: {t.text}") ++ " }")
  | _ => none
mutual
/-- All that have a name, those that are inside of others first. -/
def Ty.named : Ty → List (String × String)
  | .word _ => []
  | .oneOf s all => (Ty.oneOf s all).meaning.toList
  | .option t | .list t => t.named
  | .object s fields => namedIn fields ++ (Ty.object s fields).meaning.toList
def namedIn : List (String × Ty) → List (String × String)
  | [] => []
  | (_, t) :: l => t.named ++ namedIn l
end
/-- A file for TypeScript with these types and all that are in them, each once. It is an error if two different ones have the same name. -/
def typescript (all : List Ty) : Except String String := do
  let mut done : List (String × String) := []
  for (n, t) in all.flatMap Ty.named do match done.lookup n with
    | none => done := (n, t) :: done
    | some t' => if t != t' then throw s!"two types are called {n} in TypeScript. Give one of them another name: `tsu json .. as \"..\"`"
  return String.join (done.reverse.map fun (n, t) => s!"export type {n} = {t};\n")

end Tsunagi.json
