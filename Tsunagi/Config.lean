module
public import Tsunagi.Syntax
public import Tsunagi.Data.Decimal
public meta import Tsunagi.Syntax
public meta import Lean.Elab.Command
public meta import Lean.Structure
public meta import Lean.DocString
public meta import Lean.DocString.Extension
/-! The settings of a program, as a `structure` of its own: `tsu config settings of Config file ".shop.conf" environment "SHOP"` makes a part `settings.load`, which gives a `Config` or says all that is wrong. A setting is taken from the environment, then from the file, then it is
what the `structure` says it is without either. If it says nothing, the setting is needed.

What is wrong is said with its line, but a `Secret` is never in it, and no line of the log can show one. -/

@[expose] public section
namespace Tsunagi

/-! ## Values that settings often are -/

/-- What nobody should see: there is no `Shown`, `Repr` or `ToString` for it, so neither a log nor a text takes it by mistake. `reveal` is the way out. -/
structure Secret where
  reveal : String

/-- From 1 to 65535. A number as it stands is one, `port : Port := 8080`, if it fits. -/
structure Port where
  number : Nat
  fits : 0 < number ∧ number < 65536
  deriving DecidableEq, Repr
def Port.of? (n : Nat) : Option Port := if h : 0 < n ∧ n < 65536 then some ⟨n, h⟩ else none
/-- For Lean to calculate `a` while it looks for an instance. -/
class Port.Same (a b : Bool) : Prop where
  same : a = b
instance {a : Bool} : Port.Same a a := ⟨rfl⟩
instance {n : Nat} [a : Port.Same (Nat.ble 1 n) true] [b : Port.Same (Nat.ble n 65535) true] : OfNat Port n :=
  ⟨⟨n, by have := a.same; have := b.same; simp only [Nat.ble_eq] at *; omega⟩⟩

/-- How long. In a file it has its unit: `500ms`, `10s`, `5m`, `2h` or `1d`. -/
structure Duration where
  milliseconds : Nat
  deriving DecidableEq, Repr
namespace Duration
def seconds (n : Nat) : Duration := ⟨n * 1000⟩
def minutes (n : Nat) : Duration := ⟨n * 60000⟩
def hours (n : Nat) : Duration := ⟨n * 3600000⟩
def days (n : Nat) : Duration := ⟨n * 86400000⟩
/-- For `after seconds=`. What is not whole becomes one more, so that a short time does not become none. -/
def wholeSeconds (d : Duration) : Nat := (d.milliseconds + 999) / 1000
end Duration

/-- How many bytes. In a file it has its unit: `100B`, `64kB`, `16MB`, `2GB`, or `KiB`, `MiB`, `GiB`, which are 1024 of the next smaller one. -/
structure Size where
  bytes : Nat
  deriving DecidableEq, Repr
def Size.mega (n : Nat) : Size := ⟨n * 1000000⟩

namespace config

/-! ## How a value is read -/

/-- What can be a setting. `read` gets a text without spaces around it, which is not empty, and says why it does not fit. **What it says can be seen in a log.** `write` is for the sample: what `read` would take, or `none` if nobody should see it. -/
class Setting (α : Type) where
  read : String → Except String α
  write : α → Option String

/-- For a type with a few values, such as `config.oneOf [("text", .text), ("json", .json)]`. -/
@[instance_reducible] def oneOf {α : Type} [DecidableEq α] (all : List (String × α)) : Setting α where
  read s := match all.lookup s with
    | some a => .ok a
    | none => .error s!"there is no '{s}' here. There are {", ".intercalate (all.map (·.1))}"
  write a := (all.find? (·.2 == a)).map (·.1)

/-- Only digits: `toNat?` would take `1_000` too. -/
def natOf (s : String) : Option Nat := if !s.isEmpty && s.all Char.isDigit then s.toNat? else none
/-- A number and right behind it, or after spaces, one of these units. -/
def withUnit (what : String) (units : List (String × Nat)) (s : String) : Except String Nat :=
  let number := (s.takeWhile Char.isDigit).toString
  let unit := (s.drop number.length).trimAscii.toString
  match natOf number, units.lookup unit with
  | some n, some size => .ok (n * size)
  | some _, none => .error s!"'{s}' needs a unit behind the number: {", ".intercalate (units.map (·.1))}"
  | none, _ => .error s!"'{s}' is not {what}"
/-- With the largest unit that leaves a whole number. -/
def inUnit (units : List (String × Nat)) (n : Nat) : Option String :=
  let fits := units.filter fun (_, size) => n % size == 0
  (fits.foldl (init := none) fun (best : Option (String × Nat)) one => match best with
    | some b => if one.2 > b.2 then some one else best
    | none => some one).map fun (unit, size) => s!"{n / size}{unit}"
def times : List (String × Nat) := [("ms", 1), ("s", 1000), ("m", 60000), ("h", 3600000), ("d", 86400000)]
def sizes : List (String × Nat) := [("B", 1), ("kB", 1000), ("MB", 1000000), ("GB", 1000000000), ("KiB", 1024), ("MiB", 1048576), ("GiB", 1073741824)]

instance : Setting String := ⟨.ok, some⟩
instance : Setting Secret := ⟨fun s => .ok ⟨s⟩, fun _ => none⟩
instance : Setting Nat := ⟨fun s => match natOf s with | some n => .ok n | none => .error s!"'{s}' is not a number", fun n => some (toString n)⟩
instance : Setting Int where
  read s := match if s.startsWith "-" then (natOf (s.drop 1).toString).map (-Int.ofNat ·) else (natOf s).map .ofNat with
    | some n => .ok n
    | none => .error s!"'{s}' is not a whole number"
  write n := some (toString n)
instance : Setting Decimal := ⟨fun s => match Decimal.read s with | some n => .ok n | none => .error s!"'{s}' is not a number", fun n => some n.text⟩
instance : Setting Bool := oneOf [("true", true), ("false", false)]
instance : Setting Port := ⟨fun s => match (natOf s).bind Port.of? with | some p => .ok p | none => .error s!"'{s}' is not a port, which is from 1 to 65535", fun p => some (toString p.number)⟩
instance : Setting Address := ⟨fun s => match Address.read s with | some a => .ok a | none => .error s!"'{s}' is not an address such as 127.0.0.1:80 or [::1]:80", fun a => some a.text⟩
instance : Setting Duration := ⟨fun s => (withUnit "a time such as 10s" times s).map .mk, fun d => inUnit times d.milliseconds⟩
instance : Setting Size := ⟨fun s => (withUnit "a size such as 16MB" sizes s).map .mk, fun d => inUnit sizes d.bytes⟩
/-- With `,` between them. So none of them can have a `,` in it. -/
instance {α : Type} [Setting α] : Setting (List α) where
  read s := (s.splitOn ",").mapM fun one => let one := one.trimAscii.toString; if one.isEmpty then .error "there is nothing between two `,`" else Setting.read one
  write l := (l.mapM Setting.write).map (", ".intercalate ·)
/-- For what may be missing: `proxy : Option Address := none`. -/
instance {α : Type} [Setting α] : Setting (Option α) := ⟨fun s => (Setting.read s).map some, fun a => a.bind Setting.write⟩

/-! ## What was found, and what is made of it -/

/-- A setting as it was written. `where_` is a line of the file or a name in the environment. -/
structure Given where
  name : String
  value : String
  where_ : String
structure Found where
  /-- By the names in the file. -/
  file : List Given := []
  /-- By the names in the environment. -/
  environment : List Given := []
  problems : List String := []

/-- One line of the file. What does not look like a setting is not repeated in the problem: it may be half of a secret. -/
def Found.line (f : Found) (where_ line : String) : Found :=
  let line := line.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then f else
  match line.splitOn "=" with
  | name :: first :: rest =>
    let name := name.trimAscii.toString
    if name.isEmpty || name.any (fun c => c.isWhitespace || c == '+' || c == '/') then { f with problems := f.problems ++ [s!"{where_}: this is not like `name = value`"] } else
    match f.file.find? (·.name == name) with
    | some before => { f with problems := f.problems ++ [s!"{where_}: '{name}' is there already, in {before.where_}"] }
    | none => { f with file := f.file ++ [⟨name, ("=".intercalate (first :: rest)).trimAscii.toString, where_⟩] }
  | _ => { f with problems := f.problems ++ [s!"{where_}: this is not like `name = value`"] }
def Found.read (f : Found) (file : String) (data : ByteArray) : Found := match String.fromUTF8? data with
  | some text => ((text.splitOn "\n").zipIdx 1).foldl (init := f) fun f (line, i) => f.line s!"{file} line {i}" line
  | none => { f with problems := f.problems ++ [s!"{file} is not UTF-8"] }

/-- How many letters must be changed, put in or left out to make the one of the other. -/
def distance (a b : String) : Nat :=
  let first := List.range (b.length + 1)
  let last := a.toList.foldl (init := first) fun row x =>
    let start := row.headD 0 + 1
    (b.toList.zip (row.zip (row.drop 1))).foldl (init := ([start], start)) (fun (done, left) (y, across, up) =>
      let here := min (min (left + 1) (up + 1)) (if x == y then across else across + 1)
      (here :: done, here)) |>.1.reverse
  last.getLastD 0
/-- What to say of a name that no setting has. -/
def strange (names : List String) (name : String) : String :=
  match names.filter fun n => distance n name ≤ 2 || n.endsWith ("." ++ name) with
  | [] => s!"there is no setting '{name}'. There are {", ".intercalate names}"
  | near => s!"there is no setting '{name}'. Is it {" or ".intercalate (near.map fun n => s!"'{n}'")}?"

/-- What a setting is if nobody has said it. -/
inductive Fallback (α : Type)
  /-- Somebody must say it. -/
  | needed
  | known (value : α)
  /-- It hangs on another one that is wrong. That one is a problem already, and this one is not. -/
  | unknown
def Fallback.of {α : Type} : Option α → Fallback α | some a => .known a | none => .unknown
def Fallback.map {α β : Type} (f : α → β) : Fallback α → Fallback β | .needed => .needed | .known a => .known (f a) | .unknown => .unknown
/-- What the outer `structure` says counts before what the inner one does. -/
def Fallback.or {α : Type} : Fallback α → Fallback α → Fallback α | .needed, b => b | a, _ => a

structure Reading where
  file : String
  found : Found
  problems : List String := []
  /-- Backwards. -/
  sample : List String := []
abbrev Reader (α : Type) := StateM Reading (Option α)

/-- One setting. `none` if there is a problem, which is noted, so that the others are looked at too. -/
def item {α : Type} [Setting α] (name inEnvironment about : String) (fallback : Fallback α) : StateM Reading (Option α) := do
  let r ← get
  let bad (why : String) : StateM Reading (Option α) := do modify fun r => { r with problems := r.problems ++ [why] }; return none
  let comment := if about.isEmpty then [] else (about.splitOn "\n").map fun l => ("# " ++ l.trimAscii.toString).trimAsciiEnd.toString
  let line := match fallback with
    | .needed => s!"{name} ="
    | .known a => match Setting.write a with | some s => s!"#{name} = {s}".trimAsciiEnd.toString | none => s!"#{name} ="
    | .unknown => s!"#{name} ="
  set { r with sample := line :: comment.reverse ++ (if comment.isEmpty then [] else [""]) ++ r.sample }
  match (r.found.environment.find? (·.name == inEnvironment)).or (r.found.file.find? (·.name == name)) with
  | some g =>
    let named := if g.name == name then s!"{g.where_}: '{name}'" else g.where_
    if g.value.isEmpty then bad s!"{named} has no value" else
    match Setting.read g.value with
    | .ok a => return some a
    | .error why => bad s!"{named}: {why}"
  | none => match fallback with
    | .known a => return some a
    | .unknown => return none
    | .needed => bad s!"'{name}' is missing. Write it into {r.file}, or set {inEnvironment}"

/-- All problems in one text, or the settings. `check` is only asked if all else is right. -/
def finish {α : Type} (reader : Reader α) (names : List String) (check : α → List String) (file : String) (found : Found) : Except String α :=
  let (a, r) := reader.run { file, found }
  let unknown := (found.file.filter fun g => !names.contains g.name).map fun g => s!"{g.where_}: {strange names g.name}"
  match a, found.problems ++ unknown ++ r.problems with
  | some a, [] => match check a with
    | [] => .ok a
    | l => .error ("; ".intercalate l)
  | _, l => .error ("; ".intercalate l)
/-- A file with all settings: what is needed has no value yet, and all else is a comment with what holds without it. -/
def sampleOf {α : Type} (reader : Reader α) (file : String) : String :=
  "\n".intercalate ((reader.run { file, found := {} }).2.sample.reverse.dropWhile (·.isEmpty)) ++ "\n"

tsu function nothing -> ok (found : Found) := ok {}
tsu function next (names : texts) -> some (name : text, names : texts) | over := match names with | name :: names => some name names | [] => over
tsu function note (found : Found, name : text, text : text) -> ok (found : Found) :=
  ok { found with environment := ⟨name, text.trimAscii.toString, name⟩ :: found.environment }
/-- what the environment says of these names -/
tsu part ask (names : texts) -> ok (found : Found)
  nothing
  repeat
    next
      | over => return ok
    environment
      | missing => continue
    note
tsu function readIn (found : Found, file : text, data : bytes) -> ok (found : Found) := ok (found.read file data)
tsu function cannotRead (file : text, why : reason) -> ok (why : text) := ok s!"{file} cannot be read: {why.text}"
tsu function nameOf (name : ownFile) -> ok (file : text) := ok name.1
/-- looks into the environment, and into a file of the program's own. No file is no mistake -/
tsu part gather (name : ownFile, names : texts) -> ok (file : text, found : Found) | bad (why : text)
  nameOf
  ask
  loadFile name=name
    | missing => return ok
    | err => cannotRead; return bad
  readIn
  return ok
tsu function noFile (file : text) -> ok (why : text) := ok s!"there is no {file}"
/-- the same with a file anywhere. It was named on purpose, so it must be there -/
tsu part gatherFrom (path : place, names : texts) -> ok (file : text, found : Found) | bad (why : text)
  placeText path=path text=file
  ask
  loadFile path=path
    | missing => noFile; return bad
    | err => cannotRead; return bad
  readIn
  return ok

end config
end Tsunagi

/-! ## The command -/

public meta section
namespace Tsunagi.config
open Lean Elab Command Meta

/-- `mostAnswers` in `database` is `SHOP_DATABASE_MOST_ANSWERS`. -/
def inEnvironment (begin_ : String) (path : List String) : String :=
  "_".intercalate (begin_ :: path.map fun s => s.foldl (init := "") fun done c => if c.isUpper && !done.isEmpty then (done.push '_').push c else done.push c.toUpper)

/-- What the function that Lean makes for `most := 10` gives, with the fields before it. Written out, since Lean does not compile the ones for fields that another `structure` has given. -/
syntax (name := withoutSaying) "config_default% " ident (ppSpace term:max)* : term
@[term_elab withoutSaying] def elabWithoutSaying : Term.TermElab := fun stx _ => do
  let `(config_default% $f:ident $xs:term*) := stx | throwUnsupportedSyntax
  let fn := mkConst (← realizeGlobalConstNoOverload f)
  let xs ← xs.mapM fun x => Term.elabTerm x none
  Term.synthesizeSyntheticMVarsNoPostponing
  return ((← unfoldDefinition? fn).getD fn).beta (← xs.mapM instantiateMVars)

unsafe def asDocUnsafe (e : EnvExtensionEntry) : Name × String := unsafeCast e
@[implemented_by asDocUnsafe] opaque asDoc (e : EnvExtensionEntry) : Name × String
/-- What stands above a field. Of files that are imported, `lake build` does not load it, though an editor does, so we look at what Lean wrote about the file. -/
def aboutOf (env : Environment) (name : Name) : IO String := do
  if let some s ← findDocString? env name then return s
  let some i := env.getModuleIdxFor? name | return ""
  let file ← findOLean env.header.moduleNames[i]!
  let parts := #[file, file.addExtension "server"]
  for p in parts do unless ← p.pathExists do return ""
  for (d, _) in ← readModuleDataParts parts do
    for (n, l) in d.entries do
      if n == docStringExt.name then if let some e := l.find? fun e => (asDoc e).1 == name then return (asDoc e).2
  return ""

structure Leaf where
  name : String
  inEnvironment : String

/-- Makes the reader of one `structure`, and of those in it. `outer` has what the one around it says of this one. -/
partial def readerOf (ref : Syntax) (begin_ : String) (path : List String) (around : List Name) (type : Name) (outer : Term) : StateRefT (Array Leaf) TermElabM Term := do
  let env ← getEnv
  let fields := getStructureFieldsFlattened env type (includeSubobjectFields := false)
  let mut steps : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
  -- What was read, which may be nothing, and what is in it.
  let whole := mkIdent `whole
  let read (f : Name) := mkIdent (.mkSimple s!"read_{f}")
  let value (f : Name) := mkIdent (.mkSimple s!"value_{f}")
  for f in fields do
    let path := path ++ [f.toString (escape := false)]
    let name := ".".intercalate path
    let from_ := (findField? env type f).getD type
    let some info := getFieldInfo? env from_ f | throwErrorAt ref "'{name}' cannot be read"
    let fieldType ← instantiateForall (← inferType (mkConst info.projFn)) #[← mkFreshExprMVar (mkConst from_)]
    -- What it is without anybody saying it. That can hang on the fields before it.
    let own ← match getEffectiveDefaultFnForField? env type f with
      | none => `(Tsunagi.config.Fallback.needed)
      | some fn => do
        let on ← forallTelescope (← inferType (mkConst fn)) fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
        let mut made ← `(some (config_default% $(mkIdent fn) $(on.map fun n => (⟨value n⟩ : Term))*))
        for n in on.reverse do made ← `(Option.bind $(read n) fun $(value n) => $made)
        `(Tsunagi.config.Fallback.of $made)
    let fallback ← `(Tsunagi.config.Fallback.or (Tsunagi.config.Fallback.map (fun ($whole : $(mkIdent (`_root_ ++ type))) => $(mkIdent (whole.getId ++ f))) $outer) $own)
    let isLeaf ← try pure (← synthInstance? (← mkAppM ``Setting #[fieldType])).isSome catch _ => pure false
    let step ← if isLeaf then do
        let about := (← aboutOf env info.projFn).trimAscii.toString
        let there := inEnvironment begin_ path
        if let some l := (← get).find? (·.inEnvironment == there) then throwErrorAt ref "'{l.name}' and '{name}' would both be {there} in the environment. Take another name for one of them"
        modify (·.push ⟨name, there⟩)
        `(Tsunagi.config.item $(quote name) $(quote there) $(quote about) $fallback)
      else match (← whnfR fieldType) with
        | .const inner _ =>
          if around.contains inner then throwErrorAt ref "'{name}' is a {inner} inside of another one"
          if isStructure env inner then readerOf ref begin_ path (inner :: around) inner fallback
          else throwErrorAt ref "'{name}' is a {inner}, and nothing says how to read one. Make an instance of `config.Setting {inner}`, for example with `config.oneOf`"
        | t => throwErrorAt ref "'{name}' is {t}, and nothing says how to read it. Make an instance of `config.Setting`"
    steps := steps.push (← `(Parser.Term.doSeqItem| let $(read f) ← $step:term))
  let values : Array Term := fields.map fun f => ⟨value f⟩
  let names : Array Ident := fields.map mkIdent
  let mut made ← `(some ({ $[$names:ident := $values],* } : $(mkIdent (`_root_ ++ type))))
  for f in fields.reverse do made ← `(Option.bind $(read f) fun $(value f) => $made)
  steps := steps.push (← `(Parser.Term.doSeqItem| return $made))
  `((do $[$steps]* : StateM Tsunagi.config.Reading (Option $(mkIdent (`_root_ ++ type)))))

/-- `tsu config settings of Config file ".shop.conf" environment "SHOP"` makes the parts `settings.load` and `settings.loadFrom`, and the function `settings.sample`. `check f` at the end asks `f : Config → List String` what is wrong with all of it together. -/
syntax (name := tsuConfig) (docComment)? "tsu " &"config " ident &" of " ident &" file " str &" environment " str (&" check " term:max)? : command

@[command_elab tsuConfig] def elabConfig : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu config $x:ident of $t:ident file $file:str environment $begin_:str $[check $check:term]?) := stx | throwUnsupportedSyntax
  let b := begin_.getString
  unless !b.isEmpty && b.all (fun c => c.isUpper || c.isDigit || c == '_') && !(b.toList.headD '0').isDigit do throwErrorAt begin_ "the names in the environment begin with this, so take capital letters, such as \"SHOP\""
  unless Core.isOwnFile file.getString do throwErrorAt file "a file of the program's own has a name such as \".shop.conf\": it begins with a dot, and has no `/`. For one at another place there is `{x.getId}.loadFrom`"
  let type ← liftCoreM (realizeGlobalConstNoOverloadWithInfo t)
  let env ← getEnv
  unless isStructure env type do throwErrorAt t "'{t.getId}' is no `structure`"
  unless (env.find? type).any (·.type.isSort) do throwErrorAt t "'{t.getId}' needs something to be a type, and a `structure` with settings must not"
  let (reader, leaves) ← liftTermElabM ((readerOf t b [] [type] type (← `(Tsunagi.config.Fallback.needed))).run #[])
  if leaves.isEmpty then throwErrorAt t "there is no setting in '{t.getId}'"
  let named (s : Name) := mkIdentFrom x (x.getId ++ s)
  let check ← match check with | some c => pure c | none => `(fun _ => [])
  let v (n : Name) := mkIdent n
  elabCommand (← `(def $(named `reader) : Tsunagi.config.Reader $t := $reader))
  elabCommand (← `(def $(named `names) : List String := $(quote (leaves.toList.map (·.name)))))
  let there : Term := quote (leaves.toList.map (·.inEnvironment))
  elabCommand (← `(tsu function $(named `asked):ident -> $(v `ok):ident ($(v `names):ident : $(v `texts):ident) := $(v `ok) $there))
  elabCommand (← `(tsu function $(named `read):ident ($(v `file):ident : $(v `text):ident, $(v `found):ident : $(v `Tsunagi.config.Found):ident) -> $(v `ok):ident ($(v `config):ident : $t:ident) | $(v `bad):ident ($(v `why):ident : $(v `text):ident) :=
    match Tsunagi.config.finish $(named `reader) $(named `names) $check $(v `file) $(v `found) with
    | .ok a => $(v `ok) a
    | .error why => $(v `bad) why))
  -- The file is named like this by `loadFrom` too, which has another one: a sample is for either.
  elabCommand (← `(/-- a file with all settings, to begin with -/
    tsu function $(named `sample):ident -> $(v `ok):ident ($(v `text):ident : $(v `text):ident) := $(v `ok) (Tsunagi.config.sampleOf $(named `reader) $file)))
  elabCommand (← `(/-- the settings, from the environment and the file. `bad`: something is wrong or missing, and `why` has all of it -/
    tsu part $(named `load):ident -> $(v `ok):ident ($(v `config):ident : $t:ident) | $(v `bad):ident ($(v `why):ident : $(v `text):ident)
      $(named `asked):ident
      $(v `Tsunagi.config.gather):ident $(v `name):ident = $file:str
        | $(v `bad):ident => return $(v `bad):ident
      $(named `read):ident
        | $(v `bad):ident => return $(v `bad):ident
      return $(v `ok):ident))
  elabCommand (← `(/-- the same with a file at another place, such as `/etc/shop.conf`, which must be there -/
    tsu part $(named `loadFrom):ident ($(v `path):ident : $(v `place):ident) -> $(v `ok):ident ($(v `config):ident : $t:ident) | $(v `bad):ident ($(v `why):ident : $(v `text):ident)
      $(named `asked):ident
      $(v `Tsunagi.config.gatherFrom):ident
        | $(v `bad):ident => return $(v `bad):ident
      $(named `read):ident
        | $(v `bad):ident => return $(v `bad):ident
      return $(v `ok):ident))

end Tsunagi.config
