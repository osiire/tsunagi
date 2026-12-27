module
public import Tsunagi.Data.Protobuf
/-! Makes a Lean file of a `.proto` file. What `protoc` says of it is a message too, so it is read with the same `Tsunagi.proto` that the files use which come out. -/

@[expose] public section
namespace Tsunagi.plugin
open proto

/-! ## What `protoc` says (`descriptor.proto` and `plugin.proto`), as far as we need it -/

structure Field where
  name : String := ""
  number : Nat := 0
  many : Bool := false
  required : Bool := false
  type : Nat := 0
  typeName : String := ""
  oneof : Option Nat := none
  packed : Option Bool := none
  /-- `optional`: whether it is there can be seen. -/
  optional : Bool := false
structure EnumValue where
  name : String := ""
  number : Int32 := 0
structure Enum where
  name : String := ""
  values : Array EnumValue := #[]
/-- Without what is inside of it, which stands besides it with a longer name. -/
structure Msg where
  name : String := ""
  fields : Array Field := #[]
  oneofs : Array String := #[]
  isEntry : Bool := false
structure Method where
  name : String := ""
  input : String := ""
  output : String := ""
  clientStreams : Bool := false
  serverStreams : Bool := false
structure Service where
  name : String := ""
  methods : Array Method := #[]
structure File where
  name : String := ""
  package : String := ""
  needs : Array String := #[]
  messages : Array Msg := #[]
  enums : Array Enum := #[]
  services : Array Service := #[]
  syntax_ : String := ""
structure Asked where
  names : Array String := #[]
  files : Array File := #[]

def nat (r : Raw) : Nat := match r with | .varint n => n.toNat | _ => 0
def text (r : Raw) : String := match r with | .bytes b => (String.fromUTF8? b).getD "" | _ => ""
def inside {α : Type} (r : Raw) (start : α) (step : α → Nat → Raw → α) : Option α := match r with | .bytes b => fold b start fun a n r => some (step a n r) | _ => none
def readField (r : Raw) : Option Field := inside r {} fun f n r => match n with
  | 1 => { f with name := text r } | 3 => { f with number := nat r } | 4 => { f with many := nat r == 3, required := nat r == 2 } | 5 => { f with type := nat r } | 6 => { f with typeName := text r }
  | 9 => { f with oneof := some (nat r) } | 17 => { f with optional := nat r == 1 }
  | 8 => { f with packed := (inside r f.packed fun p n r => if n == 2 then some (nat r == 1) else p).getD none } | _ => f
def readEnum (before : String) (r : Raw) : Option Enum := (inside r ({} : Enum) fun e n r => match n with
  | 1 => { e with name := before ++ text r }
  | 2 => { e with values := e.values.push ((inside r {} fun v n r => match n with | 1 => { v with name := text r } | 2 => { v with number := (nat r).toUInt64.toUInt32.toInt32 } | _ => v).getD {}) }
  | _ => e)
/-- With all that is inside, 100 levels deep at most. -/
def readMsg : Nat → String → Raw → Array Msg × Array Enum
  | 0, _, _ => (#[], #[])
  | depth + 1, before, r =>
    let name := before ++ (inside r "" fun s n r => if n == 1 then text r else s).getD ""
    let (m, ms, es) := (inside r (({ name } : Msg), (#[] : Array Msg), (#[] : Array Enum)) fun (m, ms, es) n r => match n with
      | 2 => ({ m with fields := m.fields.push ((readField r).getD {}) }, ms, es)
      | 3 => let (a, b) := readMsg depth (name ++ ".") r; (m, ms ++ a, es ++ b)
      | 4 => (m, ms, es.push ((readEnum (name ++ ".") r).getD {}))
      | 7 => ({ m with isEntry := (inside r false fun b n r => if n == 7 then nat r == 1 else b).getD false }, ms, es)
      | 8 => ({ m with oneofs := m.oneofs.push ((inside r "" fun s n r => if n == 1 then text r else s).getD "") }, ms, es)
      | _ => (m, ms, es)).getD ({}, #[], #[])
    (ms.push m, es)
def readFile (r : Raw) : File := (inside r ({} : File) fun f n r => match n with
  | 1 => { f with name := text r } | 2 => { f with package := text r } | 3 => { f with needs := f.needs.push (text r) } | 12 => { f with syntax_ := text r }
  | 4 => let (ms, es) := readMsg 100 "" r; { f with messages := f.messages ++ ms, enums := f.enums ++ es }
  | 5 => { f with enums := f.enums.push ((readEnum "" r).getD {}) }
  | 6 => { f with services := f.services.push ((inside r ({} : Service) fun s n r => match n with
      | 1 => { s with name := text r }
      | 2 => { s with methods := s.methods.push ((inside r ({} : Method) fun m n r => match n with
          | 1 => { m with name := text r } | 2 => { m with input := text r } | 3 => { m with output := text r } | 5 => { m with clientStreams := nat r == 1 } | 6 => { m with serverStreams := nat r == 1 } | _ => m).getD {}) }
      | _ => s).getD {}) }
  | _ => f).getD {}
def readAsked (b : ByteArray) : Option Asked := fold b {} fun a n r => some (match n with | 1 => { a with names := a.names.push (text r) } | 15 => { a with files := a.files.push (readFile r) } | _ => a)

/-! ## Names -/

def words : List String := ["abbrev", "at", "attribute", "axiom", "by", "calc", "class", "def", "deriving", "do", "elab", "else", "end", "example", "exists", "export", "extends", "for", "forall", "from", "fun", "have", "if", "import",
  "in", "include", "inductive", "infix", "infixl", "infixr", "initialize", "instance", "let", "local", "macro", "match", "mut", "mutual", "namespace", "nomatch", "notation", "omit", "opaque", "open", "partial", "postfix", "prefix", "private", "protected",
  "public", "meta", "module", "return", "scoped", "section", "set_option", "show", "structure", "suffices", "syntax", "termination_by", "then", "theorem", "try", "catch", "finally", "unless", "universe", "unsafe", "using", "variable", "where", "while", "with", "Type", "Prop", "Sort", "nonrec", "noncomputable", "tsu", "read", "write", "mk", "rec", "true", "false"]
def quoted (s : String) : String := if words.contains s then s!"«{s}»" else s
def whole (s : String) : String := ".".intercalate ((s.splitOn ".").map quoted)
def large (s : String) : String := s.capitalize
/-- `snake_case` as `SnakeCase`. -/
def camel (s : String) : String := String.join ((s.splitOn "_").map large)
/-- The file that is made of `foo/bar_baz.proto` is `Foo/BarBaz.lean`. Those of Google come with this package. -/
def moduleOf (file : String) : List String :=
  let parts := (if file.endsWith ".proto" then (file.dropEnd 6).toString else file).splitOn "/"
  let parts := parts.map fun s => camel ((s.replace "-" "_").replace "." "_")
  if file.startsWith "google/protobuf/" then "TsunagiGrpc" :: parts else parts
/-- What `protoc` writes as `.test.v1.Ask`. With `~` before it, it is a name of this file that is just being made: Lean knows it only by its short name then. -/
def typeRef (s : String) : String := if s.startsWith "~" then whole (s.drop 1).toString else "_root_" ++ whole s

/-! ## Fields -/

structure Scalar where
  lean : String
  kind : String
  usual : String
  /-- How it begins, if many numbers can stand together. -/
  packs : Option Nat
def scalar : Nat → Option Scalar
  | 1 => some ⟨"Float", "double", "0", some 1⟩ | 2 => some ⟨"Float32", "float", "0", some 5⟩ | 3 => some ⟨"Int64", "int64", "0", some 0⟩ | 4 => some ⟨"UInt64", "uint64", "0", some 0⟩
  | 5 => some ⟨"Int32", "int32", "0", some 0⟩ | 6 => some ⟨"UInt64", "fixed64", "0", some 1⟩ | 7 => some ⟨"UInt32", "fixed32", "0", some 5⟩ | 8 => some ⟨"Bool", "bool", "false", some 0⟩
  | 9 => some ⟨"String", "string", "\"\"", none⟩ | 12 => some ⟨"ByteArray", "bytes", ".empty", none⟩ | 13 => some ⟨"UInt32", "uint32", "0", some 0⟩
  | 15 => some ⟨"Int32", "sfixed32", "0", some 5⟩ | 16 => some ⟨"Int64", "sfixed64", "0", some 1⟩ | 17 => some ⟨"Int32", "sint32", "0", some 0⟩ | 18 => some ⟨"Int64", "sint64", "0", some 0⟩ | _ => none

/-- `depth` is a variable there: how many messages may still be within each other. A kind for writing cannot read, since what reads comes later in the file, and the other way round. -/
def kindOf (f : Field) (reads : Bool := false) : Scalar := match f.type with
  | 11 => ⟨typeRef f.typeName, if reads then s!"_root_.Tsunagi.proto.message (fun _ => .empty) ({typeRef f.typeName}.mergeAt depth \{})" else s!"_root_.Tsunagi.proto.message ({typeRef f.typeName}.writeAt depth) (fun _ => none)", "{}", none⟩
  | 14 => ⟨typeRef f.typeName, s!"{typeRef f.typeName}.kind", s!"({typeRef f.typeName}.ofNumber 0)", some 0⟩
  | n => match scalar n with | some s => { s with lean := "_root_." ++ s.lean, kind := "_root_.Tsunagi.proto." ++ s.kind } | none => ⟨"_root_.Unit", "?", "()", none⟩

/-- What stands for a map: `protoc` makes a message of each entry. -/
def entryOf (all : Array (String × Msg)) (f : Field) : Option (Field × Field) := do
  if f.type != 11 then none else
  let (_, m) ← all.find? (·.1 == f.typeName)
  if !m.isEntry then none else return (← m.fields.find? (·.number == 1), ← m.fields.find? (·.number == 2))

inductive Shape
  /-- One of several. -/
  | choice (oneof : Nat)
  | map (key value : Field)
  | many
  | optional
  | plain
def shape (all : Array (String × Msg)) (f : Field) : Shape :=
  match f.oneof, f.optional with
  | some i, false => .choice i
  | _, _ => match entryOf all f with
    | some (k, v) => .map k v
    | none => if f.many then .many else if f.optional || f.type == 11 then .optional else .plain
def mapKind (k v : Field) (reads : Bool := false) : String := s!"_root_.Tsunagi.proto.entry ({(kindOf k reads).kind}) ({(kindOf v reads).kind}) {(kindOf k).usual} {(kindOf v).usual}"

/-! ## A message -/

def oneofType (full : String) (m : Msg) (i : Nat) : String := s!"{typeRef full}.{quoted (camel (m.oneofs[i]?.getD ""))}Choice"
def structureText (all : Array (String × Msg)) (full : String) (m : Msg) : String := Id.run do
  let mut out := s!"structure {whole m.name} where\n"
  let mut seen := []
  for f in m.fields do
    let k := kindOf f
    match shape all f with
    | .choice i => if !seen.contains i then
        seen := i :: seen
        out := out ++ s!"  {quoted (m.oneofs[i]?.getD "")} : _root_.Option {oneofType full m i} := none\n"
    | .map a b => out := out ++ s!"  /-- The last one counts, if a key is there twice: `proto.find`. -/\n  {quoted f.name} : _root_.Array ({(kindOf a).lean} × {(kindOf b).lean}) := #[]\n"
    | .many => out := out ++ s!"  {quoted f.name} : _root_.Array {k.lean} := #[]\n"
    | .optional => out := out ++ s!"  {quoted f.name} : _root_.Option {k.lean} := none\n"
    | .plain => out := out ++ s!"  {quoted f.name} : {k.lean} := {k.usual}\n"
  return out
def choicesText (all : Array (String × Msg)) (m : Msg) : List String := (List.range m.oneofs.size).filterMap fun i =>
  let mine := m.fields.filter fun f => match shape all f with | .choice j => i == j | _ => false
  if mine.isEmpty then none else some <| s!"/-- `{m.oneofs[i]?.getD ""}` is one of these. -/\ninductive {whole m.name}.{quoted (camel (m.oneofs[i]?.getD ""))}Choice where\n" ++
    String.join (mine.toList.map fun f => s!"  | {quoted f.name} (value : {(kindOf f).lean})\n")

def writeText (all : Array (String × Msg)) (full : String) (m : Msg) : String := Id.run do
  let mut out := s!"def {whole m.name}.writeAt : _root_.Nat → {typeRef full} → _root_.ByteArray\n  | 0, _ => .empty\n  | depth + 1, m =>\n    let _ := depth\n    let out := _root_.ByteArray.empty\n"
  let mut seen := []
  for f in m.fields do
    let k := kindOf f; let x := s!"m.{quoted f.name}"
    match shape all f with
    | .choice i => if !seen.contains i then
        seen := i :: seen
        let mine := m.fields.filter fun f => match shape all f with | .choice j => i == j | _ => false
        out := out ++ s!"    let out := match m.{quoted (m.oneofs[i]?.getD "")} with\n" ++ String.join (mine.toList.map fun f => s!"      | some (.{quoted f.name} v) => ({(kindOf f).kind}).put {f.number} v out\n") ++ "      | none => out\n"
    | .map a b => out := out ++ s!"    let out := ({mapKind a b}).putEach {f.number} {x} out\n"
    | .many => out := out ++ s!"    let out := ({k.kind}).{if k.packs.isSome && f.packed != some false then "putPacked" else "putEach"} {f.number} {x} out\n"
    | .optional => out := out ++ s!"    let out := ({k.kind}).putSome {f.number} {x} out\n"
    | .plain => out := out ++ s!"    let out := ({k.kind}).putUsual {f.number} {x} out\n"
  return out ++ "    out\n"

def mergeText (all : Array (String × Msg)) (full : String) (m : Msg) : String := Id.run do
  let mut out := s!"def {whole m.name}.mergeAt : _root_.Nat → {typeRef full} → _root_.ByteArray → _root_.Option {typeRef full}\n  | 0, _, _ => none\n  | depth + 1, start, b =>\n    let _ := depth\n    _root_.Tsunagi.proto.fold b start fun m number r => match number with\n"
  for f in m.fields do
    let k := kindOf f true; let x := quoted f.name
    let set (v : String) := s!"\{ m with {x} := {v} }"
    let body := match shape all f with
      | .choice i =>
        let o := quoted (m.oneofs[i]?.getD "")
        if f.type == 11 then s!"match r with | .bytes b => ({typeRef f.typeName}.mergeAt depth (match m.{o} with | some (.{x} v) => v | _ => \{}) b).map fun v => \{ m with {o} := some (.{x} v) } | _ => some m"
        else s!"({k.kind}).get r m fun v => \{ m with {o} := some (.{x} v) }"
      | .map a b => s!"({mapKind a b true}).get r m fun v => {set s!"m.{x}.push v"}"
      | .many => match k.packs with
        | some n => s!"(({k.kind}).getPacked {n} r m.{x}).map fun v => {set "v"}"
        | none => s!"({k.kind}).get r m fun v => {set s!"m.{x}.push v"}"
      | .optional => if f.type == 11 then s!"match r with | .bytes b => ({typeRef f.typeName}.mergeAt depth (m.{x}.getD \{}) b).map fun v => {set "some v"} | _ => some m"
        else s!"({k.kind}).get r m fun v => {set "some v"}"
      | .plain => s!"({k.kind}).get r m fun v => {set "v"}"
    out := out ++ s!"      | {f.number} => {body}\n"
  return out ++ "      | _ => some m\n"

def enumText (full : String) (e : Enum) : String :=
  -- Some values may be two names of the same number.
  let firsts := e.values.zipIdx.filter fun (v, i) => !(e.values.extract 0 i).any (·.number == v.number)
  let n := whole e.name
  let paren (n : Int32) := if n < 0 then s!"({n})" else toString n
  s!"/-- `other` is a number that has no name here. -/\ninductive {n} where\n" ++ String.join (firsts.toList.map fun (v, _) => s!"  | {quoted v.name}\n") ++ "  | other (number : _root_.Int32)\n  deriving BEq, DecidableEq\n" ++
  s!"def {n}.number : {typeRef full} → _root_.Int32\n" ++ String.join (firsts.toList.map fun (v, _) => s!"  | .{quoted v.name} => {paren v.number}\n") ++ "  | .other n => n\n" ++
  s!"def {n}.ofNumber (n : _root_.Int32) : {typeRef full} :=\n  " ++ String.join (firsts.toList.map fun (v, _) => s!"if n == {paren v.number} then .{quoted v.name} else ") ++ ".other n\n" ++
  s!"instance : _root_.Inhabited {typeRef full} := ⟨{n}.ofNumber 0⟩\n" ++
  s!"def {n}.kind : _root_.Tsunagi.proto.Kind {typeRef full} := _root_.Tsunagi.proto.enum {n}.number {n}.ofNumber\n"

/-! ## Which first -/

/-- The messages that a message has in it. -/
def uses (all : Array (String × Msg)) (m : Msg) : List String := m.fields.toList.flatMap fun f => match entryOf all f with
  | some (_, v) => if v.type == 11 then [v.typeName] else []
  | none => if f.type == 11 then [f.typeName] else []
/-- All that can be reached from it, itself only if it leads back to itself. -/
def reach (next : List (String × List String)) (from_ : String) : List String := Id.run do
  let mut seen : List String := []; let mut todo := (next.lookup from_).getD []
  for _ in [0:next.length * next.length + 10] do
    match todo with
    | [] => break
    | a :: rest => if seen.contains a then todo := rest else seen := a :: seen; todo := ((next.lookup a).getD []) ++ rest
  return seen
/-- Groups that need each other, each after those that it needs. -/
def groups (all : Array (String × Msg)) (mine : List (String × Msg)) : List (List (String × Msg)) := Id.run do
  let next := mine.map fun (n, m) => (n, (uses all m).filter fun u => mine.any (·.1 == u))
  let far := mine.map fun (n, _) => (n, reach next n)
  let get (n : String) := (far.lookup n).getD []
  let mut left := mine; let mut out := []
  for _ in mine do
    let ready := left.filter fun (n, _) => (get n).all fun u => !left.any (·.1 == u) || (get u).contains n
    match ready with
    | [] => pure ()
    | (n, m) :: _ =>
      let group := left.filter fun (k, _) => k == n || ((get n).contains k && (get k).contains n)
      let _ := m
      out := out ++ [group]; left := left.filter fun (k, _) => !group.any (·.1 == k)
  return out

/-! ## A file -/

def groupText (all : Array (String × Msg)) (g : List (String × Msg)) : String :=
  let loops := g.length > 1 || g.any fun (n, m) => (uses all m).contains n
  let near (t : String) := match g.find? (·.1 == t) with | some (_, m) => if loops then "~" ++ m.name else t | none => t
  let nearer (m : Msg) : Msg := { m with fields := m.fields.map fun f => { f with typeName := near f.typeName } }
  let all := all.map fun (n, m) => (n, nearer m)
  let whole_ := g
  let g := g.map fun (n, m) => (near n, nearer m)
  let types := g.flatMap fun (n, m) => choicesText all m ++ [structureText all n m]
  let mutual_ (l : List String) := if loops && l.length > 1 then "mutual\n" ++ "\n".intercalate l ++ "end\n" else "\n".intercalate l
  mutual_ types ++ "\n" ++ mutual_ (g.map fun (n, m) => writeText all n m) ++ "\n" ++ mutual_ (g.map fun (n, m) => mergeText all n m) ++ "\n" ++
    String.join (whole_.map fun (n, m) =>
      let x := whole m.name
      s!"instance : _root_.Inhabited {typeRef n} := ⟨\{}⟩\n/-- the bytes of it. More than 100 messages within each other are left out -/\ndef {x}.write (m : {typeRef n}) : _root_.ByteArray := {x}.writeAt 100 m\n/-- `none`: this is no such message -/\ndef {x}.read (b : _root_.ByteArray) : _root_.Option {typeRef n} := {x}.mergeAt 100 \{} b\n\n")

/-- How a message is called in the words of a service: `Ask`, or `TestV1Ask` if there are two with that name. -/
def shortName (s : Service) (type : String) : String :=
  let last (t : String) := (t.splitOn ".").getLast?.getD t
  let used := (s.methods.toList.flatMap fun m => [m.input, m.output]).eraseDups
  if (used.filter (last · == last type)).length > 1 then String.join ((type.splitOn ".").map camel) else last type
def serviceText (pkg : String) (s : Service) : String :=
  let path (m : Method) := s!"/{if pkg.isEmpty then "" else pkg ++ "."}{s.name}/{m.name}"
  let n := whole s.name
  s!"/-- which method of `{s.name}` a client wants -/\ntsu function {n}.which (request : Tsunagi.grpc.Request) -> {" | ".intercalate (s.methods.toList.map (quoted ·.name))} | other :=\n  match request.method with\n" ++
    String.join (s.methods.toList.map fun m => s!"  | \"{path m}\" => {quoted m.name}\n") ++ "  | _ => other\n" ++
    String.join ((s.methods.toList.flatMap fun m => [m.input, m.output]).eraseDups.map fun t =>
      let x := (whole t).drop 1
      s!"tsu function {n}.write{shortName s t} (message : {x}) -> ok (data : bytes) := ok message.write\n/-- `bad`: with this status the call can end -/\ntsu function {n}.read{shortName s t} (data : bytes) -> ok (message : {x}) | bad (status : Tsunagi.grpc.Status) :=\n  match {typeRef t}.read data with | .some m => ok m | .none => bad (.internal \"this is no {t.drop 1}\")\n") ++
    String.join (s.methods.toList.map fun m =>
      if m.clientStreams || m.serverStreams then s!"/-- its name, for `grpc.openCall`{if m.clientStreams then "" else ". It takes one message, and gives a stream"} -/\ntsu function {n}.{quoted m.name} -> ok (method : text) := ok \"{path m}\"\n"
      else s!"/-- asks the server. `seconds` is for all of it -/\ntsu part {n}.{quoted m.name} (message : {(whole m.input).drop 1}, seconds : nat) -> ok (message : {(whole m.output).drop 1}) | failed (status : Tsunagi.grpc.Status)\n  {n}.write{shortName s m.input}\n  Tsunagi.grpc.ask method=\"{path m}\"\n    | failed => return failed\n  {n}.read{shortName s m.output}\n    | bad => return failed\n  return ok\n") ++ "\n"

def fileText (all : Array (String × Msg)) (f : File) : Except String String := do
  let pre := if f.package.isEmpty then "." else s!".{f.package}."
  if f.syntax_ != "proto3" then throw s!"{f.name}: only `syntax = \"proto3\"` is known here"
  for m in f.messages do for x in m.fields do if x.type == 10 then throw s!"{f.name}: {m.name}.{x.name} is a group"
  let mine := (f.messages.filter (!·.isEntry)).toList.map fun m => (pre ++ m.name, m)
  let imports := (if f.services.isEmpty then ["Tsunagi.Data.Protobuf"] else ["TsunagiGrpc.Calls"]) ++ f.needs.toList.map fun n => ".".intercalate ((moduleOf n).map quoted)
  let body := String.join (f.enums.toList.map fun e => enumText (pre ++ e.name) e ++ "\n") ++ String.join ((groups all mine).map (groupText all))
  let inPackage := String.join (f.services.toList.map (serviceText f.package))
  let ns (s : String) := if f.package.isEmpty then s else s!"namespace {whole f.package}\n\n{s}end {whole f.package}\n"
  return s!"module\n{String.join (imports.map (s!"public import {·}\n"))}/-! Made of `{f.name}` by `protoc-gen-tsunagi`. Do not change it here. -/\n\nset_option linter.unusedVariables false\n@[expose] public section\n" ++ ns (body ++ inPackage)

/-- The answer for `protoc`. -/
def answer (b : ByteArray) : ByteArray :=
  let failed (why : String) := string.put 1 why .empty
  match readAsked b with
  | none => failed "protoc-gen-tsunagi: this is not what protoc sends"
  | some a =>
    let all := a.files.flatMap fun f => f.messages.map fun m => ((if f.package.isEmpty then "." else s!".{f.package}.") ++ m.name, m)
    let made := a.names.toList.mapM fun n => match a.files.find? (·.name == n) with
      | none => throw s!"there is no {n}"
      | some f => return ("/".intercalate (moduleOf n) ++ ".lean", ← fileText all f)
    match made with
    | .error e => failed e
    | .ok l => l.foldl (fun out (name, text) => bytes.put 15 (string.put 15 text (string.put 1 name .empty)) out) (uint64.put 2 1 .empty)

end Tsunagi.plugin
