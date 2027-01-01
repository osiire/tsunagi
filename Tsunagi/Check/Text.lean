module
public import Tsunagi.Check.Graph
/-! Programs as text, as they lie behind the native server. A context is `conn: connection, data: bytes`.
An operation is `send conn=client data="hello\n"`: for each name of its type, what it is called here,
or a value. A name that is not mentioned stays the same. -/

@[expose] public section
namespace Tsunagi.Core

inductive Arg | var (name : String) | nat (n : Nat) | text (s : String) deriving BEq, Repr, Inhabited

structure RawNode where
  name : String
  op : String
  args : List (String × Arg)
  next : List (String × String)
  deriving BEq, Repr, Inhabited

structure RawBody where
  name : String
  needs : Ctx
  outs : List (String × Ctx)
  entry : String
  nodes : List RawNode
  /-- Whoever calls it gets it done by another thread. -/
  apart : Bool := false
  deriving BEq, Repr, Inhabited

structure RawState where
  name : String
  base : Res
  field : Option (String × Val)
  deriving BEq, Repr, Inhabited

/-- What a library wants done, and what is nothing of the kernel. -/
structure RawDuty where
  name : String
  field : Option (String × Val)
  deriving BEq, Repr, Inhabited

structure RawPool where
  name : String
  res : Res
  most : Nat
  deriving BEq, Repr, Inhabited

structure RawQueue where
  name : String
  val : Val
  most : Nat
  deriving BEq, Repr

/-- The names of what a program and its libraries define. -/
structure Names where
  types : List String := []
  states : List RawState := []
  pools : List RawPool := []
  /-- The parts that another thread does, each with its place among all parts. -/
  futures : List (String × Nat) := []
  duties : List RawDuty := []
  queues : List RawQueue := []
  deriving BEq, Repr, Inhabited

/-- What the states are made of, and the values in them. -/
def Names.kept (names : Names) : List (Res × Option Val) := names.states.map fun s => (s.base, s.field.map (·.2))

structure RawProg where
  names : Names := {}
  bodies : List RawBody := []
  /-- How many threads there are for that. -/
  threads : Nat := 4
  deriving BEq, Repr, Inhabited

def isName (s : String) : Bool := !s.isEmpty && s.front.isAlpha && s.all fun c => c.isAlphanum || c == '_'
/-- With the prefix of a library, or without. The first part may end with `^`, see `stored` in `Tsunagi/Syntax.lean`. -/
def isLongName (s : String) : Bool := match s.splitOn "." with
  | a :: rest => isName (if a.endsWith "^" then (a.dropEnd 1).toString else a) && rest.all isName
  | [] => false

def tyNames : List (String × Ty) :=
  [("nat", .val .nat), ("text", .val .text), ("bytes", .val .bytes), ("path", .val .path),
   ("ownFile", .val .ownFile), ("place", .val .place), ("outside", .val .outside), ("time", .val .time), ("address", .val .address), ("reason", .val .reason),
   ("texts", .val .texts), ("entries", .val .entries), ("trust", .val .trust), ("identity", .val .identity)] ++ Thing.names.map fun (x, t) => (x, .res (.base t))

def readTy (names : Names) (s : String) : Except String Ty :=
  match tyNames.lookup s with
  | some t => .ok t
  | none => match names.types.findIdx? (· == s), names.states.zipIdx.find? (·.1.name == s) with
    | some i, _ => .ok (.val (.own i))
    | none, some (state, i) => .ok (.res (.own i (state.field.map (·.2))))
    | none, none => match names.duties.zipIdx.find? (·.1.name == s) with
    | some (duty, i) => .ok (.duty i (duty.field.map (·.2)))
    | none => match names.futures.find? fun (n, _) => s == n ++ ".future" with
      | some (_, i) => .ok (.later i)
      | none => match names.queues.zipIdx.findSome? fun (q, i) =>
          if s == q.name ++ ".inbox" then some (.res (.base (.inbox i))) else if s == q.name ++ ".to" then some (.val (.to i)) else none with
      | some t => .ok t
      | none => .error s!"there is no type '{s}'"

def showTy (names : Names) (t : Ty) : String :=
  match t with
  | .val (.own i) => names.types.getD i "?"
  | .res (.own i _) => (names.states[i]?.map (·.name)).getD "?"
  | .duty i _ => (names.duties[i]?.map (·.name)).getD "?"
  | .later i => ((names.futures.find? (·.2 == i)).map (·.1 ++ ".future")).getD "?"
  | .res (.base (.inbox i)) => (names.queues[i]?.map (·.name ++ ".inbox")).getD "?"
  | .val (.to i) => (names.queues[i]?.map (·.name ++ ".to")).getD "?"
  | t => ((tyNames.find? (·.2 == t)).map (·.1)).getD "?"

def readCtx (names : Names) (s : String) : Except String Ctx := do
  if s.trimAscii.isEmpty then return []
  let Γ ← (s.splitOn ",").mapM fun part => match part.splitOn ":" with
    | [x, t] => do
      let x := x.trimAscii.toString
      unless isName x do throw s!"'{x}' is not a name"
      return (x, ← readTy names t.trimAscii.toString)
    | _ => throw s!"'{part}' is not like 'name: type'"
  for (x, _) in Γ do if (Γ.filter (·.1 == x)).length > 1 then throw s!"'{x}' is there twice"
  return Γ

def showCtx (names : Names) (Γ : Ctx) : String :=
  ", ".intercalate (Γ.map fun (x, t) => s!"{x}: {showTy names t}")

/-- The rest of a string literal, after the first `"`. -/
def readLiteral : List Char → List Char → Option (String × List Char)
  | '"' :: rest, out => some (String.ofList out.reverse, rest)
  | '\\' :: 'n' :: rest, out => readLiteral rest ('\n' :: out)
  | '\\' :: 'r' :: rest, out => readLiteral rest ('\r' :: out)
  | '\\' :: 't' :: rest, out => readLiteral rest ('\t' :: out)
  | '\\' :: '"' :: rest, out => readLiteral rest ('"' :: out)
  | '\\' :: '\\' :: rest, out => readLiteral rest ('\\' :: out)
  | '\\' :: 'x' :: a :: b :: rest, out => match "0123456789abcdef".toList.idxOf? a, "0123456789abcdef".toList.idxOf? b with
    | some a, some b => readLiteral rest (.ofNat (16 * a + b) :: out)
    | _, _ => none
  | '\\' :: _, _ | [], _ => none
  | c :: rest, out => if c.val < 32 then none else readLiteral rest (c :: out)

partial def readArgs (op : String) : List Char → List (String × Arg) → Except String (List (String × Arg))
  | [], out => .ok out.reverse
  | ' ' :: rest, out => readArgs op rest out
  | cs, out => do
    let x := String.ofList (cs.takeWhile (· != '='))
    unless isName x do throw s!"'{op}': an argument is like name=other, name=5 or name=\"text\""
    if out.any (·.1 == x) then throw s!"'{op}': '{x}' is there twice"
    match (cs.dropWhile (· != '=')).drop 1 with
    | '"' :: rest => match readLiteral rest [] with
      | some (s, rest) => match rest with
        | [] | ' ' :: _ => readArgs op rest ((x, .text s) :: out)
        | _ => throw s!"'{op}': there must be a space after a text"
      | none => throw s!"'{op}': a text does not end, or has a character that must be written like \\n"
    | rest =>
      let word := String.ofList (rest.takeWhile (· != ' '))
      let rest := rest.dropWhile (· != ' ')
      if isName word then readArgs op rest ((x, .var word) :: out)
      else match word.toNat? with
        | some n => readArgs op rest ((x, .nat n) :: out)
        | none => throw s!"'{op}': '{word}' is no name, number or text"

def readOp (s : String) : Except String (String × List (String × Arg)) := do
  let cs := s.toList
  let name := String.ofList (cs.takeWhile (· != ' '))
  unless isLongName name do throw s!"'{s}' does not begin with the name of an operation"
  return (name, ← readArgs s (cs.dropWhile (· != ' ')) [])

def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun
    | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t" | '"' => "\\\"" | '\\' => "\\\\"
    | c => if c.val < 32 then "\\x" ++ String.ofList [Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)] else c.toString) ++ "\""

def Arg.show : Arg → String | .var x => x | .nat n => toString n | .text s => quote s

def RawNode.text (n : RawNode) : String :=
  " ".intercalate (n.op :: n.args.map fun (x, a) => s!"{x}={a.show}")

/-- One line for each type, part, exit and node, with tabs between the fields. -/
def RawProg.text (p : RawProg) : String :=
  "\n".intercalate <| p.names.types.map ("T\t" ++ ·) ++ p.names.states.map (fun s => s!"S\t{s.name}\t{showTy p.names (.res s.base)}\t{showCtx p.names (s.field.toList.map fun (x, v) => (x, .val v))}") ++ p.names.duties.map (fun d => s!"D\t{d.name}\t{showCtx p.names (d.field.toList.map fun (x, v) => (x, .val v))}") ++ p.names.pools.map (fun l => s!"L\t{l.name}\t{showTy p.names (.res l.res)}\t{l.most}") ++ p.names.queues.map (fun l => s!"Q\t{l.name}\t{showTy p.names (.val l.val)}\t{l.most}") ++ p.bodies.flatMap fun b =>
    s!"P\t{b.name}\t{showCtx p.names b.needs}\t{b.entry}{if b.apart then s!"\t{p.threads}" else ""}"
      :: b.outs.map (fun (e, Γ) => s!"E\t{e}\t{showCtx p.names Γ}")
      ++ b.nodes.map fun n =>
        s!"N\t{n.name}\t{n.text}\t{" ".intercalate (n.next.flatMap fun (o, t) => [o, t])}"

def readPairs : List String → Except String (List (String × String))
  | [] | [""] => .ok []
  | o :: t :: rest => return (o, t) :: (← readPairs rest)
  | [_] => .error "an edge without a target"

/-- Reads a state. It is made of a thing of the kernel, and may have one value. -/
def readState (names : Names) (name base field : String) : Except String RawState := do
  let .res r ← (readTy names base).mapError (s!"state {name}: " ++ ·) | throw s!"state {name}: '{base}' is nothing of the kernel"
  match ← readCtx names field with
  | [] => return ⟨name, r, none⟩
  | [(x, .val v)] => if x == "it" then throw s!"state {name}: a value cannot be called 'it'" else return ⟨name, r, some (x, v)⟩
  | _ => throw s!"state {name}: only one value can belong to it"

/-- Reads a duty. -/
def readDuty (names : Names) (name field : String) : Except String RawDuty := return ⟨name, (← readState names name "udp" field).field⟩

def readPool (names : Names) (name res : String) (most : Nat) : Except String RawPool := do
  let .res r ← (readTy names res).mapError (s!"pool {name}: " ++ ·) | throw s!"pool {name}: '{res}' is a value. Values can be in cells"
  return ⟨name, r, most⟩

/-- Queues in their order. Through one can go addresses of those before it, and of its own kind. -/
def readQueues (names : Names) (l : List (String × String × Nat)) : Except String Names := l.foldlM (init := names) fun names (name, val, most) => do
  let me := { names with queues := names.queues ++ [⟨name, .nat, most⟩] }
  let .val v ← (readTy me val).mapError (s!"queue {name}: " ++ ·) | throw s!"queue {name}: '{val}' is no value. Only values can be sent: something open would be lost if nobody received it"
  return { names with queues := names.queues ++ [⟨name, v, most⟩] }

def readProg (text : String) : Except String RawProg := do
  let mut types := []
  let mut bodies : List RawBody := []
  let mut nodes : List RawNode := []
  for line in (text.splitOn "\n").reverse do
    if let ["T", t] := line.splitOn "\t" then types := t :: types
  -- All others may have the address of an inbox in them.
  let { queues, .. } ← readQueues { types } ((text.splitOn "\n").filterMap fun line => match line.splitOn "\t" with
    | ["Q", name, val, most] => some (name, val, most.toNat?.getD 0)
    | _ => none)
  let states ← (text.splitOn "\n").filterMapM fun line => match line.splitOn "\t" with
    | ["S", name, base, field] => some <$> readState { types, queues } name base field
    | _ => pure none
  let pools ← (text.splitOn "\n").filterMapM fun line => match line.splitOn "\t" with
    | ["L", name, res, most] => some <$> readPool { types, states, queues } name res (most.toNat?.getD 0)
    | _ => pure none
  let duties ← (text.splitOn "\n").filterMapM fun line => match line.splitOn "\t" with
    | ["D", name, field] => some <$> readDuty { types, queues } name field
    | _ => pure none
  let futures := ((text.splitOn "\n").filterMap fun line => match line.splitOn "\t" with
    | "P" :: name :: _ :: _ :: apart => some (name, !apart.isEmpty)
    | _ => none).zipIdx.filterMap fun ((n, apart), i) => if apart then some (n, i) else none
  let names : Names := { types, states, pools, futures, duties, queues }
  let mut outs := []
  let mut threads := none
  for line in (text.splitOn "\n").reverse do
    match line.splitOn "\t" with
    | ["N", name, op, next] =>
      let (op, args) ← readOp op
      nodes := ⟨name, op, args, ← readPairs (next.splitOn " ")⟩ :: nodes
    | ["E", e, Γ] => outs := (e, ← readCtx names Γ) :: outs
    -- At the end is how many threads there are, if another thread does it.
    | "P" :: name :: Γ :: entry :: apart =>
      if let [n] := apart then
        let some n := n.toNat? | throw s!"'{n}' is no number of threads"
        threads := some n
      bodies := ⟨name, ← readCtx names Γ, outs, entry, nodes, !apart.isEmpty⟩ :: bodies
      outs := []; nodes := []
    | ["T", _] | ["S", _, _, _] | ["D", _, _] | ["L", _, _, _] | ["Q", _, _, _] | [""] => pure ()
    | _ => throw s!"a line that makes no sense: {line}"
  return { names, bodies, threads := threads.getD 4 }

end Tsunagi.Core
