module
public import Tsunagi.Run.Serve
public meta import Tsunagi.Run.Serve
public meta import Lean.Elab.Command
public meta import Lean.PrettyPrinter
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.InitAttr
public meta import Lean.Util.CollectAxioms
public meta import Lean.OriginalConstKind
public meta import Lean.Linter.Basic
/-! Programs in Lean files: `tsu part`, `tsu function`, `tsu main` and so on, as in
`Tsunagi/README.md`. Each part is checked where it stands, and what is wrong is shown there. A function becomes a
plain Lean function `NAME.run`, so one can prove things about it. A file with a program begins with `module`:
then nothing of this file, or of Lean itself, is in the executable. -/
open Lean Elab Command Parser

public meta section
namespace Tsunagi.Core

/-! ## What was said so far, also in imported files. All names are whole. -/

abbrev Named' := List (String × String)
/-- What else there is to say of a function. -/
inductive Manner
  | plain
  | within (steps : Nat)
  /-- It may say `wait`. With `by_` it has a deadline. -/
  | waits (by_ : Bool)
  deriving Inhabited
def Manner.waits? : Manner → Bool | .waits _ => true | _ => false
inductive Item
  | type (name : String)
  | state (name base field : String)
  /-- Made of nothing that is open. -/
  | duty (name field : String)
  | pool (name of : String) (most : Nat)
  | queue (name of : String) (most : Nat)
  /-- `lean` is the prefix of the Lean name: a copy by `tsu use` has the same as the first. -/
  | cell (name lean type : String)
  | fn (name lean needs : String) (outs : Named') (reads writes : List String) (manner : Manner)
  /-- `apart`: another thread does it. -/
  | part (name needs : String) (exits : Named') (entry : String) (nodes : List RawNode) (apart : Bool)
  | threads (number : Nat)
  deriving Inhabited

initialize items : SimplePersistentEnvExtension Item (Array Item) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun all => all.foldl (init := #[]) fun out l => out ++ l }

/-- Parts and functions of this file that had a mistake. What uses them says nothing of its own about that, and no program is made of them. -/
initialize halfDone : EnvExtension (List String) ← registerEnvExtension (pure [])
/-- What Lean keeps to itself about other files was looked at already, and this was wrong with it. -/
initialize lookedAt : IO.Ref (Std.HashMap Name (List String)) ← IO.mkRef {}

def Item.name : Item → String
  | .type n | .state n .. | .duty n .. | .pool n .. | .queue n .. | .cell n .. | .fn n .. | .part n .. => n
  | .threads _ => ""

def namesOf (l : List Item) : Except String Names := do
  let types := (l.filterMap fun | .type n => some n | _ => none).eraseDups
  let { queues, .. } ← readQueues { types } (l.filterMap fun | .queue n t m => some (n, t, m) | _ => none)
  let states ← l.filterMapM fun | .state n b f => some <$> readState { types, queues } n b f | _ => pure none
  let pools ← l.filterMapM fun | .pool n r m => some <$> readPool { types, states, queues } n r m | _ => pure none
  let duties ← l.filterMapM fun | .duty n f => some <$> readDuty { types, queues } n f | _ => pure none
  let futures := ((l.filterMap fun | .part n _ _ _ _ apart => some (n, apart) | _ => none).zipIdx).filterMap fun ((n, apart), i) => if apart then some (n, i) else none
  return { types, states, pools, futures, duties, queues }
/-- The part of `shrink.future`, `shrink.begin` and so on. -/
def ofFuture (words : List String) (s : String) : Option String := words.findSome? fun w => if s.endsWith ("." ++ w) then some (s.dropEnd (w.length + 1)).toString else none
/-- Why something has no `orRead`, for who has asked for one. -/
def noReads (n : Name) : String := if (ofFuture ["orRead"] n.toString).isSome then ". Only what `tsu updateWhen` or `updateWhenBy` declares has an `orRead`, and only if it has nothing with the name `conn` and no outcome `ready` or `err` itself" else ""
def fnSigs (names : Names) (l : List Item) : Except String Sigs := (·.flatten) <$> l.mapM fun
  | .fn n _ needs outs _ _ manner => do
    let outs ← outs.mapM fun (o, Γ) => return (o, ← readCtx names Γ)
    let needs ← readCtx names needs
    let sig : Sig := match manner with
      | .plain | .waits false => ⟨needs, outs⟩
      | .within _ => ⟨needs, outs ++ [("tooLong", [])]⟩
      | .waits true => ⟨needs ++ [("deadline", .val .time)], outs ++ [("late", [])]⟩
    return (n, sig) :: if manner.waits? then sig.orReads names.kept n else []
  | _ => pure []
def bodies (names : Names) (l : List Item) : Except String (List RawBody) := l.filterMapM fun
  | .part n needs exits entry nodes apart =>
    return some ⟨n, ← readCtx names needs, ← exits.mapM fun (o, Γ) => return (o, ← readCtx names Γ), entry, nodes, apart⟩
  | _ => pure none
/-- The program so far, and the functions that have cells. -/
def progOf (names : Names) (l : List Item) : Except String RawProg := do
  let bodies ← bodies names l
  let threads := if bodies.any (·.apart) then l.findSome? fun | .threads n => some n | _ => none else none
  return { names, bodies, threads := threads.getD 4 }
def cellsOf (names : Names) (l : List Item) : Except String Ctx := l.filterMapM fun
  | .cell n _ t => return some (n, ← readTy names t)
  | _ => pure none

/-! ## The words -/

/-- Below an operation, and deeper than the line on which it stands. -/
def deeperFn : ParserFn := fun c s =>
  let indent (p : String.Pos.Raw) : Nat := Id.run do
    let line := (c.fileMap.toPosition p).line
    let mut at_ := c.fileMap.lineStart line; let mut n := 0
    while at_ < p && c.get at_ == ' ' do at_ := c.next at_; n := n + 1
    return n
  match c.savedPos? with
  | some p => if indent s.pos > indent p || (c.fileMap.toPosition p).line == (c.fileMap.toPosition s.pos).line then s else s.mkError "`|` deeper than its operation"
  | none => s
def deeper : Parser := { fn := deeperFn }
open PrettyPrinter in
@[combinator_formatter deeper] def deeper.formatter : Formatter := pure ()
open PrettyPrinter in
@[combinator_parenthesizer deeper] def deeper.parenthesizer : Parenthesizer := pure ()

declare_syntax_cat tsuStmt
syntax tsuValue := ident <|> num <|> str
syntax tsuArg := atomic(ident "=") tsuValue
syntax tsuBlock := sepByIndentSemicolon(tsuStmt)
syntax tsuArm := deeper " | " sepBy1(ident, " | ") " => " tsuBlock
syntax (name := tsuOp) withPosition(ident (tsuArg)* (tsuArm)*) : tsuStmt
/-- Shows what there is here. For whoever writes a program. -/
syntax (name := tsuHere) "?" : tsuStmt
syntax (name := tsuReturn) "return " ident : tsuStmt
syntax (name := tsuBreak) "break" : tsuStmt
syntax (name := tsuContinue) "continue" : tsuStmt
syntax (name := tsuRepeat) "repeat " tsuBlock : tsuStmt

/-- A type is one word. More is read as well, so that `typeOf` can say so at its place. -/
syntax tsuVar := ident " : " term
syntax tsuCtx := "(" tsuVar,* ")"
syntax tsuExit := ident (ppSpace tsuCtx)?
syntax tsuSig := ident (ppSpace tsuCtx)? " -> " sepBy1(tsuExit, " | ")
syntax (name := tsuState) (docComment)? "tsu " &"state " ident &" of " ident (" with " tsuVar)? : command
syntax (name := tsuPool) (docComment)? "tsu " &"pool " ident &" of " ident &" most " num : command
/-- A kind of inbox: what can be sent to it, and how much may lie in one. `NAME.open` makes one while the program runs. -/
syntax (name := tsuQueue) (docComment)? "tsu " &"queue " ident &" of " ident &" most " num : command
syntax (name := tsuCell) (docComment)? "tsu " &"cell " ident " : " term " := " term : command
syntax (name := tsuFn) (docComment)? "tsu " &"function " tsuSig (&" apart")? (&" reads " ident,+)? (&" writes " ident,+)? (&" steps " num)? " := " term : command
/-- Changes cells: `tsu update next -> ok (n : nat) of count := ok count (count + 1)`. All cells after `of` are changed at once, and in between nobody else sees them, whichever thread they are in. -/
syntax (name := tsuUpdate) (docComment)? "tsu " &"update " tsuSig &" of " ident,+ (&" reads " ident,+)? (&" steps " num)? " := " term : command
/-- The same, but the function may say `wait`: then nothing is changed, and the task sleeps until somebody has changed one of these cells. Then it is asked again.
`tsu updateWhen takeOne -> ok of free := if free > 0 then ok (free - 1) else wait`. With `reads` alone it only waits. -/
syntax (name := tsuUpdateWhen) (docComment)? "tsu " &"updateWhen " tsuSig (&" of " ident,+)? (&" reads " ident,+)? " := " term : command
/-- As `tsu updateWhen`, but not for ever: it needs `deadline : time` too, and has one more outcome, `late`. -/
syntax (name := tsuUpdateWhenBy) (docComment)? "tsu " &"updateWhenBy " tsuSig (&" of " ident,+)? (&" reads " ident,+)? " := " term : command
/-- Takes a library once more, with states of its own: `tsu use counts as shopCount`. With `with`, other libraries or
kinds of things take the place of those that it uses: `tsu use http as https with net as tlsServer, connection as served`. -/
syntax tsuInstead := ident " as " ident
syntax (name := tsuUse) (docComment)? "tsu " &"use " ident " as " ident (" with " tsuInstead,+)? : command
/-- Shows the types of all operations, or of one: `tsu help send`. -/
syntax (name := tsuHelp) "tsu " &"help" (ppSpace ident)? : command
syntax (name := tsuPart) (docComment)? "tsu " &"part " tsuSig (&" apart")? ppLine tsuBlock : command
/-- How many threads there are for what is done `apart`. It is 4 if nothing is said. -/
syntax (name := tsuThreads) (docComment)? "tsu " &"threads " num : command
/-- `tsu main` of this file, or of one that takes it, writes no `main`, but `tsuMain`. So a file for each way to build can say `tsu graph` or `tsu functions`. -/
syntax (name := tsuWithout) "tsu " &"without " &"main" : command
/-- Makes `main` of a program with `tsu without main`: the one that goes through its graph. It looks once more at what is in the program, as this file may take more than the other. -/
syntax (name := tsuByGraph) "tsu " &"graph" : command
syntax (name := tsuMain) (docComment)? "tsu " &"main" (ppSpace tsuCtx)? ppLine tsuBlock : command

/-! ## Names and types -/

/-- What Tsunagi itself has: operations, functions and types. -/
def isBuiltIn (s : String) : Bool :=
  (acts.map (·.1)).contains s || ((standard (T := [])).map (·.1)).contains s || (tyNames.lookup s).isSome
/-- How the graph calls something of a program or a library. If it begins like something of Tsunagi, it gets a mark, so that both
can be there: a new operation in Tsunagi takes no name away from anybody. -/
def stored (name : String) : String := match name.splitOn "." with
  | a :: rest => if isBuiltIn a then ".".intercalate ((a ++ "^") :: rest) else name
  | [] => name
/-- The name as it was written. -/
def written (s : String) : String := s.replace "^" ""
/-- A message without the marks. Where a name of the program has one, that of Tsunagi is written `Tsunagi.NAME`. -/
def unmarked (s : String) : String := Id.run do
  let s := s.replace "Tsunagi." ""
  let word (c : Char) := c.isAlphanum || c == '_' || c == '.' || c == '^'
  let mut words : List (List Char) := []
  for c in s.toList do words := match words with
    | (d :: w) :: rest => if word c && word d then (c :: d :: w) :: rest else [c] :: (d :: w) :: rest
    | _ => [[c]]
  let parts := words.reverse.map fun w => String.ofList w.reverse
  let head (w : String) := (w.splitOn ".").head!
  let marked := parts.filterMap fun w => let h := head w; if h.endsWith "^" && h.length > 1 then some (written h) else none
  -- Before `:` or `=` is the name of a value.
  return String.join <| parts.zipIdx.map fun (w, i) =>
    if marked.contains (head w) && ![some ":", some "="].contains parts[i + 1]? then "Tsunagi." ++ w
    else if marked.contains (written (head w)) then written w else w

def say {α : Type} (ref : Syntax) (e : Except String α) : CommandElabM α :=
  match e with | .ok a => pure a | .error e => throwErrorAt ref (unmarked e)

/-- Where a name could be, the nearest first, and then what is opened. -/
def wholeNames (x : Name) : CommandElabM (List Name) := do
  let rec up : Name → List Name | .str p s => .str p s :: up p | _ => [.anonymous]
  let opened := (← getOpenDecls).filterMap fun | .simple n _ => some n | _ => none
  return (up (← getCurrNamespace) ++ opened).map (· ++ x)
/-- What a name could mean here. **The nearest wins, and Tsunagi itself comes last.** `Tsunagi.send` is always that of Tsunagi. -/
def meanings (x : Name) : CommandElabM (List String) := do
  let own := (← wholeNames x).map fun n => stored (n.toString (escape := false))
  let plain := (if x.getRoot == `Tsunagi then x.replacePrefix `Tsunagi .anonymous else x).toString (escape := false)
  return own ++ if isBuiltIn plain then [plain] else []
def known : CommandElabM (List Item) := return (items.getState (← getEnv)).toList
def add (i : Item) : CommandElabM Unit := modifyEnv (items.addEntry · i)

def isBroken (name : String) : CommandElabM Bool := return (halfDone.getState (← getEnv)).contains name
def setBroken (name : String) : CommandElabM Unit := modifyEnv fun env => halfDone.modifyState env (name :: ·)
/-- If this fails, what has the name `x` is broken. -/
def orBroken (sig : TSyntax ``tsuSig) (act : CommandElabM Unit) : CommandElabM Unit :=
  try act catch e =>
    setBroken (stored (((← getCurrNamespace) ++ sig.raw[0].getId).toString (escape := false))); throw e

def newName (x : Ident) : CommandElabM String := do
  let name := ((← getCurrNamespace) ++ x.getId).toString (escape := false)
  if name.contains '^' then throwErrorAt x "'{name}' is not a name"
  if (← known).any fun | .type _ => false | i => i.name == stored name then throwErrorAt x "two things have the name '{name}'"
  return stored name

def typeName (x : Ident) : CommandElabM String := do
  let short := x.getId.toString (escape := false)
  let l ← known; let env ← getEnv
  let all ← liftCoreM <| try realizeGlobalConst x catch _ => pure []
  let builtIn := (← meanings x.getId).find? fun n => (tyNames.lookup n).isSome
  for n in ← meanings x.getId do if let some part := ofFuture ["future"] n then
    if l.any fun | .part p _ _ _ _ apart => apart && p == part | _ => false then return n
    if l.any fun | .part p .. | .fn p .. => p == part | _ => false then throwErrorAt x "`{written part}` is not `apart`, so it has no future"
  for n in ← meanings x.getId do if let some q := ofFuture ["inbox", "to"] n then
    if l.any fun | .queue p .. => p == q | _ => false then return n
  -- A function called `text` does not hide the type `text`.
  let all := if builtIn.isSome then all.filter fun n => ((env.find? n).map (·.type.isSort)).getD false else all
  let lean (n : Name) : CommandElabM String := do
    let full := (privateToUserName n).toString (escape := false)
    if full.contains '^' then throwErrorAt x "'{full}' is not a name"
    let full := stored full
    unless l.any fun | .type t => t == full | _ => false do add (.type full)
    return full
  for n in ← wholeNames x.getId do
    let s := stored (n.toString (escape := false))
    if l.any fun | .state t .. | .duty t .. => t == s | _ => false then return s
    if let some full := all.find? (privateToUserName · == n) then return ← lean full
  if let a :: b :: _ := all then throwErrorAt x "'{short}' can be {privateToUserName a} or {privateToUserName b}. Take another name, or write all of it"
  if let some full := all.head? then return ← lean full
  let some n := builtIn | throwErrorAt x "there is no type '{short}'. Built in are {", ".intercalate (tyNames.map (·.1))}"
  return n

/-- What stands where a type belongs. -/
def typeOf (t : Term) : CommandElabM String := do
  if t.raw.isIdent then
    let x : Ident := ⟨t.raw⟩
    let n ← typeName x
    -- Such as `List`, which is no type without another one.
    if let some i := (← getEnv).find? n.toName then if i.type.isForall then
      throwErrorAt t "'{x.getId}' needs more to be a type, and a type is one word here. Give the whole a name, such as `abbrev Names := List String`, and write that"
    return n
  throwErrorAt t "a type is one word here. Give this one a name before, `abbrev Name := {((t.raw.getSubstring? false false).map (·.toString)).getD "..."}`, and write that"

def readVar (s : TSyntax ``tsuVar) : CommandElabM (String × String) := match s with
  | `(tsuVar| $x:ident : $t:term) => return (x.getId.toString, ← typeOf t)
  | _ => throwUnsupportedSyntax
def showVars (l : Named') : String := ", ".intercalate (l.map fun (x, t) => s!"{x}: {t}")
def readVars (s : Option (TSyntax ``tsuCtx)) : CommandElabM String := match s with
  | none => return ""
  | some s => match s with
    | `(tsuCtx| ($vs,*)) => return showVars (← vs.getElems.toList.mapM readVar)
    | _ => throwUnsupportedSyntax
def readSig (s : TSyntax ``tsuSig) : CommandElabM (Ident × String × Named') := match s with
  | `(tsuSig| $x:ident $[$needs]? -> $[$outs]|*) => do
    let outs ← outs.toList.mapM fun (o : TSyntax ``tsuExit) => match o with
      | `(tsuExit| $o:ident $[$c]?) => return (o.getId.toString (escape := false), ← readVars c)
      | _ => throwUnsupportedSyntax
    return (x, ← readVars needs, outs)
  | _ => throwUnsupportedSyntax

/-! ## What a function must not use -/

/-- Modules that we trust like Lean itself. -/
def trusted (m : Name) : Bool := [`Init, `Std, `Lean, `Tsunagi].contains m.getRoot

/-- What is wrong with what this rests on. Lean keeps the axioms of theorems in other files too. -/
def badAxioms (n : Name) : CommandElabM (List String) := do
  return (← collectAxioms n).toList.filterMap fun a =>
    if [``propext, ``Classical.choice, ``Quot.sound].contains a then none
    else if a == ``sorryAx then some "it uses `sorry`"
    -- An axiom of its own for each time, such as `t._native.native_decide.ax_1_1`.
    else if a.components.contains `_native then some "it uses `native_decide`"
    else some s!"`{privateToUserName a}` is an `axiom`"

/-- Lean makes `T.ctorIdx` for each type `T`: the number of the constructor. It runs as `by_`, which reads that number in the
memory. That is no other thing, but only if both are what Lean makes: a program can write a `T.ctorIdx` of its own, or put
something else in the place of `by_`. So this looks at what they are, and not at names. -/
def readsTag (env : Environment) (n by_ : Name) : Bool := Id.run do
  let .str t "ctorIdx" := n | return false
  let some (.inductInfo i) := env.find? t | return false
  let some (.defnInfo d) := env.find? n | return false
  let some (.defnInfo m) := env.find? by_ | return false
  let rec inside : Nat → Expr → Option Expr
    | 0, e => some e
    | k + 1, .lam _ _ e _ => inside k e
    | _, _ => none
  let before := i.numParams + i.numIndices
  let some runs := inside (before + 1) m.value | return false
  let some says := inside (before + 1) d.value | return false
  let args := says.getAppArgs
  -- With one constructor, there may be no number in the memory.
  return i.numCtors > 1 && runs.isAppOfArity ``getObjTagNat 2 && runs.appArg! == .bvar 0 &&
    says.getAppFn.isConstOf (t ++ `casesOn) && args.size == before + 2 + i.numCtors && args[before + 1]! == .bvar 0 &&
    i.ctors.zipIdx.all fun (c, k) => match env.find? c with
      | some (.ctorInfo c) => inside c.numFields args[before + 2 + k]! == some (.lit (.natVal k))
      | _ => false

/-- **A function cannot get around the checks.** It must not use anything of the program that Lean would run in
another way than it was checked (`unsafe`, `implemented_by`, `extern`), or that is not proved (`sorry`,
`axiom`). Looks at all that it uses. `inside`: from within the file, where nothing is hidden. -/
partial def wrongIn (all : List Name) (todo : List Name) (inside : Bool := false) : CommandElabM (List String) := do
  let env ← getEnv
  let home (n : Name) := (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  let ours (n : Name) := ((home n).map trusted).getD false
  -- With `csimp`, Lean runs one thing in place of another, because of a theorem.
  let swaps := if inside then
      -- Without running anything of these files there is no state, only what each of them has written.
      (Lean.Compiler.CSimp.ext.ext.toEnvExtension.getState env).importedEntries.toList.flatMap fun l => l.toList.filterMap fun
        | .global e | .scoped _ e => if ours e.thmName then none else some e
    else (Lean.Compiler.CSimp.ext.getState env).map.fold (init := []) fun l _ e => if ours e.thmName then l else e :: l
  let mut seen : NameSet := {}; let mut out := []
  let mut todo := todo ++ swaps.flatMap fun e => [e.thmName, e.toDeclName]
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if n == ``sorryAx then out := "it uses `sorry`" :: out; continue
    if [``dbgTrace, ``dbgTraceVal, ``dbgTraceIfShared, ``dbgSleep, ``dbgStackTrace].contains n then out := s!"it uses `{n}`" :: out; continue
    if [``Outside.given, ``mainEnv, `Tsunagi.Fun.live, ``Prog.start, ``Prog.boot, `Tsunagi.Outside.mk, `Tsunagi.Place.mk].contains (privateToUserName n) then
      out := "it makes a place out of nothing. Take `outside`, and use `placeOf` or `Place.of`" :: out; continue
    if ours n then continue
    let short := privateToUserName n
    -- Functions of `tsu` in other files were looked at there.
    if (home n).isSome && all.contains short then continue
    let some info := env.find? n | continue
    if wasOriginallyTheorem env n then out := (← badAxioms n).reverse ++ out; continue
    let loop := n ++ `_unsafe_rec
    if let some by_ := Lean.Compiler.getImplementedBy? env n then if by_ != loop && !readsTag env n by_ then out := s!"`{short}` is `implemented_by` something else" :: out
    if isExtern env n then out := s!"`{short}` is `extern`" :: out
    if info.isUnsafe && !(n.getString! == "_unsafe_rec") then out := s!"`{short}` is `unsafe`" :: out
    if info matches .axiomInfo _ then
      let bad ← badAxioms n
      -- Not an axiom, but something that its file does not show, such as what `deriving Repr` makes. Lean wrote down what it is, so we look there.
      if bad.isEmpty && !inside then if let some m := home n then out := (← behind m n).reverse ++ out; continue
      out := (if !bad.isEmpty then bad.reverse else [s!"what `{short}` does cannot be seen here. Write `@[expose] public section` in the file {((home n).getD .anonymous)}"]) ++ out
    todo := info.getUsedConstantsAsSet.toList ++ (if env.contains loop then [loop] else []) ++ todo
  return out.reverse
where
  /-- What is wrong with `n`, seen with all that stands in the files, also what they do not show. -/
  behind (m n : Name) : CommandElabM (List String) := do
    if let some l := (← lookedAt.get)[n]? then return l
    -- Not with `loadExts`: that would run every `initialize` there.
    let whole ← importModules #[{ module := m, importAll := true }] {} (level := .private)
    let here ← getEnv
    setEnv whole
    let l ← try wrongIn all [n] true finally setEnv here
    lookedAt.modify (·.insert n l)
    return l

def checked (ref : Syntax) (n : Name) : CommandElabM Unit := do
  if (← get).messages.hasErrors then return
  let all := (← known).flatMap fun | .fn _ l .. => [l.toName ++ `run] | .cell _ l _ => [l.toName ++ `init] | _ => []
  for e in (← wrongIn all [n]).eraseDups do logErrorAt ref e

/-! ## Functions -/

/-- The Lean type of a value. -/
def valText (names : Names) : Ty → Except String String
  | .val v => .ok (match v with
    | .nat => "_root_.Nat" | .text => "_root_.String" | .bytes => "_root_.ByteArray"
    | .path => "{ b : _root_.ByteArray // _root_.Tsunagi.Core.safe b.data.toList = true }" | .ownFile => "{ s : _root_.String // _root_.Tsunagi.Core.isOwnFile s = true }"
    | .place => "_root_.Tsunagi.Place" | .outside => "_root_.Tsunagi.Outside"
    | .time => "_root_.Tsunagi.Time" | .address => "_root_.Tsunagi.Address" | .reason => "_root_.Tsunagi.Linux.Reason"
    | .texts => "_root_.List _root_.String" | .entries => "_root_.List _root_.Tsunagi.Linux.Entry" | .trust => "_root_.Tsunagi.Linux.Trust" | .identity => "_root_.Tsunagi.Linux.Identity" | .to _ => "_root_.Tsunagi.To" | .own i => "_root_." ++ written (names.types.getD i "?"))
  | .res r => .error s!"a function can only use values, and {showTy names (.res r)} is something open"
  | .duty i v => .error s!"only parts can have a {showTy names (.duty i v)}, not a function or a cell"
  | .later i => .error s!"only parts can have a {showTy names (.later i)}, not a function or a cell"
def parsed (kind : Name) (text : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) kind text with
  | .ok s => return s
  | .error e => throwError "{e}\nin {text}"
def term (text : String) : CommandElabM Term := return ⟨← parsed `term text⟩

def product (l : List String) : String := "(" ++ String.join (l.map (· ++ " × ")) ++ "_root_.Unit)"
def tuple' (l : List String) : String := "(" ++ String.join (l.map (· ++ ", ")) ++ "())"
def product' (results : List String) : String := if results.isEmpty then "_root_.Empty" else "(" ++ " ⊕ ".intercalate results ++ ")"
/-- The value `x` as number `i` of `n` possible ones. -/
def inject (n i : Nat) (x : String) : String :=
  match n, i with
  | 0, _ | 1, _ => x
  | _, 0 => s!"(_root_.Sum.inl {x})"
  | n + 1, i + 1 => s!"(_root_.Sum.inr {inject n i x})"
def lastPart (s : String) : String := (s.splitOn ".").getLast!
def underDot (x : String) (last : Name) : Name := (x.toName) ++ last

/-- Where a term speaks of `wait`. -/
def waitIn (t : Syntax) : Option Syntax := t.find? fun s => s.isIdent && s.getId == `wait
/-- `by_`: for a function that may wait, whether it has a deadline. -/
def addFn (stx : Syntax) (by_ : Option Bool := none) : CommandElabM Unit := do
  let `($[$_:docComment]? tsu function $sig:tsuSig $[apart%$apart]? $[reads $rs,*]? $[writes $ws,*]? $[steps $steps]? := $body:term) := stx | throwUnsupportedSyntax
  orBroken sig do
  let (x, needs, outs) ← readSig sig
  let name ← newName x
  let l ← known
  let cells (s : Option (Syntax.TSepArray `ident ",")) : CommandElabM (List String) := match s with
    | none => return []
    | some s => s.getElems.toList.mapM fun (c : Ident) => do
      let some n := (← meanings c.getId).find? fun n => l.any fun | .cell c .. => c == n | _ => false
        | throwErrorAt c "there is no cell '{c.getId}'"
      return n
  let reads ← cells rs; let writes ← cells ws
  if let some by_ := by_ then
    if reads.isEmpty && writes.isEmpty then throwErrorAt x "say for which cells it waits: `of` those that it changes, and `reads` those that it only looks at"
    if outs.any (·.1 == "wait") then throwErrorAt x "`wait` already says that it is too early. Take another name for this outcome"
    if (waitIn body).isNone then throwErrorAt x "this never waits. Write `wait` where it is too early, or make it a `tsu update`"
    if by_ then
      if outs.any (·.1 == "late") then throwErrorAt x "`late` is there already: it is what comes after the deadline"
      if (← say x (readCtx (← say x (namesOf l)) needs)).any (·.1 == "deadline") then throwErrorAt x "`deadline` is there already: it is how long this waits"
  let names ← say x (namesOf l)
  let cellTypes ← say x (cellsOf names l)
  let val (Γ : Ctx) := say x (Γ.mapM fun (y, t) => return (y, ← valText names t))
  let args ← val (← say x (readCtx names needs))
  let outTypes ← outs.mapM fun (o, Γ) => return (o, ← val (← say x (readCtx names Γ)))
  let cell (c : String) := do say x (return (written (lastPart c), ← valText names ((cellTypes.lookup c).getD (.val .nat))))
  let readTypes ← reads.mapM cell; let writeTypes ← writes.mapM cell
  let results := outTypes.map fun (_, Γ) => product (Γ.map (·.2))
  let some' (x : String) := if by_.isSome then s!"(_root_.Option.some {x})" else x
  let result := product [if by_.isSome then s!"(_root_.Option {product' results})" else product' results, product (writeTypes.map (·.2))]
  let mut inner := body
  if by_.isSome then
    -- It gives back the cells that it got, whatever their names mean by then. Written out at each place, and not once before: then nobody else has them where they are changed, and a table is not copied.
    let old ← writeTypes.toArray.mapM fun _ => return mkIdent (← liftCoreM <| mkFreshUserName `old)
    let value ← old.foldrM (fun o t => `(($o, $t))) (← `(()))
    let wait ← `(((_root_.Option.none, $value, ()) : $(← term result)))
    inner := ⟨← inner.raw.replaceM fun s => return if s.isIdent && s.getId == `wait then some wait else none⟩
    for (o, y, _) in old.toList.zip writeTypes do inner ← `(let $o := $(mkIdent (Name.mkSimple y)); $inner)
  for ((o, Γ), i) in outTypes.zipIdx.reverse do
    let all := Γ ++ writeTypes
    let vars := (List.range all.length).map (s!"x{·}")
    let value := tuple' [some' (inject outs.length i (tuple' (vars.take Γ.length))), tuple' (vars.drop Γ.length)]
    let value := if all.isEmpty then value else s!"fun {" ".intercalate vars} => {value}"
    let type := " → ".intercalate (all.map (·.2) ++ [result])
    inner ← `(let $(mkIdent (Name.mkSimple o)) : $(← term type) := $(← term value); $inner)
  let binders ← (args ++ readTypes ++ writeTypes).toArray.mapM fun (y, t) => do `(bracketedBinder| ($(mkIdent (Name.mkSimple y)) : $(← term t)))
  let steps := steps.map (·.getNat)
  if let some n := steps then
    let old := tuple' (writeTypes.map (·.1))
    let some' (x : String) := if outs.isEmpty then x else s!"(_root_.Sum.inl {x})"
    -- The outcomes give what one has without the limit. `tooLong` comes after them.
    inner ← `(_root_.Option.elim (_root_.Tsunagi.Work.within (show _root_.Tsunagi.Work $(← term result) from $inner) $(Lean.quote n))
      $(← term s!"(_root_.Sum.inr (), {old}, ())") $(← term s!"fun r => ({some' "r.1"}, r.2)"))
  let manner := match by_, steps with | some by_, _ => Manner.waits by_ | _, some n => .within n | _, _ => .plain
  let result := if steps.isSome then product [s!"({product' results} ⊕ _root_.Unit)", product (writeTypes.map (·.2))] else result
  if let some a := apart then
    unless reads.isEmpty && writes.isEmpty do throwErrorAt a "nobody else could use these cells for as long as this calculates. Give it what it needs as a value, and let a `tsu update` put in what comes back"
    -- A part with this function as its only node, so that a thread has something to do.
    let work := name ++ ".apart"
    let outs' := if steps.isSome then outs ++ [("tooLong", "")] else outs
    add (.fn work (written name) needs outs reads writes manner)
    add (.part name needs outs' "it" [⟨"it", work, [], outs'.map fun (o, _) => (o, s!"exit.{o}")⟩] true)
  else add (.fn name (written name) needs outs reads writes manner)
  elabCommand (← `(set_option linter.unusedVariables false in
    public def $(mkIdentFrom x (x.getId ++ `run)) $binders* : $(← term result) := $inner))
  if by_.isNone && (← get).messages.hasErrors then if let some w := waitIn body then
    unless (args ++ readTypes ++ writeTypes).any (·.1 == "wait") || outs.any (·.1 == "wait") do logErrorAt w "only `tsu updateWhen` and `tsu updateWhenBy` can `wait`"
  checked x ((← getCurrNamespace) ++ x.getId ++ `run)
@[command_elab tsuFn] def elabFn : CommandElab := fun stx => addFn stx
@[command_elab tsuUpdate] def elabUpdate : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu update $sig:tsuSig of $ws,* $[reads $rs,*]? $[steps $steps]? := $body:term) := stx | throwUnsupportedSyntax
  addFn (← `(tsu function $sig:tsuSig $[reads $rs,*]? writes $ws,* $[steps $steps]? := $body:term))
@[command_elab tsuUpdateWhen] def elabUpdateWhen : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu updateWhen $sig:tsuSig $[of $ws,*]? $[reads $rs,*]? := $body:term) := stx | throwUnsupportedSyntax
  addFn (← `(tsu function $sig:tsuSig $[reads $rs,*]? $[writes $ws,*]? := $body:term)) false
@[command_elab tsuUpdateWhenBy] def elabUpdateWhenBy : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu updateWhenBy $sig:tsuSig $[of $ws,*]? $[reads $rs,*]? := $body:term) := stx | throwUnsupportedSyntax
  addFn (← `(tsu function $sig:tsuSig $[reads $rs,*]? $[writes $ws,*]? := $body:term)) true

@[command_elab tsuCell] def elabCell : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu cell $x:ident : $t:term := $init:term) := stx | throwUnsupportedSyntax
  let name ← newName x; let type ← typeOf t
  let names ← say t (namesOf (← known))
  let lean ← say t (do valText names (← readTy names type))
  add (.cell name (written name) type)
  elabCommand (← `(public def $(mkIdentFrom x (x.getId ++ `init)) : $(← term lean) := $init))
  checked x ((← getCurrNamespace) ++ x.getId ++ `init)

/-- What a state or a pool can be made of. -/
def openType (t : Ident) : CommandElabM String := do
  let n ← typeName t
  if (ofFuture ["future"] n).isSome then throwErrorAt t "a future is not open in Linux. Only the task that has it can keep it"
  if (← known).any fun | .duty d _ => d == n | _ => false then throwErrorAt t "'{written n}' is not open in Linux. Only the task that has it can keep it"
  return n

@[command_elab tsuState] def elabState : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu state $x:ident of $t:ident $[with $f:tsuVar]?) := stx | throwUnsupportedSyntax
  let field ← match f with | some f => pure (showVars [← readVar f]) | none => pure ""
  let name ← newName x
  -- `nothing`, if there is no type of this name: then nothing is open, but it must be handed on all the same.
  let bare := t.getId == `nothing && (← try discard <| typeName t; pure false catch _ => pure true)
  let i ← if bare then pure (Item.duty name field) else do pure (Item.state name (← openType t) field)
  discard <| say t (namesOf ((← known) ++ [i])); add i

@[command_elab tsuPool] def elabPool : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu pool $x:ident of $t:ident most $n:num) := stx | throwUnsupportedSyntax
  let i := Item.pool (← newName x) (← openType t) n.getNat
  discard <| say t (namesOf ((← known) ++ [i])); add i

@[command_elab tsuQueue] def elabQueue : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu queue $x:ident of $t:ident most $n:num) := stx | throwUnsupportedSyntax
  unless 1 ≤ n.getNat && n.getNat ≤ 1000000 do throwErrorAt n "an inbox can have room for 1 to 1000000"
  let i := Item.queue (← newName x) (← typeOf ⟨t.raw⟩) n.getNat
  discard <| say t (namesOf ((← known) ++ [i])); add i

/-! ## Parts: from statements to nodes -/

structure Making where
  nodes : List RawNode := []
  /-- Where each node stands in the file. -/
  places : List (String × Syntax) := []
  /-- Each `?`, and the node that comes next. -/
  asked : List (Syntax × String) := []
abbrev Make := StateT Making CommandElabM

structure Where where
  outs : String → List (List String)
  exits : List String

/-- All that a macro makes stands at one place, that of the macro. So its statements get numbers, which `nodeName` finds in where they end. -/
partial def numbered (s : Syntax) : StateM Nat Syntax := do
  let .node info kind args := s | return s
  let args ← args.mapM numbered
  match kind == ``tsuOp, s.getHeadInfo? with
  | true, some (.synthetic pos _ canonical) =>
    let n ← modifyGet fun n => (n + 1, n + 1)
    return .node (.synthetic pos ⟨pos.byteIdx + n⟩ canonical) kind args
  | _, _ => return .node info kind args
def nodeName (s : Syntax) : CommandElabM String := do
  let p := (← getFileMap).toPosition (s.getPos?.getD 0)
  let number := match s.getHeadInfo? with | some (.synthetic pos last _) => s!"_{last.byteIdx - pos.byteIdx}" | _ => ""
  return s!"line{p.line}_{p.column}{number}"
def stmts (b : TSyntax ``tsuBlock) : Array (TSyntax `tsuStmt) := match b with
  | `(tsuBlock| $[$s]*) => s
  | _ => (b.raw[0].getSepArgs).map (⟨·⟩)

abbrev InPart := Option (String × Option String)
partial def first (s : TSyntax `tsuStmt) (loop : InPart) : CommandElabM String := do
  match s with
  | `(tsuStmt| return $x:ident) => return s!"exit.{x.getId.toString (escape := false)}"
  | `(tsuStmt| repeat $b) => match (stmts b).find? (fun s => !s.raw.isOfKind ``tsuHere) with
    | some s => first s none
    | none => throwErrorAt s "`repeat` needs lines below it"
  | `(tsuStmt| continue) => match loop with | some (b, _) => return b | none => throwErrorAt s "`continue` outside of `repeat`"
  | `(tsuStmt| break) => match loop with
    | some (_, some e) => return e
    | some (_, none) => throwErrorAt s "nothing says what comes after the `repeat`"
    | none => throwErrorAt s "`break` outside of `repeat`"
  | _ => nodeName s

/-- Outcomes with one `=>` stand on one line. A `| no` alone, with `| yes => ..` below it, looks as if `no` did nothing, but would do the same as `yes`. -/
def oneLine (l : List Ident) : Make Unit := do
  let map ← getFileMap
  let line (x : Ident) := (x.raw.getPos?.map fun p => (map.toPosition p).line).getD 0
  for (o, next) in l.zip l.tail do
    if line o != line next then
      throwErrorAt o "`| {o.getId}` has no `=>`, so it would do the same as `| {next.getId}` below it. If that is meant, write both on one line. If `{o.getId}` is to go on with what comes after, leave its line out"

mutual
/-- `after`: where it goes on at the end, if anything says so. Returns where the block begins. -/
partial def block (w : Where) (l : Array (TSyntax `tsuStmt)) (ref : Syntax) (after : Option String) (loop : InPart) : Make String := do
  let mut after := after
  let all := l; let l := all.filter fun s => !s.raw.isOfKind ``tsuHere
  for s in all do if s.raw.isOfKind ``tsuHere then
    let next := l.find? fun t => (t.raw.getPos?.getD 0) > (s.raw.getPos?.getD 0)
    let next ← match next with | some t => first t loop | none => pure (after.getD "")
    modify fun m => { m with asked := (s, next) :: m.asked }
  for i in (List.range l.size).reverse do
    let s := l[i]!
    let mut jumps := true
    match s with
    | `(tsuStmt| return $x:ident) =>
      let x' := x.getId.toString (escape := false)
      unless w.exits.contains x' do throwErrorAt x "there is no `{x'}` to return, only {if w.exits.isEmpty then "none: this ends with `finish` or `exit`, or goes on for ever" else ", ".intercalate w.exits}"
    | `(tsuStmt| break) | `(tsuStmt| continue) => pure ()
    | `(tsuStmt| repeat $b) =>
      let begin ← first s none
      discard <| block w (stmts b) b (some begin) (some (begin, after)); jumps := false
    | _ => jumps := (← op w s after loop)
    if jumps && i + 1 < l.size then throwErrorAt l[i + 1]! "this is never reached"
    after := some (← first s loop)
  match after with | some a => return a | none => throwErrorAt ref "there is nothing in it"
/-- Whether nothing comes after it. -/
partial def op (w : Where) (s : TSyntax `tsuStmt) (after : Option String) (loop : InPart) : Make Bool := do
  let `(tsuStmt| $x:ident $args:tsuArg* $arms:tsuArm*) := s | throwUnsupportedSyntax
  let some name := (← meanings x.getId).find? fun n => !(w.outs n).isEmpty
    | -- What is wrong was said there.
      if ← (← meanings x.getId).anyM fun n => isBroken n then throwAbortCommand
      for n in ← meanings x.getId do if let some p := ofFuture ["begin", "await", "forget"] n then
        if (← known).any fun | .part q _ _ _ _ apart => q == p && !apart | _ => false then
          throwErrorAt x "`{written p}` is not `apart`. Write `apart` after its outcomes, and another thread can do it meanwhile. With `{written p}.spawn` it goes on by itself, and nobody gets its outcome"
      throwErrorAt x "there is no operation, function or part '{x.getId}'{noReads x.getId}"
  if (name == "trustIn" || name == "identityIn") && !(← getEnv).header.moduleNames.contains `Tsunagi.Tls then
    throwErrorAt x "TLS is not in this program. Write `public import Tsunagi.Tls` at the beginning"
  -- Which form is meant depends on types, which are looked at later. It has the outcomes that are written here.
  let named := arms.toList.flatMap fun (a : TSyntax `Tsunagi.Core.tsuArm) => match a with
    | `(tsuArm| | $os:ident|* => $_) => os.getElems.toList.map (·.getId.toString (escape := false))
    | _ => []
  let outs := ((w.outs name).find? fun l => named.all l.contains).getD (w.outs name).head!
  let args ← args.toList.mapM fun (a : TSyntax ``tsuArg) => match a with
    | `(tsuArg| $y:ident = $v:tsuValue) => do
      let v ← match v with
        | `(tsuValue| $v:ident) => pure (Arg.var (v.getId.toString (escape := false)))
        | `(tsuValue| $v:num) => pure (.nat v.getNat)
        | `(tsuValue| $v:str) => pure (.text v.getString)
        | _ => throwUnsupportedSyntax
      return (y.getId.toString (escape := false), v)
    | _ => throwUnsupportedSyntax
  for (a, i) in args.zipIdx do if (args.take i).any (·.1 == a.1) then throwErrorAt s "`{a.1}` is there twice"
  let mut next : List (String × String) := []
  for a in arms do
    let `(tsuArm| | $os:ident|* => $b) := a | throwUnsupportedSyntax
    let os := os.getElems
    oneLine os.toList
    for o in os do
      let o' := o.getId.toString (escape := false)
      unless outs.contains o' do throwErrorAt o "`{x.getId}` has no outcome `{o'}`, only {", ".intercalate outs}"
      if (next.lookup o').isSome then throwErrorAt o "`{o'}` is there twice"
    let to ← block w (stmts b) a after loop
    next := next ++ os.toList.map fun o => (o.getId.toString (escape := false), to)
  let rest := outs.filter fun o => (next.lookup o).isNone
  if rest.length > 1 then throwErrorAt x "the outcomes {", ".intercalate rest} of `{x.getId}` have no `|` line. Only one may go on with the next line"
  for o in rest do match after with
    | some a => next := next ++ [(o, a)]
    | none => throwErrorAt x "nothing says what comes after this. A part ends with `return NAME`, a task with `finish`"
  let node ← nodeName s
  modify fun m => { m with nodes := ⟨node, name, args, outs.map fun o => (o, (next.lookup o).getD "")⟩ :: m.nodes, places := (node, s) :: m.places }
  return outs.isEmpty
end

/-- `line12_5` in a message as `line 12`, and so `line12_5_3`. -/
def readable (s : String) : String :=
  match (unmarked s).splitOn "line" with
  | [] => s
  | a :: rest => a ++ String.join (rest.map fun r =>
    let n := (r.takeWhile Char.isDigit).toString
    let more := (r.drop n.length).toString
    if n.isEmpty || !more.startsWith "_" then "line" ++ r
    else
      let more := ((more.drop 1).dropWhile Char.isDigit).toString
      s!"line {n}" ++ if more.startsWith "_" then ((more.drop 1).dropWhile Char.isDigit).toString else more)

def addPart (x : Syntax) (name needs : String) (exits : Named') (b : TSyntax ``tsuBlock) (apart : Bool := false) : CommandElabM Unit := do
  -- With a mistake inside, its type is right all the same. So what uses it is looked at as if it were whole.
  let half : CommandElabM Unit := do unless name == "main" do setBroken name; add (.part name needs exits "" [] apart)
  try whole half catch e => half; throw e
where whole (half : CommandElabM Unit) : CommandElabM Unit := do
  let b : TSyntax ``tsuBlock := ⟨((numbered b).run 0).1⟩
  let l ← known
  let names ← say x (namesOf l)
  let prog ← say x (progOf names l)
  let sigs := prog.sigs ((standard (T := [])).map (fun (n, f) => (n, f.sig)) ++ (← say x (fnSigs names l)))
  let w : Where := ⟨fun n => (sigs.filter (·.1 == n)).map fun (_, s) => s.outs.map (·.1), exits.map (·.1)⟩
  let (entry, made) ← (block w (stmts b) b none none).run {}
  let item := Item.part name needs exits entry made.nodes apart
  let some body := (← say x (bodies names [item])).head? | return
  let found := body.infer sigs (showTy names)
  for (s, n) in made.asked do
    logInfoAt s (match found.ctxs[n]? with
      | some Γ => if Γ.isEmpty then "nothing" else unmarked (showCtx names Γ)
      | none => if n.startsWith "exit." then s!"it goes to `return {n.drop 5}`" else "nothing comes here")
  let problems := found.problems ++ RawProg.strangers { names, bodies := [body] } ++ if apart then prog.wrongApart body else []
  for p in problems do
    -- The first node that the message names is where it is.
    let place := (made.places.filterMap fun (n, s) => match p.splitOn n with | a :: _ :: _ => some (a.length, s) | _ => none)
      |>.foldl (init := none) fun best (k, s) => match best with | some (k', s') => if k < k' then some (k, s) else some (k', s') | none => some (k, s)
    let text := match place, p.splitOn ": " with
      | some _, first :: rest => if first.startsWith "part " then ": ".intercalate rest else p
      | _, _ => p
    logErrorAt ((place.map (·.2)).getD x) (readable text)
  if problems.isEmpty then add item else half

/-- Another prefix for what belongs to a library, and `instead` for what it uses. Lean types stay as they are, also those of a library that
another one takes the place of, unless that has one of the same name: `lean` are all that there are. -/
def Item.copy (lean own : List String) (old new : String) (instead : List (String × String)) : Item → Item :=
  let move (s : String) := if own.contains s then new ++ (s.drop old.length).toString else
    match instead.find? fun (a, _) => s == a || s.startsWith (a ++ ".") with
    | some (a, b) => b ++ (s.drop a.length).toString
    | none => s
  -- Also `lib.shrink.future`, if `lib.shrink` moves, and `lib.orders.to`.
  let move (s : String) := match ofFuture ["future", "inbox", "to"] s with | some p => if own.contains p then s!"{move p}.{lastPart s}" else move s | none => move s
  let types (s : String) := ", ".intercalate ((s.splitOn ", ").map fun v => match v.splitOn ": " with
    | [x, t] => s!"{x}: {if lean.contains t && !lean.contains (move t) then t else move t}"
    | _ => v)
  let outs (l : Named') := l.map fun (o, c) => (o, types c)
  fun
  | .type n => .type n
  | .state n b f => .state (move n) (move b) (types f)
  | .duty n f => .duty (move n) (types f)
  | .pool n o m => .pool (move n) (move o) m
  | .queue n t m => .queue (move n) (if lean.contains t && !lean.contains (move t) then t else move t) m
  | .cell n l t => .cell (move n) l t
  | .fn n l i o r w s => .fn (move n) l (types i) (outs o) (r.map move) (w.map move) s
  | .threads n => .threads n
  | .part n i o e nodes apart => .part (move n) (types i) (outs o) e (nodes.map fun x =>
      let state := lastPart x.op
      let base := (x.op.dropEnd (state.length + 1)).toString
      { x with op := if own.contains base then s!"{move base}.{state}" else move x.op }) apart

@[command_elab tsuUse] def elabUse : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu use $old:ident as $new:ident $[with $ws,*]?) := stx | throwUnsupportedSyntax
  let l ← known
  let some lib := (← meanings old.getId).find? fun n => l.any (·.name.startsWith (n ++ ".")) | throwErrorAt old "there is no library '{old.getId}'"
  let name ← newName new
  if l.any (·.name.startsWith (name ++ ".")) then throwErrorAt new "there is a library '{written name}' already"
  let mine := l.filter fun i => i.name.startsWith (lib ++ ".") && !(i matches .type _)
  let instead ← ((ws.map (·.getElems.toList)).getD []).mapM fun (w : TSyntax ``tsuInstead) => match w with
    | `(tsuInstead| $a:ident as $b:ident) => do
      let library (x : Ident) := return (← meanings x.getId).find? fun n => l.any (·.name.startsWith (n ++ "."))
      match ← library a, ← library b with
      | some a, some b => return (a, b)
      | some _, none => throwErrorAt b "there is no library '{b.getId}'"
      | none, _ => return (← typeName a, ← typeName b)
    | _ => throwUnsupportedSyntax
  for i in mine do
    let bad ← isBroken i.name
    let i := i.copy (l.filterMap fun | .type n => some n | _ => none) (mine.map (·.name)) lib name instead
    -- With other things in their place, it may not fit any more.
    if bad then setBroken i.name
    if let .part n needs exits entry nodes apart := i then unless bad || instead.isEmpty do
      let l ← known
      let names ← say new (namesOf l)
      let prog ← say new (progOf names l)
      let sigs := prog.sigs ((standard (T := [])).map (fun (n, f) => (n, f.sig)) ++ (← say new (fnSigs names l)))
      let some body := (← say new (bodies names [.part n needs exits entry nodes apart])).head? | continue
      for p in (body.infer sigs (showTy names)).problems ++ RawProg.strangers { names, bodies := [body] } ++ (if apart then prog.wrongApart body else []) do throwErrorAt new "with that, it does not fit: {readable p}"
    add i

@[command_elab tsuPart] def elabPart : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu part $sig:tsuSig $[apart%$apart]? $b:tsuBlock) := stx | throwUnsupportedSyntax
  orBroken sig do
  let (x, needs, exits) ← readSig sig
  -- `never` is no outcome: whoever calls this has nothing to say about what comes after it.
  let never := exits.map (·.1) == ["never"]
  if never && !(exits.all (·.2.isEmpty)) then throwErrorAt x "what never returns gives nothing back"
  if let (true, some a) := (never, apart) then throwErrorAt a "nobody waits for what never returns, so it needs no `apart`. `{written x.getId.toString}.spawn` begins it, and it goes on wherever there is time"
  addPart x (← newName x) needs (if never then [] else exits) b apart.isSome

@[command_elab tsuThreads] def elabThreads : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu threads $n:num) := stx | throwUnsupportedSyntax
  unless 1 ≤ n.getNat && n.getNat ≤ 1000 do throwErrorAt n "there can be 1 to 1000 threads"
  if (← known).any (· matches .threads _) then throwErrorAt stx "the number of threads was said already"
  add (.threads n.getNat)

@[command_elab tsuHelp] def elabHelp : CommandElab := fun stx => do
  let `(tsu help%$h $[$x]?) := stx | throwUnsupportedSyntax
  let l ← known
  let names ← say h (namesOf l)
  let prog ← say h (progOf names l)
  let sigs := (prog.sigs ((standard (T := [])).map (fun (n, f) => (n, f.sig)) ++ (← say h (fnSigs names l)))).eraseDups
  let sigs ← match x with
    | none => pure sigs
    | some x => do
      let sigs := match (← meanings x.getId).find? fun n => sigs.any (·.1 == n) with | some n => sigs.filter (·.1 == n) | none => []
      if sigs.isEmpty then throwErrorAt x "there is no operation, function or part '{x.getId}'{noReads x.getId}"
      pure sigs
  let vars (Γ : Ctx) := if Γ.isEmpty then "" else s!" ({showCtx names Γ})"
  logInfoAt h (unmarked ("\n".intercalate (sigs.map fun (n, s) => s!"{n}{vars s.needs} -> {" | ".intercalate (s.outs.map fun (o, Γ) => o ++ vars Γ)}{if let (some _, some part) := (x, ofFuture ["spawn"] n) then s!". {prog.whereTo part}" else ""}")))

/-- Whether a file has an `initialize`. Lean does not tell this to files that import it, so we look at all that
Lean wrote about the file. -/
def beginsEarly (m : Name) : IO Bool := do
  let file ← findOLean m
  let parts := #[file, file.addExtension "server", file.addExtension "private"]
  for p in parts do unless ← p.pathExists do throw (.userError s!"{p} is missing, so nobody can tell whether {m} has an `initialize`")
  return (← readModuleDataParts parts).any fun (d, _) => d.entries.any fun (n, l) =>
    (n == regularInitAttr.ext.name || n == builtinInitAttr.ext.name) && !l.isEmpty

/-- What comes after `tsu main` is not looked at any more, so nothing may. -/
initialize addLinter { run := fun stx => do
  if (items.getEntries (← getEnv)).any (·.name == "main") then
    unless [``tsuMain, `Tsunagi.log.tsuLogged, ``tsuHelp, ``Command.end, ``Command.eoi].contains stx.getKind do
      logErrorAt stx "write this before `tsu main`, which has to be the last" }

/-! ## The program -/

/-- Without the queues that nothing here speaks of. One of them can only speak of those before it. -/
def usedQueues (l : List Item) : List Item :=
  let types (s : String) := (s.splitOn ", ").map fun v => (v.splitOn ": ").getLast!
  let said : Item → List String
    | .part _ needs exits _ nodes _ => (needs :: exits.map (·.2)).flatMap types ++ nodes.map (·.op)
    | .fn _ _ needs outs .. => (needs :: outs.map (·.2)).flatMap types
    | .state _ base field => base :: types field
    | .duty _ field => types field
    | .pool _ of _ | .queue _ of _ => [of]
    | .cell _ _ type => [type]
    | .type _ | .threads _ => []
  let all := (l.filter fun i => !(i matches .queue ..)).flatMap said
  (l.foldr (init := (all, [])) fun i (all, out) => match i with
    | .queue n .. => if all.any (·.startsWith (n ++ ".")) then (said i ++ all, i :: out) else (all, out)
    | _ => (all, i :: out)).2
/-- What `main` uses. The rest of the libraries stays outside. -/
def reached (l : List Item) : List Item := Id.run do
  let mut have_ : List String := []; let mut todo := ["main"]
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if have_.contains n then continue
    have_ := n :: have_
    match l.find? (fun i => i.name == n && !(i matches .type _)) with
    | some (.part _ needs exits _ nodes _) =>
      let types := (needs :: exits.map (·.2)).flatMap fun s => (s.splitOn ", ").filterMap fun v => ofFuture ["future"] v |>.map fun v => (v.splitOn ": ").getLast!
      todo := nodes.flatMap (fun n => n.op :: (ofFuture ["spawn", "begin", "await", "forget", "orRead"] n.op).toList) ++ types ++ todo
    | some (.fn _ _ _ _ r w _) => todo := r ++ w ++ todo
    | _ => pure ()
  return usedQueues (l.filter fun i => match i with | .part .. | .fn .. | .cell .. => have_.contains i.name | _ => true)


def ctxText (Γ : Ctx) : String := "[" ++ ", ".intercalate (Γ.map fun (x, t) => s!"({quote x}, {reprStr t})") ++ "]"

/-- What it is called with itself, and how many outcomes it says itself. The others come from Tsunagi. -/
def Manner.own (m : Manner) (sig : Sig) : List String × Nat :=
  let by_ := m matches .waits true
  ((List.range (if by_ then sig.needs.length - 1 else sig.needs.length)).map (s!"a{·}"), if by_ then sig.outs.length - 1 else sig.outs.length)
/-- Outcome `i` of `outs`, as the function gives it. With `steps` its own are together on the left, and `tooLong` is on the right. -/
def Manner.inject (m : Manner) (outs i : Nat) (x : String) : String :=
  if m matches .within _ then (if i + 1 < outs then s!"(_root_.Sum.inl {Tsunagi.Core.inject (outs - 1) i x})" else s!"(_root_.Sum.inr {x})") else Tsunagi.Core.inject outs i x
/-- From what the function gives to what Tsunagi takes: `each` is the pattern of an outcome and its value. -/
def Manner.arms (m : Manner) (outs : Nat) (each : Nat → String × String) (new after : String) : List String :=
  if m.waits? then (List.range outs).map (fun i => let (p, v) := each i; s!" | (_root_.Option.some {p}, {new}) => (_root_.Option.some {v}, {after})") ++ [s!" | (_root_.Option.none, {new}) => (_root_.Option.none, {after})"]
  else (List.range outs).map fun i => let (p, v) := each i; s!" | ({p}, {new}) => ({v}, {after})"
def Manner.kind (m : Manner) : String := if m.waits? then "When" else "Fn"
/-- The fields after `plain`. -/
def Manner.more (m : Manner) (sig : Sig) (reads writes : List String) : String :=
  let bits (l : List String) := s!"({cellBits l} : _root_.UInt64)"
  if m.waits? then
    let late := if m matches .waits true then s!"fun {tuple' ((List.range (sig.needs.length - 1)).map (s!"_d{·}") ++ [s!"d{sig.needs.length - 1}"])} => _root_.Option.some (_root_.Tsunagi.Time.ms d{sig.needs.length - 1}, ⟨{sig.outs.length - 1}, ()⟩)" else "fun _ => _root_.Option.none"
    s!"{bits writes}, {bits (reads ++ writes)}, {late}"
  else bits writes
/-- A function of the program, as the graph wants it. -/
def wrapped (cells : Ctx) (sig : Sig) (name lean : String) (reads writes : List String) (manner : Manner) : String :=
  let vars (p : String) (n : Nat) := (List.range n).map (s!"{p}{·}")
  let (a, outs) := manner.own sig; let r := vars "r" reads.length; let w := vars "w" writes.length
  let call := " ".intercalate (s!"_root_.{(underDot lean `run)}" :: a ++ r ++ w)
  let arms := manner.arms outs (fun i => (manner.inject outs i "g", s!"⟨{i}, g⟩")) (tuple' (vars "n" writes.length) ++ ", ()") (tuple' (r ++ vars "n" writes.length))
  let arms := arms.map (·.replace ", ()) => " ", _) => ")
  s!"({quote name}, (⟨⟨{ctxText sig.needs}, [{", ".intercalate (sig.outs.map fun (o, Γ) => s!"({quote o}, {ctxText Γ})")}]⟩, {
    ctxText ((reads ++ writes).map fun c => (c, (cells.lookup c).getD (.val .nat)))}, fun {tuple' (a ++ vars "_d" (sig.needs.length - a.length))} {tuple' (r ++ w)} => match {call} with{String.join arms}, rfl, {manner.more sig reads writes}⟩ : _root_.Tsunagi.Core.{manner.kind} tsuTypes))"

@[command_elab tsuWithout] def elabWithout : CommandElab := fun _ => do
  elabCommand (← `(public def $(mkIdent `_root_.tsuWithoutMain) : _root_.Unit := ()))
/-- What would be in the program, or done by it, without anybody having looked at it. For the file that makes `main`, since only that takes all others. -/
def onlyChecked (ref : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  unless env.header.isModule do throwErrorAt ref "write `module` in the first line of the file. Without it, all of Lean would be in the program"
  let early := "It would do things before the program begins, and nobody checks them"
  for m in env.header.moduleNames do
    unless trusted m do if ← beginsEarly m then throwErrorAt ref "the file {m} has an `initialize`. {early}"
  for a in [regularInitAttr, builtinInitAttr] do
    unless (a.ext.getState env).2.isEmpty do throwErrorAt ref "this file has an `initialize`. {early}"
/-- The same for a file that comes after `tsu main`. -/
def canMakeMain (ref : Syntax) : CommandElabM Unit := do
  onlyChecked ref
  if (← getEnv).contains `main then throwErrorAt ref "there is a `main` already. Write `tsu without main` before `tsu main`, so that this can make it"
  unless (← known).any (·.name == "main") do throwErrorAt ref "there is no `tsu main` in the files that this one takes"
/-- For the file that makes `main`: libuv, which the runtime of Lean has for `Std.Async`, does not begin, see `runtime.c`. If something in the program takes it, all stays as it is.
What only Lean itself needs while it reads the file is not in the program, and does not count. -/
def withoutLibuv : CommandElabM Unit := do
  unless (← getEnv).header.modules.any fun m => (`Std.Internal.UV).isPrefixOf m.module && m.irPhases != .comptime do
    elabCommand (← `(@[export $(mkIdent `tsunagi_without_libuv)] public def $(mkIdent `_root_.Tsunagi.Core.noLibuv) (x : _root_.Unit) : _root_.Unit := x))
@[command_elab tsuByGraph] def elabByGraph : CommandElab := fun stx => do
  canMakeMain stx
  elabCommand (← `(public def $(mkIdent `_root_.main) : _root_.IO _root_.UInt32 := $(mkIdent `_root_.tsuMain)))
  withoutLibuv
@[command_elab tsuMain] def elabMain : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu main%$x $[$needs]? $b:tsuBlock) := stx | throwUnsupportedSyntax
  onlyChecked x
  let needs ← readVars needs
  unless ["", "outside: outside"].contains needs do throwErrorAt x "`main` can only ask for `(outside : outside)`"
  addPart x "main" needs [] b
  let l := reached (← known)
  unless l.any (·.name == "main") do return
  if ← l.anyM fun i => isBroken i.name then return
  let names ← say x (namesOf l); let fns ← say x (fnSigs names l); let cells ← say x (cellsOf names l)
  let p ← say x (progOf names l)
  let (problems, _) := p.problems ((standard (T := [])).map (fun (n, f) => (n, f.sig)) ++ fns)
  for e in problems do logErrorAt x (readable e)
  unless problems.isEmpty do return
  unless (readProg p.text).toOption == some p do throwErrorAt x "the graph would not come back from its text"
  let types ← term s!"[{", ".intercalate (names.types.map ("_root_." ++ written ·))}]"
  let wraps (waits : Bool) := return (← l.filterMapM fun
    | .fn n l _ _ reads writes m => if m.waits? == waits then return some (← term (wrapped cells ((fns.lookup n).getD ⟨[], []⟩) n l reads writes m)) else pure none
    | _ => pure none).toArray
  let own ← wraps false; let whens ← wraps true
  let init ← term (tuple' (l.filterMap fun | .cell _ l _ => some s!"_root_.{underDot l `init}" | _ => none))
  let t := mkIdent `tsuTypes
  elabCommand (← `(public abbrev $t : _root_.Tsunagi.Core.Types := $types))
  -- With names of their own, so that tests can look at them.
  let g := mkIdent `tsuGraph; let f := mkIdent `tsuFunctions
  elabCommand (← `(public def $g : _root_.String := $(Syntax.mkStrLit p.text)))
  elabCommand (← `(public def $f : _root_.List (_root_.String × _root_.Tsunagi.Core.Fn $t) := [$own,*]))
  let w := mkIdent `tsuWhens
  elabCommand (← `(public def $w : _root_.List (_root_.String × _root_.Tsunagi.Core.When $t) := [$whens,*]))
  let name := if (← getEnv).contains `tsuWithoutMain then `tsuMain else `main
  elabCommand (← `(public def $(mkIdent name) : _root_.IO _root_.UInt32 :=
    _root_.Tsunagi.Core.serveText $t $f $w $(← term (ctxText cells)) $init $g))
  if name == `main then withoutLibuv
end Tsunagi.Core
end
