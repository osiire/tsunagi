module
public import Tsunagi.Syntax
public import Tsunagi.Data.JsonShape
public meta import Tsunagi.Syntax
public meta import Tsunagi.Data.JsonShape
public meta import Lean.Elab.Command
public meta import Lean.Structure
/-! `tsu json Order` says how the type `Order` stands in JSON. From this one line come what writes it, what reads it, the type for TypeScript, and the proof that what was written is read as the same again. So they cannot differ. -/

public meta section
namespace Tsunagi.json
open Lean Elab Command Meta

syntax tsuCalled := ident " as " str
/-- `tsu json Order` for a `structure`, or for an `inductive` whose values are only words. `tsu json Order as "AdminOrder" with id as "orderId"` gives it another name in TypeScript, and other names to what is in it. -/
syntax (name := tsuJson) (docComment)? "tsu " &"json " ident (" as " str)? (" with " tsuCalled,+)? : command

@[command_elab tsuJson] def elabJson : CommandElab := fun stx => do
  let `($[$_:docComment]? tsu json $t:ident $[as $as_:str]? $[with $ws,*]?) := stx | throwUnsupportedSyntax
  let type ← liftCoreM (realizeGlobalConstNoOverloadWithInfo t)
  let env ← getEnv
  let some (.inductInfo info) := env.find? type | throwErrorAt t "'{t.getId}' is no `structure` and no `inductive`"
  unless info.type.isSort && info.numIndices == 0 do throwErrorAt t "'{t.getId}' needs something to be a type. Only a type that is whole can have a form in JSON"
  let called := match as_ with | some s => s.getString | none => (privateToUserName type).getString!
  unless isPlainName called do throwErrorAt ((as_.map (·.raw)).getD t) "'{called}' cannot be a name in TypeScript. Give it another one: `tsu json {t.getId} as \"..\"`"
  let isObject := isStructure env type
  let names : List Name := if isObject then (getStructureFieldsFlattened env type (includeSubobjectFields := false)).toList else info.ctors.map fun c => .mkSimple c.getString!
  if names.isEmpty then throwErrorAt t "there is nothing in '{t.getId}'"
  let mut others : List (Name × String) := []
  for (w : TSyntax ``tsuCalled) in (match ws with | some ws => ws.getElems.toList | none => []) do
    let `(tsuCalled| $x:ident as $s:str) := w | throwUnsupportedSyntax
    unless names.contains x.getId do throwErrorAt x "there is no '{x.getId}' in '{t.getId}'. There are {", ".intercalate (names.map (·.toString (escape := false)))}"
    if (others.lookup x.getId).isSome then throwErrorAt x "'{x.getId}' is there twice"
    others := (x.getId, s.getString) :: others
  let words := names.map fun n => (others.lookup n).getD (n.toString (escape := false))
  for (w, i) in words.zipIdx do if (words.take i).contains w then throwErrorAt t "two things in '{t.getId}' would be \"{w}\" in JSON. Give one of them another name: `with {names[i]!} as \"..\"`"
  let whole : Term := mkIdent (`_root_ ++ type)
  let own (s : Name) := mkIdentFrom t (`_root_ ++ type ++ s)
  let quotedWords : Array Term := (words.map fun w => (quote w : Term)).toArray
  if isObject then
    let mut types : Array Term := #[]
    for f in names do
      let some from_ := findField? env type f | throwErrorAt t "'{f}' cannot be read"
      let some field := getFieldInfo? env from_ f | throwErrorAt t "'{f}' cannot be read"
      types := types.push (← liftTermElabM do
        let β ← instantiateForall (← inferType (mkConst field.projFn)) #[← mkFreshExprMVar (mkConst from_)]
        let β ← instantiateMVars β
        if β.hasExprMVar then throwErrorAt t "what '{f}' is hangs on what is before it. That has no form in JSON"
        if ← isProp β then throwErrorAt t "'{f}' is a proof, and has no form in JSON. Make an instance of `json.Shape {t.getId}`"
        unless (← try synthInstance? (← mkAppM ``Shape #[β]) catch _ => pure none).isSome do
          let itself := (β.find? (·.isConstOf type)).isSome
          throwErrorAt t "'{f}' is {β}, and nothing says what that is in JSON. {if itself then "A type that has itself inside cannot have a form here yet" else "Say `tsu json` for what is in it, before this one"}"
        PrettyPrinter.delab β)
    let fields : Array Ident := names.toArray.map mkIdent
    let xs : Array Ident := (Array.range names.length).map fun i => mkIdent (.mkSimple s!"x{i}")
    let l := mkIdent `l; let path := mkIdent `path; let a := mkIdent `a
    let gets : Array Term := names.toArray.map fun f => ⟨mkIdent (`a ++ f)⟩
    let mut read ← `(Except.ok (fun $xs* => ({ $[$fields:ident := $xs],* } : $whole)))
    for (β, w) in types.zip quotedWords do read ← `(Tsunagi.json.both $read (Tsunagi.json.member $β $path $l $w))
    elabCommand (← `(instance $(own `jsonShape):ident : Tsunagi.json.Shape $whole where
      ty := .object $(quote called) [$[($quotedWords, Tsunagi.json.Shape.ty $types)],*]
      write := fun $a:ident => .object [$[($quotedWords, Tsunagi.json.Shape.write $gets)],*]
      read := fun $path:ident j => match j with | .object $l => $read | _ => Tsunagi.json.problem $path "must be an object"))
    -- Not for one with something in it that need not come back as the same, such as `Option json.Value`.
    let same ← liftTermElabM do types.allM fun β => do
      let β ← Term.elabType β
      return (← try synthInstance? (← mkAppOptM ``Same #[β, none]) catch _ => pure none).isSome
    if same then elabCommand (← `(instance $(own `jsonSame):ident : Tsunagi.json.Same $whole := ⟨fun path a => by
      simp only [Tsunagi.json.Shape.read, Tsunagi.json.Shape.write]
      repeat rw [Tsunagi.json.member_same (by simp [List.lookup]; rfl)]
      rfl⟩))
  else
    for c in info.ctors do
      let some (.ctorInfo c') := env.find? c | throwErrorAt t "'{c}' cannot be read"
      if c'.numFields > 0 then throwErrorAt t "'{c.getString!}' has values in it. Only an `inductive` whose values are words alone can have a form here yet"
    let ctors : Array Ident := info.ctors.toArray.map fun c => mkIdent (`_root_ ++ c)
    let must := s!"must be one of {", ".intercalate (words.map quoted)}"
    elabCommand (← `(instance $(own `jsonShape):ident : Tsunagi.json.Shape $whole where
      ty := .oneOf $(quote called) [$quotedWords,*]
      write a := .text (match a with $[| $ctors => $quotedWords]*)
      read path j := match j with $[| .text $quotedWords => .ok $ctors]* | _ => Tsunagi.json.problem path $(quote must)))
    elabCommand (← `(instance $(own `jsonSame):ident : Tsunagi.json.Same $whole := ⟨fun path a => by cases a <;> rfl⟩))
  elabCommand (← `(instance $(own `jsonNotNull):ident : Tsunagi.json.NotNull $whole := ⟨fun _ => nofun⟩))
  -- What has such a name already, such as a constructor `read`, keeps it. Then there is still `json.Shape.read`.
  let free (s : Name) := !(env.contains (type ++ s))
  if free `json then elabCommand (← `(/-- as JSON -/ def $(own `json) (a : $whole) : Tsunagi.json.Value := Tsunagi.json.Shape.write a))
  if free `read then elabCommand (← `(/-- of JSON, or all that is wrong with it -/ def $(own `read) (j : Tsunagi.json.Value) : Except (List String) $whole := Tsunagi.json.Shape.read [] j))
  if free `typescript then elabCommand (← `(/-- the type for TypeScript, with all that are in it -/ def $(own `typescript) : Except String String := Tsunagi.json.typescript [Tsunagi.json.Shape.ty $whole]))

end Tsunagi.json
end
