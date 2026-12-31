module
public import Tsunagi
/-! `mirror FROM TO` makes TO a copy of the directory FROM. It copies what is new or has changed (another size, or changed
later than the copy), also hidden files, and who may read and run them. It removes nothing, and says how many links and
other things it has left out. Whoever looks at a file meanwhile sees the old one or the new one. -/

public section
open Tsunagi

/-- Something to copy: from where, into which directory, under which name. -/
structure Job where
  source : Place
  parent : Place
  target : Place
structure Progress where
  directories : List (Place × Place) := []
  files : List Job := []
  copied : Nat := 0
  same : Nat := 0
  others : Nat := 0
  failed : Nat := 0

tsu cell state : Progress := {}

def within (a b : Place) : Bool := a.bytes == b.bytes || (a.bytes.push 0x2f).data.toList.isPrefixOf b.bytes.data.toList
tsu function begin (outside : outside, arguments : texts) -> ok | bad | inside writes state :=
  match arguments with
  | [a, b] => match Place.of outside a.toUTF8, Place.of outside b.toUTF8 with
    | some a, some b => if within a b then inside state else ok { state with directories := [(a, b)] }
    | _, _ => bad state
  | _ => bad state
tsu function next -> directory (path : place, new : place) | file (path : place, parent : place, new : place) | done writes state :=
  match state.files, state.directories with
  | j :: files, _ => file j.source j.parent j.target { state with files }
  | [], (a, b) :: directories => directory a b { state with directories }
  | [], [] => done state
tsu function add (path : place, new : place, entries : entries) -> ok writes state :=
  ok <| entries.foldl (init := state) fun s e => match path.child e.name, new.child e.name with
    | some a, some b => match e.kind with
      | .directory => { s with directories := (a, b) :: s.directories }
      | .file => { s with files := ⟨a, new, b⟩ :: s.files }
      | _ => { s with others := s.others + 1 }
    | _, _ => { s with failed := s.failed + 1 }
tsu function isSame (size : nat, changed : nat, oldSize : nat, oldChanged : nat) -> yes | no writes state :=
  if size == oldSize && changed ≤ oldChanged then yes { state with same := state.same + 1 } else no state
tsu function copied -> ok writes state := ok { state with copied := state.copied + 1 }
tsu function complain (path : place, why : reason) -> ok (text : text) writes state :=
  ok s!"{path.text}: {why.text}\n" { state with failed := state.failed + 1 }
tsu function gone (path : place) -> ok (text : text) writes state := ok s!"{path.text}: it is gone\n" { state with failed := state.failed + 1 }
tsu function forward (at_ : nat, bytes : bytes) -> ok (at_ : nat) := ok (at_ + bytes.size)
/-- Does nothing. -/
tsu function onward -> ok := ok
tsu function zero -> ok (at_ : nat) := ok 0
tsu function report -> ok (text : text, status : nat) reads state :=
  ok (s!"{state.copied} copied, {state.same} as before" ++ (if state.others > 0 then s!", {state.others} links and others left out" else "")
    ++ (if state.failed > 0 then s!", {state.failed} failed" else "") ++ "\n") (if state.failed > 0 then 1 else 0)

/-- Writes a file beside it, and then gives it the name. -/
tsu part copy (path : place, parent : place, new : place, size : nat, mode : nat) -> done | failed (why : reason) | gone
  placeIn within=parent name=".mirror-new" path=beside
    | bad => return gone
  removeFile path=beside
    | missing => onward
    | err => return failed
  openFile
    | missing => return gone
    | err => return failed
  openData path=beside
    | err => close it=file; return failed
  setMode
    | err => close it=file; close it=data; return failed
  zero
  repeat
    readFile left=size data=bytes
      | done | short => close it=file; break
      | err => close it=file; close it=data; return failed
      | got => writeAt place=at_
          | err => close it=file; close it=data; return failed
          | ok => forward; continue
  close it=data
  moveOver path=beside
    | ok => return done
    | missing => return gone
    | err => return failed

tsu main (outside : outside)
  arguments
    | err => exit status=2
  begin
    | bad => print text="mirror FROM TO\n"; exit status=2
    | inside => print text="the copy would be in the directory itself\n"; exit status=2
  repeat
    next
      | done => break
      | directory =>
        -- First look, then make: so a copy is never copied again without end.
        listDirectory
          | missing => gone; print; continue
          | err => complain; print; continue
        makeDirectory path=new
          | ok | taken => add; continue
          | missing => gone path=new; print; continue
          | err => complain path=new; print; continue
      | file =>
        fileInfo
          | missing | directory | other => gone; print; continue
          | err => complain; print; continue
        fileInfo path=new size=oldSize changed=oldChanged mode=oldMode
          | directory | other | missing | err => onward
          | file =>
            isSame
              | yes => continue
        copy
          | done => copied; continue
          | gone => gone; print; continue
          | failed => complain; print; continue
  report
  write
    | ok | err => exit
