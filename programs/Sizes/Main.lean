module
public import Tsunagi
/-! How much is in each directory: `sizes [DIRECTORY...]`, the largest first. It follows no links. -/

public section
open Tsunagi

structure Found where
  /-- What is still to be looked at, whether it is a directory, and under which name it counts. -/
  todo : List (Place × Bool × String) := []
  sizes : Std.HashMap String Nat := {}
  files : Nat := 0
  failed : Nat := 0

tsu cell found : Found := {}

/-- Without arguments, each name in the directory counts for itself. -/
tsu function begin (outside : outside, arguments : texts) -> ok writes found :=
  let arguments := if arguments.isEmpty then [(".", "")] else arguments.map fun s => (s, s)
  let places := arguments.filterMap fun (s, group) => (Place.of outside s.toUTF8).map (·, true, group)
  ok { found with todo := places, failed := arguments.length - places.length }
tsu function next -> directory (path : place, group : text) | file (path : place, group : text) | done writes found :=
  match found.todo with
  | [] => done found
  | (path, true, g) :: rest => directory path g { found with todo := rest }
  | (path, false, g) :: rest => file path g { found with todo := rest }
tsu function add (path : place, group : text, entries : entries) -> ok writes found :=
  let new := entries.filterMap fun e => match path.child e.name, e.kind with
    | some p, .directory => some (p, true, if group.isEmpty then (p.text.drop 2).toString else group)
    | some p, .file => some (p, false, if group.isEmpty then (p.text.drop 2).toString else group)
    | _, _ => none
  ok { found with todo := new ++ found.todo }
tsu function count (group : text, size : nat) -> ok writes found :=
  ok { found with sizes := found.sizes.insert group (found.sizes.getD group 0 + size), files := found.files + 1 }
tsu function skip -> ok writes found := ok { found with failed := found.failed + 1 }

def human (n : Nat) : String :=
  let rec go : List String → Nat → String
    | [], n => s!"{n / 10} T" | u :: us, n => if n < 10240 then s!"{n / 10}{if u == "" || n ≥ 1000 then "" else s!".{n % 10}"} {u}" else go us (n / 1024)
  go ["", "K", "M", "G"] (10 * n)
def right (n : Nat) (s : String) : String := String.ofList (List.replicate (n - s.length) ' ') ++ s
tsu function report -> ok (text : text) reads found :=
  let all := found.sizes.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)
  let line (size : Nat) (name : String) := right 8 (human size) ++ "  " ++ name ++ "\n"
  let notes := if found.failed > 0 then s!"{found.failed} could not be read\n" else ""
  ok (all.foldl (fun s (name, size) => s ++ line size name) "" ++ line (all.foldl (· + ·.2) 0) s!"in {found.files} files" ++ notes)

tsu main (outside : outside)
  arguments
    | err => exit status=1
  begin
  repeat
    next
      | done => break
      | directory =>
        listDirectory
          | missing | err => skip; continue
        add
        continue
      | file =>
        fileInfo
          | file => count; continue
          | directory | other | missing | err => skip; continue
  report
  write
    | err => exit status=1
  exit status=0
