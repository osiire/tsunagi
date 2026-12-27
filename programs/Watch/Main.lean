module
public import Tsunagi
/-! `watch PROGRAM [ARGUMENT...]` runs a program once, and again whenever something has changed in the directory where it was
started and nothing more has changed for a tenth of a second. While the program runs, changes gather for the next time. -/

public section
open Tsunagi

tsu cell runs : nat := 0
tsu function readArguments (arguments : texts) -> ok (program : text, arguments : texts) | bad :=
  match arguments with | p :: rest => ok p rest | [] => bad
def show_ (names : List String) : String := " ".intercalate ((names.foldl (fun l n => if l.contains n then l else n :: l) []).reverse.map (·.quote))
tsu function begin -> ok (names : texts) := ok []
tsu function more (all : texts, names : texts) -> ok (all : texts) := ok (all ++ names |>.take 100)
tsu function headline (all : texts) -> ok (text : text) writes runs :=
  ok s!"-- run {runs + 1}{if all.isEmpty then "" else ": " ++ show_ all}\n" (runs + 1)
tsu function ending (status : nat) -> ok (text : text) := ok (if status == 0 then "" else s!"-- status {status}\n")

/-- Runs it, and passes on what it writes. -/
tsu part run (program : place, arguments : texts) -> done | failed
  start
    | missing => print text="there is no such program\n"; return failed
    | err => reasonText; print; print text="\n"; return failed
  close it=toChild
  repeat
    after seconds=1000000000
    waitRead conn=fromChild
      | timeout | err => close it=fromChild; break
    receive conn=fromChild most=65536
      | again => continue
      | eof | err => close it=fromChild; break
    write
      | err => close it=fromChild; break
  repeat
    after seconds=1000000000
    waitRead conn=child
      | ready | timeout | err => childEnded
          | running => continue
          | err => return failed
          | ended => ending; print; return done

tsu main (outside : outside)
  arguments
    | err => exit status=1
  readArguments
    | bad => print text="watch PROGRAM [ARGUMENT...]\n"; exit status=1
  placeOf text=program path=program
    | bad => print text="there is no such program\n"; exit status=1
  -- First watch, then run: so no change is missed.
  watchDirectory path=""
    | missing => exit status=1
    | err => reasonText; print; print text="\n"; exit status=1
  begin names=all
  repeat
    headline
    print
    run
      | failed => close it=notices; exit status=1
    begin names=all
    after seconds=1000000000
    repeat
      waitRead conn=notices
        | err => close it=notices; exit status=1
        -- Nothing more for a while.
        | timeout => break
      nextNotices
        | again => continue
        | err => close it=notices; exit status=1
        | lost => afterMilliseconds milliseconds=100; continue
        | got => more; afterMilliseconds milliseconds=100; continue
