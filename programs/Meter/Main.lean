module
public import Tsunagi
/-! Shows load and memory in the terminal, and draws anew each second. `q` ends it. However it ends, but for `kill -9`, the
terminal is as before. -/

public section
open Tsunagi

abbrev Loads := List Nat
tsu cell history : Loads := []
def bar (width value all : Nat) : String :=
  let n := min width (width * value / max 1 all)
  "[" ++ String.ofList (List.replicate n '#' ++ List.replicate (width - n) ' ') ++ "]"
def marks : Array String := #["▁", "▂", "▃", "▄", "▅", "▆", "▇", "█"]
/-- No line is longer than the window, and there are no more lines than it has. -/
tsu function picture (lines : nat, columns : nat, memory : nat, free : nat, load : nat, seconds : nat) -> ok (text : text) writes history :=
  let history := (load :: history).take 500
  let used := memory - free
  let top := max 100 (history.foldl max 0)
  let graph := String.join ((history.take (columns - 1)).reverse.map fun n => marks.getD (7 * n / top) "█")
  let all := [s!"up {seconds / 3600}:{if seconds / 60 % 60 < 10 then "0" else ""}{seconds / 60 % 60}   q: quit",
    s!"memory {used / 1048576} of {memory / 1048576} MB", bar (columns - 3) used memory, s!"load {load / 100}.{load % 100 / 10}{load % 10}", graph]
  ok ("\x1b[H" ++ String.join ((all.take lines).map fun l => (l.take (columns - 1)).toString ++ "\x1b[K\r\n") ++ "\x1b[J") history
tsu function hasQuit (data : bytes) -> yes | no := if data.toList.contains 113 then yes else no

tsu part leave (screen : screen) -> done
  rawOff
  close it=terminal
  -- Back to the picture that was there before, with a cursor.
  write text="\x1b[?25h\x1b[?1049l"
    | ok | err => return done

tsu main
  openTerminal
    | err => print text="there is no terminal\n"; exit status=1
  rawOn
    | err => close it=terminal; print text="this terminal cannot do it\n"; exit status=1
  write text="\x1b[?1049h\x1b[?25l"
    | err => leave; exit status=1
  repeat
    windowSize
      | err => leave; exit status=1
    systemInfo
      | err => leave; exit status=1
    picture
    write
      | err => leave; exit status=1
    after seconds=1
    repeat
      waitRead conn=screen
        | timeout => break
        | err => leave; exit status=1
      receive conn=screen most=100
        | again => continue
        | eof | err => leave; exit status=1
        | got => hasQuit
            | yes => leave; exit status=0
            | no => continue
