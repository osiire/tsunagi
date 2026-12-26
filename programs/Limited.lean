module
public import Tsunagi
/-! `limited SECONDS PROGRAM [ARGUMENT...]` runs another program, but not longer than that. A short name is
looked for in `PATH`. It gives its own input to it, and
passes on what it writes. Its status is that of the program, 128 and the signal if a signal ended it, or 124 if the time
was over. Two tasks: one feeds the program, the other reads from it, so neither can block the other. -/

public section
open Tsunagi

tsu pool toChild of output most 1

tsu function readArguments (arguments : texts) -> ok (seconds : nat, program : text, arguments : texts) | bad :=
  match arguments with
  | s :: program :: rest => match s.toNat? with | some n => ok n program rest | none => bad
  | _ => bad
tsu function tooLong -> ok (status : nat) := ok 124
tsu function statusFor (status : nat) -> ok (status : nat) := ok (if status < 256 then status else 128 + (status - 256))
/-- Gives our input to the program. When one side has ended, the other is closed. -/
tsu part feed -> done
  after seconds=1000000000
  repeat
    toChild.take it=out key=0
      | none => waitTold key=0
          | told => continue
          | timeout => return done
    break
  openInput
    | err => close it=out; return done
  repeat
    waitRead conn=input
      | timeout | err => close it=input; close it=out; return done
    receive conn=input most=65536
      | again => continue
      | eof | err => close it=input; close it=out; return done
    send conn=out
      | done => continue
      | err => close it=input; close it=out; return done
      | part =>
        repeat
          waitWrite conn=out
            | timeout | err => close it=input; close it=out; return done
          sendRest conn=out
            | done => break
            | err => close it=input; close it=out; return done
            | part => continue

tsu part endIt (child : child) -> over (status : nat)
  killChild
  after seconds=10
  repeat
    childEnded
      | ended => tooLong; return over
      | err => tooLong; return over
      | running =>
        waitRead conn=child
          | ready | timeout | err => continue

tsu main (outside : outside)
  arguments
    | err => exit status=125
  readArguments
    | bad => print text="limited SECONDS PROGRAM [ARGUMENT...]\n"; exit status=125
  findProgram name=program
    | missing => print text="there is no such program\n"; exit status=127
  split
    | new => feed; finish
  start
    | missing => print text="there is no such program\n"; exit status=127
    | err => reasonText; print; print text="\n"; exit status=126
  toChild.put it=toChild key=0
    | full => close it=toChild
  tell key=0
  after
  repeat
    waitRead conn=fromChild
      | timeout | err => close it=fromChild; endIt; exit
    receive conn=fromChild most=65536
      | again => continue
      | eof | err => close it=fromChild; break
    write
      | err => close it=fromChild; endIt; exit
    -- It may write without a pause, and then a wait never ends with `timeout`.
    isOver
      | yes => close it=fromChild; endIt; exit
      | no => continue
  repeat
    waitRead conn=child
      | timeout | err => endIt; exit
    childEnded
      | running => continue
      | err => exit status=126
      | ended => statusFor; exit
