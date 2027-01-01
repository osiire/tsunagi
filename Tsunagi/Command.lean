module
public import Tsunagi.Net
/-! Runs another program and collects what it writes. `import Tsunagi` does not bring this.

`command.run` is `apart`: another thread waits for the program, and only the task that asks waits with it. There are four such threads if nothing is said,
so four programs run at once, and the next one waits for its turn. `tsu threads 8` makes more. -/

public section
namespace Tsunagi.command

tsu function first (names : texts) -> yes (name : text, names : texts) | no := match names with | [] => no | name :: names => yes name names
tsu function nothing_ -> ok (variables : texts) := ok []
tsu function with_ (variables : texts, name : text, text : text) -> ok (variables : texts) := ok (variables ++ [s!"{name}={text}"])
/-- of our environment only these, as `run` takes them. A name that is not there is left out -/
tsu part keep (names : texts) -> ok (variables : texts)
  nothing_
  repeat
    first
      | no => return ok
    environment
      | missing => continue
      | ok => with_; continue

/-- gives all of it to the program. That it does not read to the end is no mistake -/
tsu part feed (conn : output, data : bytes, seconds : nat) -> done
  after
  send
    | done | err => close it=conn; return done
    | part =>
      repeat
        waitWrite
          | timeout | err => close it=conn; return done
        sendRest
          | done | err => close it=conn; return done
          | part => continue

tsu function none_ -> ok (data : bytes) := ok .empty
tsu function added (data : bytes, more : bytes, most : nat) -> ok (data : bytes) | tooMuch := if data.size + more.size > most then tooMuch else ok (data ++ more)
/-- all that comes, until nobody can write there any more -/
tsu part collect (conn : input, most : nat, seconds : nat) -> ok (data : bytes) | tooMuch | late | failed (why : reason)
  none_
  after
  repeat
    waitRead
      | timeout => close it=conn; return late
      | err => close it=conn; return failed
    receive most=65536 data=more
      | again => continue
      | eof => close it=conn; return ok
      | err => close it=conn; return failed
    added
      | tooMuch => close it=conn; return tooMuch
    isOver
      | yes => close it=conn; return late
      | no => continue

/-- What became of the errors, for who reads the output meanwhile. -/
inductive Errors where | all (data : ByteArray) | tooMuch | late | failed (why : Tsunagi.Linux.Reason)
tsu queue errors of Errors most 1
tsu function allOf (data : bytes) -> ok (data : Errors) := ok (.all data)
tsu function wasTooMuch -> ok (data : Errors) := ok .tooMuch
tsu function wasLate -> ok (data : Errors) := ok .late
tsu function wasFailed (why : reason) -> ok (data : Errors) := ok (.failed why)
tsu function whichErrors (what : Errors) -> ok (data : bytes) | tooMuch | late | failed (why : reason) := match what with
  | .all data => ok data | .tooMuch => tooMuch | .late => late | .failed why => failed why
/-- `collect` as a task of its own. If nobody wants to know any more, that is no mistake -/
tsu part collector (conn : input, most : nat, seconds : nat, to : errors.to) -> done
  collect
    | ok => allOf
    | tooMuch => wasTooMuch
    | late => wasLate
    | failed => wasFailed
  errors.send
    | ok | full | gone => return done

/-- ends it, and waits until it is gone -/
tsu part kill (child : child) -> done
  killChild
  after seconds=10
  repeat
    childEnded
      | ended | err => return done
      | running =>
        waitRead conn=child
          | ready | timeout | err => continue

/-- runs a program with `input`, and gives what it writes, as `output` and as `errors` (stderr), each of at most `most` bytes.

`ended`: it is over. **Look at `status`**: it is 0 if all went well, up to 255 if not, and 256 and the number of the signal if one ended it. `late`: it was not over after `seconds`, or something that it has started still held its output, and was ended. `tooMuch`: it wrote more than `most`, and was ended. `missing`: there is no such program.

`variables` is all of the environment that it gets, each like `HOME=/root`. `command.keep` takes some of ours. `program` comes from `findProgram` or `placeOf` -/
tsu part run (program : place, arguments : texts, variables : texts, input : bytes, most : nat, seconds : nat) -> ended (status : nat, output : bytes, errors : bytes) | late | tooMuch | missing | failed (why : reason) apart
  startWith
    | missing => return missing
    | err => return failed
  -- All three at once: whoever waits for one alone can wait for ever, as the program waits for another.
  feed.spawn conn=toChild data=input
  errors.open
  collector.spawn conn=fromErrors
  after
  collect conn=fromChild data=output
    | late => errors.close; kill; return late
    | tooMuch => errors.close; kill; return tooMuch
    | failed => errors.close; kill; return failed
  errors.receive data=what
  errors.close
  whichErrors data=errors
    | late => kill; return late
    | tooMuch => kill; return tooMuch
    | failed => kill; return failed
  repeat
    childEnded
      | ended => return ended
      | err => return failed
      | running =>
        waitRead conn=child
          | ready => continue
          | timeout | err => kill; return late

end Tsunagi.command
