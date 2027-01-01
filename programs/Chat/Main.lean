module
public import Tsunagi.Net
public import Tsunagi.Door
/-! A chat for `nc` or telnet: one line is one message, and the first line is the name. Every connection belongs to its own task. They share only the log, and each task sends from there what its client has not got yet. So a slow client delays nobody, and needs no memory of its own. -/

public section
open Tsunagi

/-- The last messages. The first one here has the number `first`. -/
structure Log where
  first : Nat := 0
  lines : Array ByteArray := #[]
def keep : Nat := 1000
def Log.next (l : Log) : Nat := l.first + l.lines.size
/-- Half of it goes at once, so that most messages move nothing. -/
def Log.add (l : Log) (line : ByteArray) : Log :=
  if l.lines.size < 2 * keep then { l with lines := l.lines.push line }
  else ⟨l.first + keep, (l.lines.extract keep l.lines.size).push line⟩
/-- Messages from number `at_` on, as many as fit in one piece. -/
def Log.from (l : Log) (at_ : Nat) : ByteArray × Nat := Id.run do
  let mut data := ByteArray.empty
  let mut n := at_
  for line in l.lines.toSubarray (at_ - l.first) do
    if data.size > 60000 then break
    data := data ++ line; n := n + 1
  return (data, n)
/-- Nobody can send control characters to the others. -/
def clean (line : ByteArray) : ByteArray := ⟨line.data.filter fun c => c ≥ 32 && c != 127⟩
/-- The whole lines in it, and what is left. -/
def linesOf (data : ByteArray) : List ByteArray × ByteArray := Id.run do
  let mut out := []; let mut begin_ := 0
  for i in [0:data.size] do
    if data[i]! == 10 then out := clean (data.extract begin_ i) :: out; begin_ := i + 1
  return (out.reverse, data.extract begin_ data.size)

tsu cell log : Log := {}

tsu function nothing -> ok (rest : bytes) := ok .empty
/-- the number of the next message -/
tsu function now -> ok (seen : nat) reads log := ok log.next
/-- the first line is the name; more than that at once is not lost -/
tsu function nameIn (rest : bytes, data : bytes) -> ok (name : bytes, rest : bytes) | part (rest : bytes) | bad :=
  let all := rest ++ data
  match all.toList.findIdx? (· == 10) with
  | none => if all.size > 100 then bad else part all
  | some i =>
    let name := clean (all.extract 0 i)
    if name.isEmpty || name.size > 100 then bad else ok name (all.extract (i + 1) all.size)
/-- `what` is for example " is here" -/
tsu function announce (name : bytes, what : text) -> ok writes log :=
  ok (log.add ("* ".toUTF8 ++ name ++ what.toUTF8 ++ "\n".toUTF8))
/-- puts the whole lines into the log -/
tsu function say (name : bytes, rest : bytes, data : bytes) -> ok (rest : bytes) | tooLong writes log :=
  let (lines, rest) := linesOf (rest ++ data)
  if rest.size > 2000 || lines.any (·.size > 2000) then tooLong log
  else ok rest (lines.foldl (fun l line => l.add (name ++ ": ".toUTF8 ++ line ++ "\n".toUTF8)) log)
/-- what a client has not got yet, as soon as there is something; `missed`: it was so slow that a part is gone -/
tsu updateWhenBy unseen (seen : nat) -> some (data : bytes, seen : nat) | missed reads log :=
  if seen < log.first then missed
  else if seen ≥ log.next then wait
  else let (data, n) := log.from seen; some data n

tsu part readName (conn : connection) -> ok (conn : connection, name : bytes, rest : bytes) | gone (conn : handle)
  after seconds=60
  nothing
  repeat
    net.receiveBy most=2000
      | eof | late | failed => return gone
    nameIn
      | ok => return ok
      | bad => return gone
      | part => continue

/-- until the client goes, says nothing for an hour, or takes nothing for 10 seconds -/
tsu part talk (conn : connection, name : bytes, rest : bytes, seen : nat) -> over (conn : handle)
  nothing rest=data
  repeat
    say
      | tooLong => return over
    repeat
      -- Until there is something for the client or from it.
      after seconds=3600
      unseen.orRead
        | missed | late | err => return over
        | some =>
          net.sendAll seconds=10
            | failed => return over
          continue
        | ready =>
          receive most=4096
            | again => continue
            | eof | err => return over
            | got => break

tsu part visit (conn : connection) -> done
  readName
    | gone => close it=conn; return done
  now
  announce what=" is here"
  talk
  close it=conn
  announce what=" has left"
  return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=18083
    | failed => exit status=1
  repeat
    door.next most=5000
      | over | failed => exit status=1
    guest.spawn
