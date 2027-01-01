module
public import Tsunagi
public section
open Tsunagi
/-! What a letter costs. `ping N`: there and back, one at a time. `flow N`: a thousand, then an answer. `text N`: as `ping`, with a text of 200 bytes and a list. -/
tsu threads 1
abbrev Note := String × List Nat × To
tsu queue nums of nat most 2000
tsu queue backs of nat most 10
tsu queue notes of Note most 10
tsu function command (arguments : texts) -> ping (n : nat) | flow (n : nat) | text (n : nat) | bad := match arguments with
  | ["ping", n] => ping (n.toNat?.getD 0) | ["flow", n] => flow (n.toNat?.getD 0) | ["text", n] => text (n.toNat?.getD 0) | _ => bad
tsu function oneLess (n : nat) -> go (n : nat) | over := if n > 0 then go (n - 1) else over
tsu function add (total : nat, data : nat) -> ok (total : nat) := ok (total + data)
tsu function isLast (data : nat) -> yes | no := if data == 0 then yes else no
tsu function zero -> ok (total : nat) := ok 0
tsu function thousand -> ok (left : nat) := ok 1000
tsu function note (n : nat, to : backs.to) -> ok (data : Note) := ok ("".pushn 'x' 200, [n, 1, 2, 3, 4, 5, 6, 7], to)
tsu function noted (data : Note) -> ok (n : nat, to : backs.to) := ok (data.1.length + data.2.1.length) data.2.2
tsu part echo (inbox : nums, to : backs.to) -> never
  repeat
    nums.receive
    backs.send
      | ok | full | gone => continue
tsu part sums (inbox : nums, to : backs.to, total : nat) -> never
  repeat
    nums.receive
    add
    isLast
      | no => continue
      | yes => backs.send data=total
        | ok | full | gone => continue
tsu part reads_ (inbox : notes) -> never
  repeat
    notes.receive
    noted
    backs.send data=n
      | ok | full | gone => continue
tsu part ping (n : nat) -> never
  nums.open; backs.open inbox=mine to=back
  echo.spawn to=back
  repeat
    oneLess
      | over => backs.close inbox=mine; exit status=0
      | go => nums.send data=n
        | full | gone => backs.close inbox=mine; exit status=3
        | ok => backs.receive inbox=mine; continue
tsu part flow (n : nat) -> never
  nums.open; backs.open inbox=mine to=back; zero
  sums.spawn to=back
  repeat
    oneLess
      | over => backs.close inbox=mine; exit status=0
      | go =>
        thousand
        repeat
          oneLess n=left
            | over => break
            | go => nums.send data=left
              | full | gone => backs.close inbox=mine; exit status=3
              | ok => continue
        backs.receive inbox=mine
        continue
tsu part text (n : nat) -> never
  notes.open; backs.open inbox=mine to=back
  reads_.spawn
  repeat
    oneLess
      | over => backs.close inbox=mine; exit status=0
      | go => note to=back; notes.send
        | full | gone => backs.close inbox=mine; exit status=3
        | ok => backs.receive inbox=mine; continue
tsu main
  arguments
    | err => exit status=2
  command
    | bad => exit status=2
    | ping => ping
    | flow => flow
    | text => text
