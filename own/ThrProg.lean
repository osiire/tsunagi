module
public import Tsunagi public import TsunagiHttp public import Std.Data.HashMap public import Copy
public section
open Tsunagi
/-! Cells that many threads change at the same time. What holds in every state is looked at by who reads them, and everything a reader gets is checked after the lock is free. One line in, one line out. -/
tsu threads 4
abbrev Table := Std.HashMap String String
abbrev Nums := Array Nat
abbrev Texts := List String
tsu cell bank : Nums := Array.replicate 64 1000
tsu cell moves : nat := 0
tsu cell twice : Nums := #[0]
tsu cell table : Table := {}
tsu cell texts : Texts := []
tsu cell free : nat := 3
tsu cell inside : nat := 0
tsu cell box : Texts := []
tsu cell news : nat := 0
tsu cell note : text := ""

/-- A text from which one sees whether it is whole: the number, then a letter as often as it says. -/
def whole (n : Nat) : String := s!"{n}:" ++ "".pushn (Char.ofNat (97 + n % 26)) (20 + n % 300)
def isWhole (s : String) : Bool := match s.splitOn ":" with | [n, _] => s == whole n.toNat! | _ => false
def num (s : String) : Nat := s.toNat!
def burnt : Nat → Nat → Nat | 0, x => x | n + 1, x => burnt n ((x * 31 + 7) % 1000003)
/-- Worked out once, by whoever is first. -/
def much : Nums := (List.range 3000).toArray.map fun i => burnt 300 i

tsu update move (a : nat, b : nat, n : nat) -> ok of bank, moves, twice :=
  let a := a % 64; let b := b % 64
  let k := min n (bank.getD a 0)
  ok ((bank.modify a (· - k)).modify b (· + k)) (moves + 1) (if twice.size > 500 then #[moves + 1] else twice.push (moves + 1))
tsu function sum -> ok (all : nat, moves_ : nat, last : nat) reads bank, moves, twice := ok (bank.foldl (· + ·) 0) moves (twice.back?.getD 0)
tsu function bankOut -> ok (nums : Nums) reads bank := ok bank
tsu function bankSum (nums : Nums) -> ok (text : text) := ok s!"{nums.foldl (· + ·) 0}"
tsu function sumText (all : nat, moves_ : nat, last : nat) -> ok (text : text) := ok (if all == 64000 && moves_ == last then "ok" else s!"bad sum {all} {moves_} {last}")
tsu update put (k : nat, n : nat) -> ok of table := ok (if k % 7 == 6 then table.erase (toString (k % 50)) else table.insert (toString (k % 50)) (whole n))
tsu function tableOut -> ok (held : Table) reads table := ok table
tsu function getOut (k : nat) -> ok (one : text) reads table := ok (table.getD (toString (k % 50)) (whole 1))
tsu function checkOne (one : text) -> ok (text : text) := ok (if isWhole one then "ok" else s!"bad text {one}")
tsu update addText (n : nat) -> ok of texts := ok (whole n :: texts.take 40)
tsu function textsOut -> ok (old : Texts) reads texts := ok texts
/-- Brings back what was there before. Meanwhile others have put something else there, and the marks may be made. -/
tsu update textsBack (old : Texts) -> ok of texts := ok (old.reverse.take 5 ++ old.take 30)
tsu function burn (n : nat) -> ok (x : nat) := ok (burnt (n * 1000) n)
tsu function checkTexts (old : Texts, x : nat) -> ok (text : text) := ok (if old.all isWhole then "ok" else s!"bad texts {x}")
tsu function checkTable (held : Table, x : nat) -> ok (text : text) := ok (if held.toList.all fun (_, v) => isWhole v then "ok" else s!"bad table {x}")
/-! A text of a cell has room behind it. Who has read it writes more behind it, and others do the same. -/
def letter (n : Nat) : Char := Char.ofNat (97 + n % 26)
tsu update grow (n : nat) -> ok of note := ok (if note.utf8ByteSize > 3000 then "" else note ++ "-")
tsu function noteOut -> ok (held : text) reads note := ok note
tsu function noteMore (held : text, n : nat) -> ok (mine : text) := ok (held ++ "".pushn (letter n) 10)
tsu function noteCheck (held : text, mine : text, n : nat, x : nat) -> ok (text : text) := ok (if (mine.toList.drop held.length).all (· == letter n) && held.toList.all (· == '-') then "ok" else s!"bad note {x}")
/-! Waiting for cells. -/
tsu updateWhen goIn -> ok (n : nat) of free, inside := if free > 0 then ok (inside + 1) (free - 1) (inside + 1) else wait
tsu update goOut -> ok of free, inside := ok (free + 1) (inside - 1)
tsu function enteredText (n : nat) -> ok (text : text) := ok (if 1 ≤ n && n ≤ 3 then "ok" else s!"bad inside {n}")
tsu update send1 (n : nat) -> ok of box := ok (box ++ [whole n])
tsu updateWhen take1 -> ok (one : text) of box := match box with | x :: l => ok x l | [] => wait
tsu updateWhenBy take1By -> ok (one : text) of box := match box with | x :: l => ok x l | [] => wait
tsu update tellAll -> ok (n : nat) of news := ok (news + 1) (news + 1)
tsu updateWhen heard (seen : nat) -> ok (n : nat) reads news := if news > seen then ok news else wait
tsu function newsNow -> ok (n : nat) reads news := ok news
tsu function natText (n : nat) -> ok (text : text) := ok (toString n)
tsu function constText (n : nat) -> ok (text : text) := ok s!"{much.size} {much.getD (n % 3000) 0}"
tsu function okText -> ok (text : text) := ok "ok"
tsu function lateText -> ok (text : text) := ok "late"

tsu function kind (data : bytes) -> move (a : nat, b : nat, n : nat) | sum | bank | put (k : nat, n : nat) | get (k : nat) | add (n : nat) | texts (n : nat) | back (n : nat) | table (n : nat) | burn (n : nat) | grow (n : nat) | behind (n : nat) | enter (n : nat) | send1 (n : nat) | take1 | takeBy (milliseconds : nat) | tell | hear (seen : nat) | const (n : nat) | pass | news | many (n : nat) | other :=
  let words := ((String.fromUTF8? data).getD "").trimAscii.toString.splitOn " "
  match words with
  | ["move", a, b, n] => move (num a) (num b) (num n)
  | ["sum"] => sum | ["bank"] => bank | ["put", k, n] => put (num k) (num n) | ["get", k] => get (num k) | ["add", n] => add (num n)
  | ["texts", n] => texts (num n) | ["back", n] => back (num n) | ["table", n] => table (num n) | ["burn", n] => burn (num n) | ["grow", n] => grow (num n) | ["behind", n] => behind (num n) | ["enter", n] => enter (num n)
  | ["send", n] => send1 (num n) | ["take"] => take1 | ["takeby", n] => takeBy (num n) | ["tell"] => tell | ["hear", n] => hear (num n) | ["const", n] => const (num n) | ["pass"] => pass | ["news"] => news | ["many", n] => many (num n)
  | _ => other
tsu function line (text : text) -> ok (data : bytes) := ok (text ++ "\n").toUTF8
tsu function oneLess (n : nat) -> go (n : nat) | over := if n > 0 then go (n - 1) else over
/-- A task for one thing to send. -/
tsu part sender (n : nat) -> never
  send1; finish
/-- Has a connection that another task had before. -/
tsu part relay (conn : connection) -> never
  repeat
    net.receiveSome seconds=60 data=asked
      | eof => net.close; finish
      | failed => close it=conn; finish
    sum; sumText; line
    net.sendAll seconds=10
      | failed => close it=conn; finish
tsu part client (conn : connection) -> never
  repeat
    net.receiveSome seconds=60 data=asked
      | eof => net.close; finish
      | failed => close it=conn; finish
    kind data=asked
      | move => move; okText
      | sum => sum; sumText
      | bank => bankOut; bankSum
      | put => put; okText
      | get => getOut; checkOne
      | add => addText; okText
      | texts => textsOut; burn; checkTexts
      | back => textsOut; burn; checkTexts; textsBack
      | table => tableOut; burn; checkTable
      | burn => burn; okText
      | grow => grow; okText
      | behind => noteOut; noteMore; burn; noteCheck
      | enter =>
        goIn n=place
        enteredText n=place
        afterMilliseconds milliseconds=n
        sleepUntil
        goOut
      | send1 => send1; okText
      | take1 => take1; checkOne
      | takeBy => afterMilliseconds; take1By
          | ok => checkOne
          | late => lateText
      | tell => tellAll; natText
      | hear =>
        heard.orRead
          | ok => natText
          | ready => okText
          | err => close it=conn; finish
      | const => constText
      | news => newsNow; natText
      -- The connection goes to another task, which may be at another seat.
      | pass =>
        okText; line
        net.sendAll seconds=10
          | failed => close it=conn; finish
        relay.spawn
        finish
      | many =>
        repeat
          oneLess
            | over => break
            | go => sender.spawn
        okText
      | other => okText
    line
    net.sendAll seconds=10
      | failed => close it=conn; finish
tsu main
  net.listenOn port=18391
    | failed => exit status=1
  repeat
    after seconds=600
    waitRead conn=socket
      | timeout | err => close it=socket; exit status=2
    accept
      | again => continue
      | err => close it=socket; exit status=3
    client.spawn
