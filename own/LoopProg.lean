module
public import Tsunagi public import Std.Data.HashMap
public section
open Tsunagi
/-! Loops that go on for long, over what they have themselves and over cells. What they say must be the same as with Lean. -/
tsu threads 1
abbrev Names := Array String
abbrev Rows := Array (Array Nat)
abbrev Table := Std.HashMap String (Array Nat)
abbrev Jobs := List (Nat → Nat)
tsu cell names : Names := #["a", "b", "c", "d", "e", "f", "g"]
tsu cell rows : Rows := #[#[1], #[2, 3], #[], #[4]]
tsu cell table : Table := {}

def namesAfter (a : Names) (n : Nat) : Names := (List.range n).foldl (fun a i => a.set! (i * 5 % a.size) (toString (i * i) ++ "-" ++ toString i)) a
def rowsAfter (a : Rows) (n : Nat) : Rows := (List.range n).foldl (fun a i => a.modify (i % a.size) fun r => if r.size > 9 then #[i] else r.push (i + r.getD 0 0)) a
def tableAfter (t : Table) (n : Nat) : Table := (List.range n).foldl (fun t i => t.insert (toString (i * 7 % 40)) #[i, i + 1]) t
tsu function change (n : nat) -> ok (n : nat) writes names, rows, table := ok n (namesAfter names n) (rowsAfter rows n) (tableAfter table n)

/-- functions that have something with them, made in each round -/
def jobs : Nat → Jobs → Jobs
  | 0, l => l
  | n + 1, l => let k := toString n ++ "x"; jobs n ((fun x => x + k.length + n) :: l.take 20)
/-- numbers that are large -/
def large : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => large n ((a * 1000003 + n) % (10 ^ 60 + 7))
/-- a list that stays, in the order in which it came -/
def grow : Nat → List String → Array (List String) → List String × Array (List String)
  | 0, l, a => (l, a)
  | n + 1, l, a => grow n (toString n :: l.take 50) (if n % 9 == 0 then (if a.size > 12 then #[l] else a.push l) else a)
/-- one array, seen short first and longer later -/
def two : Nat → Array (Array Nat) → Array Nat → Array (Array Nat)
  | 0, all, _ => all
  | n + 1, all, a => two n (if all.size > 30 then #[a] else all.push a) (if a.size > 25 then #[n] else a.push (10 ^ 20 + n))
/-- the same, but the short ones are found first -/
def three : Nat → List (Array Nat) → Array Nat → List (Array Nat)
  | 0, all, _ => all
  | n + 1, all, a => three n (a :: all.take 20) (if a.size > 25 then #[n] else a.push (10 ^ 20 + n))
def upper (s : String) : String := s.map fun c => if c == 'b' then 'é' else if c == 'é' then 'b' else c.toUpper
/-- bytes that are changed one by one: those of the caller must stay as they are -/
def toggle (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | n + 1 => toggle (b.set! n (b.get! n ^^^ 0x20)) n
def turned (b : ByteArray) (n : Nat) : ByteArray := go b n where
  go (b : ByteArray) : Nat → ByteArray
    | 0 => b
    | n + 1 => go (b.set! n (b.get! n ^^^ 0x20)) n
tsu function say (n : nat) -> ok (text : text) reads names, rows, table :=
  let (l, a) := grow n [] #[]; let s := "abc é 日本 xyz".pushn 'b' 9; let b := "hello".toUTF8
  ok s!"{names} {rows} {(table.toList.map fun (k, v) => s!"{k}:{v}").mergeSort (fun (a b : String) => decide (a ≤ b))}\n{(jobs n []).map (· 1)} {large n 12345}\n{l} {a}\n{two n #[] #[]} {three n [] #[]} {three 14 [] #[1]}\n{s} {upper s} {s} {b} {turned b 5} {b} {toggle b 3} {b}\n"
tsu function first -> ok (n : nat) := ok 300
tsu function second -> ok (n : nat) := ok 77
tsu main
  first
  change
  say
  print
  second
  change
  say
  print
  finish
