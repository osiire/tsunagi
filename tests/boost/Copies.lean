module
public import Tsunagi public import Std.Data.HashMap
public section
open Tsunagi
/-! Cells of which something is copied, each at a line with its reason in a comment: `-- COPIES cell`. All others copy nothing. -/
abbrev Row := Array Nat
abbrev Rows := Array (Array Nat)
abbrev Table := Std.HashMap Nat Nat
tsu cell row : Row := #[1, 2, 3]
tsu cell other : Row := #[1, 2, 3]
tsu cell rows : Rows := #[#[1], #[2]]
tsu cell table : Table := {}
def bump (a : Row) : Row := a.set! 0 (a[0]! + 1)
@[noinline] def far (a : Row) (n : Nat) : Row := (bump a).set! 1 n
@[noinline] def both (a : Row) : Row × Row :=
  let b := a.set! 0 5 -- COPIES row
  (a, b)
def sum (a : Row) : Nat := a.foldl (· + ·) 0
tsu function good (n : nat) -> ok (sum : nat) writes row, table :=
  let before := sum row
  let row := far row n
  match n with
  | 0 => ok before #[1, 2, 3] table
  | 1 => ok (sum row) (row.push 5) (table.insert 1 before)
  | _ => ok (row.size + table.size) row (table.insert n (table.getD n 0 + 1))
tsu function late (n : nat) -> ok (sum : nat) writes row :=
  let next := row.set! 0 n -- COPIES row
  ok (next[0]! + sum row) next
tsu function call (n : nat) -> ok (sum : nat) writes row :=
  let next := far row n -- COPIES row
  ok (row[0]!) next
tsu function deep (n : nat) -> ok (sum : nat) writes row :=
  let (a, b) := both row
  ok a.size (if n == 3 then b else b.push n)
tsu function put (n : nat) -> ok writes row, other :=
  if n == 0 then ok row other
  else if n == 1 then ok #[1] row
  else
    ok row row -- COPIES row
tsu function take (n : nat) -> ok reads other writes row :=
  match n with
  | 0 => ok row
  | _ => ok other -- COPIES other
tsu function inner (n : nat) -> ok writes rows :=
  ok (rows.modify 0 fun (r : Row) => r.set! 0 n)
tsu function twinRow (n : nat) -> ok writes rows :=
  let first := rows.getD 0 #[] -- COPIES rows
  ok (rows.set! 1 first)
tsu function outRow (n : nat) -> ok writes row, rows :=
  ok (rows.getD n #[]) rows -- COPIES rows
tsu function lateRow (n : nat) -> ok (sum : nat) writes rows :=
  let old := rows.getD 0 #[]
  let next := rows.modify 0 fun (r : Row) => r.set! 0 n -- COPIES rows
  ok (sum old) next
tsu function readRow (n : nat) -> ok (sum : nat) writes rows :=
  let old := sum (rows.getD 0 #[])
  let next := rows.modify 0 fun (r : Row) => r.set! 0 n
  ok (old + next.size) next
tsu function size (n : nat) -> ok (sum : nat) writes table :=
  let t := table.insert n 1 -- COPIES table
  ok (t.size - table.size + (table.getD n 7)) t
tsu function seed -> ok (n : nat) := ok 1
tsu main
  seed
  good; late n=sum; call n=sum; deep n=sum; put; take; inner; twinRow; outRow; lateRow; readRow; size
  exit status=0
