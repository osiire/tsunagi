module
public import Tsunagi public import Std.Data.HashMap
public section
open Tsunagi
/-! What the release build has no C for. Each line with LACKS has to be told, and no other. -/
namespace Lack
def square (x : Nat) : Nat := x * x
@[noinline] def deepIn (b e m : Nat) : Nat := if m == 0 then 0 else
  square (Nat.powMod b e m + 1) -- LACKS Nat.powMod
tsu function plain (n : nat) -> ok (m : nat) :=
  let x := n.toFloat.sqrt.toUInt64.toNat
  ok (x + 1)
tsu function power (n : nat) -> ok (m : nat) :=
  let k := n + 1
  ok (deepIn k n 7)
tsu function many (n : nat) -> ok (m : nat) :=
  let a := FloatArray.empty.push 1.5 -- LACKS FloatArray.push FloatArray.emptyWithCapacity
  ok (a.size + n) -- LACKS FloatArray.size
end Lack
open Lack
tsu function one -> ok (n : nat) := ok 1
tsu main
  one
  Lack.plain n=n
  Lack.power n=m
  Lack.many n=m
  exit status=0
