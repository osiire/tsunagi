module
public import Std.Data.HashMap
/-! Examples for the question who owns what, also nasty ones. -/
@[expose] public section
namespace Try
open Std
structure Two where
  a : Array Nat
  b : Array Nat
@[noinline] def count (t : HashMap String Nat) (k : String) : HashMap String Nat := t.insert k (t.getD k 0 + 1)
@[noinline] def both (t : Two) (i : Nat) : Two := { t with a := t.a.set! i 1, b := t.b.set! i (t.a[i]!) }
@[noinline] def keepsOld (a : Array Nat) (i : Nat) : Array Nat × Array Nat := (a, a.set! i 77)
@[noinline] def twice (a : Array Nat) : Two := ⟨a, a⟩
@[noinline] def viaTwice (a : Array Nat) : Two := both (twice a) 0
@[noinline] def viaList (l : List (Array Nat)) : List (Array Nat) := l.map (·.set! 0 91)
@[noinline] def inner (a : Array (Array Nat)) : Array (Array Nat) := a.modify 0 (·.set! 0 55)
@[noinline] def same (a : Array Nat) : Array Nat := a
/-- What comes back from `same` is the array itself. -/
@[noinline] def viaSame (a : Array Nat) : Nat := let b := same a; let c := b.set! 0 1000; c[0]! + a[0]!
/-- The array is changed after `same` has given it back, and both are looked at. -/
@[noinline] def afterSame (n : Nat) : Nat := let a := Array.replicate 3 n; let b := same a; let c := a.set! 0 1000; c[0]! + b[0]!
@[noinline] def wrap (a : Array Nat) : Two := ⟨a, #[]⟩
@[noinline] def afterWrap (n : Nat) : List Nat := let a := Array.replicate 3 n; let t := wrap a; let c := a.set! 1 700; c.toList ++ t.a.toList
@[noinline] def pick (x : Bool) (a b : Array Nat) : Array Nat := if x then a else b
@[noinline] def viaPick (x : Bool) (a b : Array Nat) : List Nat := let c := (pick x a b).set! 1 500; c.toList ++ a.toList ++ b.toList
/-- Both see the places of `a`, as it has room behind it. -/
@[noinline] def pushed (n : Nat) : List Nat := let a := (Array.mkEmpty 50).push n |>.push 2; let b := a.push 3; let c := b.set! 0 400; let d := a.push 4; c.toList ++ d.toList ++ b.toList
@[noinline] def popped (a : Array Nat) : List Nat := let b := a.pop; let c := b.set! 0 300; c.toList ++ a.toList
@[noinline] def held (a : Array Nat) : List Nat := let f := fun (i : Nat) => a[i]! + i; let c := a.set! 0 200; ((List.range 3).map f) ++ c.toList
@[noinline] def inArray (a : Array Nat) : List Nat := let l := #[a, a]; let b := l[0]!.set! 0 600; b.toList ++ l[1]!.toList ++ a.toList
@[noinline] def option (o : Option (Array Nat)) : Option (Array Nat) × Nat := match o with | some a => (some (a.set! 0 8), a[0]!) | none => (none, 0)
@[noinline] def loop : Nat → Array Nat → Array Nat → Array Nat × Array Nat | 0, a, b => (a, b) | n + 1, a, b => if n % 2 == 0 then loop n b (a.set! 0 n) else loop n (b.set! 1 n) b
def shared : Array Nat := #[1, 2, 3, 4]
@[noinline] def constant (i : Nat) : List Nat := (shared.set! i 9).toList ++ shared.toList
def nats (l : List Nat) : String := " ".intercalate (l.map toString) ++ "\n"
def all (n : Nat) : String :=
  let a := #[n, n + 1, n + 2]
  let t := (List.range (n + 30)).foldl (fun t i => count t s!"k{i % 17}") ({} : HashMap String Nat)
  let t' := count t "k3"
  let two := both ⟨a, #[7, 8, 9]⟩ 1
  let old := keepsOld a 1
  let v := viaTwice a
  let (x, y) := loop (n + 5) a #[n, 5]
  let words := (List.range 20).map fun i => String.ofList ((List.range i).map fun j => Char.ofNat (33 + (i * j + n) % 200))
  nats (words.map fun w => (hash w).toUInt32.toNat) ++ nats (words.map fun w => (hash w >>> 32).toUInt32.toNat) ++ nats (t.toList.map (·.2)) ++ String.join (t.toList.map (·.1)) ++
  nats ((List.range 17).map fun i => t.getD s!"k{i}" 0) ++ nats [t'.getD "k3" 0, t'.size] ++ nats (two.a.toList ++ two.b.toList) ++ nats (old.1.toList ++ old.2.toList) ++ nats (v.a.toList ++ v.b.toList)
  ++ nats ((viaList [a, a, #[3]]).flatMap (·.toList)) ++ nats ((inner #[a, a]).toList.flatMap (·.toList)) ++ nats [viaSame a, afterSame n] ++ nats (afterWrap n) ++ nats (viaPick true a #[4, 5]) ++ nats (viaPick false a #[4, 5])
  ++ nats (pushed n) ++ nats (popped a) ++ nats (held a) ++ nats (inArray a) ++ nats ((option (some a)).2 :: ((option (some a)).1.getD #[]).toList) ++ nats (constant (n % 4)) ++ nats (x.toList ++ y.toList) ++ nats a.toList
end Try
