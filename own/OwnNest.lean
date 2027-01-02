module
public import Std.Data.HashMap
@[expose] public section
namespace Rand
open Std
abbrev A := Array Nat
abbrev AA := Array (Array Nat)
abbrev M := HashMap Nat (Array Nat)
structure S where
  a : A := #[1]
  rows : AA := #[#[1], #[2, 3]]
  name : String := "x"
abbrev L := List (Array Nat)
abbrev O := Option (Array Nat)
abbrev P := Array S
def mix (n m : Nat) : Nat := (n * 31 + m) % 1000003
def dA (a : A) : Nat := a.foldl mix 7
def dAA (a : AA) : Nat := a.foldl (fun n x => mix n (dA x)) 8
def dM (m : M) : Nat := m.toList.foldl (fun n (k, x) => mix (mix n k) (dA x)) 9
def dS (s : S) : Nat := mix (mix (dA s.a) (dAA s.rows)) s.name.length
def dL (l : L) : Nat := l.foldl (fun n x => mix n (dA x)) 10
def dO : O → Nat | none => 3 | some a => dA a
def dP (p : P) : Nat := p.foldl (fun n x => mix n (dS x)) 11
def nA : A := #[4, 5, 6]
def nAA : AA := #[#[4], #[5, 6], #[]]
instance : Inhabited S := ⟨{}⟩
/-! One function for each way to go wrong with arrays in arrays. It changes one place, and then looks at what must not have changed. -/
@[noinline] def otherPlace (a : AA) (i j : Nat) : Nat := let x := a[i]!; let b := a.set! j #[]; let y := x.set! 0 99; mix (dA y) (dAA b)
@[noinline] def twoReads (a : AA) (i : Nat) : Nat := if h : i < a.size then let x := a[i]; let y := a[i]!; let b := a.set! i #[]; let z := x.set! 0 99; mix (mix (dA z) (dA y)) (dAA b) else 0
@[noinline] def same (a : AA) : AA := a
@[noinline] def otherName (a : AA) (i : Nat) : Nat := let y := same a; let x := a[i]!; let b := a.set! i (x.set! 0 99); mix (dAA b) (dAA y)
@[noinline] def row (a : AA) (i : Nat) : A := a[i]!
@[noinline] def rowKept (a : AA) (i : Nat) : Nat := let y := row a i; let b := a.modify i (·.set! 0 99); mix (dAA b) (dA y)
@[noinline] def putAway (a : AA) (i : Nat) : Nat := let s : S := { a := a[i]!, rows := #[#[i]] }; let b := a.modify i (·.set! 0 99); mix (dAA b) (dS s)
@[noinline] def bump (s : S) : S := { s with a := s.a.set! 0 99 }
@[noinline] def oneShared (z : A) (n : Nat) : Nat := let s : S := { a := z, rows := #[#[n]] }; mix (dS (bump s)) (dA z)
@[noinline] def bumpAll (p : P) : P := p.modify 0 bump
@[noinline] def inObject (z : A) (n : Nat) : Nat := let p : P := #[{ a := z, rows := #[#[n]] }]; mix (dP (bumpAll p)) (dA z)
@[noinline] def noPlace (p : P) (i : Nat) : Nat := let x := p[i]!; let y := bump x; mix (dS y) (dS default)
@[noinline] def twoWays (a : A) (n : Nat) : Nat := let x := if n % 2 == 0 then a else nA; let b := a.set! 0 99; mix (dA b) (dA x)
@[noinline] def rowTwice (a : AA) (i : Nat) : Nat := let x := row a i; let b := (a.set! 0 x).set! 1 x; let c := b.modify 0 (·.set! 0 99); mix (dAA c) (dAA (c.modify 1 (·.push 3)))
@[noinline] def sameRows (x : A) : Nat := let b : AA := Array.replicate 3 x; let c := b.modify 0 (·.set! 0 99); dAA c
@[noinline] def inTable (m : M) (k : Nat) : Nat := let x := m.getD k #[]; let n := m.modify k (·.set! 0 99); mix (dM n) (dA x)
@[noinline] def tables (m : M) (k : Nat) : Nat := let n := m.insert 7 (m.getD k #[]); let n := n.modify 7 (·.set! 0 99); dM n
@[noinline] def outOf (a : AA) (i : Nat) : A := a[i]!.set! 0 99
@[noinline] def outAndKept (a : AA) (i : Nat) : Nat := mix (dA (outOf a i)) (dAA a)
@[noinline] def swapped (a : AA) : Nat := if h : 1 < a.size then let x := a[0]; let b := a.swap 0 1 (by omega) h; let c := b.modify 1 (·.set! 0 99); mix (dA x) (dAA c) else 0
@[noinline] def popped (a : AA) : Nat := let b := a.pop; let c := b.modify 0 (·.set! 0 99); mix (dAA c) (dAA a)
@[noinline] def listed (a : AA) : Nat := let l := a.toList; let c := a.modify 0 (·.set! 0 99); mix (dAA c) (dL l)
@[noinline] def closed (a : AA) (l : List Nat) : Nat := let f := fun (k : Nat) => dA (a.getD k #[]); let c := a.modify 0 (·.set! 0 99); mix (dAA c) ((l.map f).foldl mix 1)
@[noinline] def round : Nat → AA → AA → AA × AA | 0, a, b => (a, b) | n + 1, a, b => round n (b.modify 0 (·.set! 0 n)) (if n % 3 == 0 then a else a.push (b.getD 0 #[]))
/-- Both see the places of `a`, as there is room behind it. -/
@[noinline] def added (x : A) (n : Nat) : Nat := let a := (Array.mkEmpty 9).push x; let b := a.push #[n]; let c := b.modify 0 (·.set! 0 99); mix (dAA c) (dAA (a.push #[3]))
@[noinline] def fromEmpty (n : Nat) : Nat := let e : A := #[]; let a := e.push n; let b := e.push 5; let c := a.set! 0 99; mix (mix (dA c) (dA b)) (dA e)
@[noinline] def backIn (p : P) (i : Nat) : Nat := let x := p[i]!; let q := p.set! i (bump x); mix (dP q) (dS default)
/-! Who got the whole object changes one part, and another part is looked at afterwards. -/
structure T where
  n : Nat
  a : A
  s : S
  b : A
@[noinline] def dT (t : T) : Nat := mix (mix t.n (dA t.a)) (mix (dS t.s) (dA t.b))
@[noinline] def turn (t : T) : T := { t with a := t.a.set! 0 99, n := t.n + 1 }
@[noinline] def turnIn (t : T) : T := { t with s := { t.s with rows := t.s.rows.modify 0 (·.set! 0 99) } }
@[noinline] def grown (x : A) (n : Nat) : T := { n, a := x.push n, s := { a := x.push 1, rows := #[x.push 2, #[n]] }, b := x.push 3 }
@[noinline] def numberLater (x : A) (n : Nat) : Nat := let t := grown x n; let u := turn t; mix (dT u) t.n
@[noinline] def partLater (x : A) (n : Nat) : Nat := let t := grown x n; let u := turn t; mix (dT u) (dA t.a)
@[noinline] def otherLater (x : A) (n : Nat) : Nat := let t := grown x n; let u := turn t; mix (dT u) (mix (dA t.b) (dS t.s))
@[noinline] def innerLater (x : A) (n : Nat) : Nat := let t := grown x n; let u := turnIn t; mix (dT u) (dAA t.s.rows)
@[noinline] def besideLater (x : A) (n : Nat) : Nat := let t := grown x n; let u := turnIn t; mix (dT u) (mix (dA t.s.a) (dA t.a))
@[noinline] def innerTwice (x : A) (n : Nat) : Nat := let t := grown x n; let u := turnIn t; let v := turnIn t; mix (dT u) (dT v)
@[noinline] def innerKept (x : A) (n : Nat) : Nat := let t := grown x n; let r := t.s.rows; let u := turnIn t; mix (dT u) (if n % 2 == 0 then dAA r else t.n)
@[noinline] def two (t : T) (r : AA) : Nat := mix (dT (turnIn t)) (dAA r)
@[noinline] def both (x : A) (n : Nat) : Nat := let t := grown x n; two t t.s.rows
/-! An object that one way needs, while another makes one of the same parts. -/
@[noinline] def aside (t : T) (n : Nat) : Nat × T :=
  let { a, .. } := t
  let t := { t with a := #[] }
  let b := a.set! 0 n
  if n % 3 == 0 then (1, { t with a := b }) else if n % 3 == 1 then let c := t.b.set! 0 7; (dA c, { t with b := c, a := b }) else (dT t, { t with a := b, n := t.n + 2 })
@[noinline] def asideKept (x : A) (n : Nat) : Nat := let t := grown x n; let (k, u) := aside t n; mix (mix k (dT u)) (if n % 2 == 0 then dT t else t.n)
@[noinline] def sunkTwice (x : A) (n : Nat) : Nat :=
  let s : S := { a := x.push 4, rows := #[x] }
  let k := if n % 4 == 0 then dS (bump s) else if n % 4 == 1 then dS s else if n % 4 == 2 then dS (bump (bump s)) + dS s else 3
  if n % 2 == 0 then mix k (dA s.a) else k
def fields (n : Nat) : String := let z : A := #[n, n + 1, 3]
  s!"{[numberLater, partLater, otherLater, innerLater, besideLater, innerTwice, innerKept, both, asideKept, sunkTwice].map fun f => f z n}{dA z}"
@[noinline] def nested (n : Nat) : String :=
  let a : AA := #[#[n, 1, 2], #[n, 5], #[7, n, 9]]; let i := n % 3; let z : A := #[n, n + 1, 3]; let p : P := #[{ a := z, rows := a }, { a := #[n], rows := #[z, z] }]
  let m : M := (({} : M).insert 1 z).insert 2 #[n]; let r := round (n + 3) a #[z, z]
  s!"{[otherPlace a i ((i + 1) % 3), twoReads a i, otherName a i, rowKept a i, putAway a i, oneShared z n, inObject z n, noPlace p (n % 4), noPlace p 9, backIn p (n % 2), backIn p 9, twoWays z n, rowTwice a i, sameRows z, inTable m 1, tables m 1, outAndKept a i, swapped a, popped a, listed a, closed a [0, 1, 2], added z n, fromEmpty n, dAA r.1, dAA r.2, dAA a, dA z, dP p, dM m]}\n"
def all (n : Nat) : String := nested n ++ fields n ++ "\n"
end Rand
