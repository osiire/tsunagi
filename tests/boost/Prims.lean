namespace Rand
/-! Small functions of Lean that `own.h` has in C, with many inputs. `rand.sh prims` compares. -/
def words : List String := ["", "a", "abc", "äb", "a𝒫z", "zz", "ab", "漢字b", "\x00x"]
@[noinline] def one (s : String) (k : Nat) : String :=
  let c := "abz漢𝒫".toList.getD (k % 5) 'q'; let b := s.toUTF8
  let p : String.Pos.Raw := ⟨k⟩
  s!"{p.isValid s} {s.pushn c (k % 4)} {(String.Internal.posOf s c).byteIdx} {(String.Internal.offsetOfPos s p).repr} {(String.Internal.length s)} {(String.Internal.next s p).byteIdx} {String.Internal.extract s ⟨k % 3⟩ p} {(b.set! k 65).data.toList.map (·.toNat)} " ++
  s!"{(b.foldl (fun h x => h ^^^ x ||| k.toUInt8) 7).toNat} {(~~~ k.toUInt32).toNat} {(k.toUInt32 * 977 % (k % 4).toUInt32).toNat} {words.map fun t => match compare s t with | .lt => 0 | .eq => 1 | .gt => 2}"
/-- Functions of Lean handed on as they are: what says yes or no, and what is no object. -/
@[noinline] def both {α : Type} (f : α → α → Bool) (l : List α) : String := toString (l.map fun a => (l.map (f a)))
@[noinline] def made {α β : Type} [ToString β] (f : α → α → β) (l : List α) : String := toString (l.map fun a => (l.map (f a)))
@[noinline] def handed (s : String) (k : Nat) : String :=
  let n := [k, 3, 2 ^ 70, 0]; let c := ['a', 'z', s.front]; let u := [k.toUInt8, 3, 250]; let w := [k.toUInt64, 3, 0xffffffffffffffff]; let v := [k.toUInt32, 3, 0xffffffff]
  s!"{(s :: words).eraseDups} {n.eraseDups} {c.eraseDups} {u.eraseDups} {w.eraseDups} {v.eraseDups} {both (· == ·) (s :: words)} {both Nat.ble n} {both Nat.beq n} {both (fun a b => decide (a < b)) n}"
    ++ s!"{made UInt64.add w} {made UInt64.mul w} {made UInt32.add v} {made UInt8.add u} {made Nat.add n} {made Nat.gcd n} {made String.append [s, "q"]} {w.map UInt64.toNat} {u.map UInt8.toNat} {n.map Nat.toUInt64} {n.map UInt32.ofNat} {[s, "b"].map String.length} {[s, "b"].map String.hash} {[s, "b"].map String.toUTF8}"
/-- Functions of our own that take and give floats and words, handed on as values. -/
@[noinline] def through {α β : Type} (f : Nat → α → β) (k : Nat) (l : List α) : List β := l.map (f k)
@[noinline] def scaled (k : Nat) (x : Float) : Float := x * k.toFloat + 0.5
@[noinline] def scaled32 (k : Nat) (x : Float32) : Float32 := x * k.toFloat32 + 0.5
@[noinline] def halved (k : Nat) (x : UInt64) : UInt64 := x / 2 + k.toUInt64
@[noinline] def least (k : Nat) (x : UInt8) : Bool := x.toNat < k
@[noinline] def floats (k : Nat) : String :=
  let d := [1.5, -0.0, 1e-300, 1e300, k.toFloat]; let e : List Float32 := [1.5, -0.0, 1e-30, k.toFloat32]
  s!"{(through scaled k d).map Float.toBits} {(through scaled32 k e).map Float32.toBits} {through halved k [1, 0xffffffffffffffff]} {through least k [0, 3, 255]} {(through (fun k (x : Float) => (x, k)) k d).map fun (x, k) => (x.toBits, k)}"
def all (i : Nat) : String := String.join ((words.getD i "xy" :: words).map fun s => one s i ++ handed s i ++ "\n") ++ floats i ++ "\n"
end Rand
