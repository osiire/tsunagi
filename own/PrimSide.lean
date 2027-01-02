namespace Rand
/-! Small functions of Lean that `own.h` has in C, with many inputs. `rand.sh prims` compares. -/
def words : List String := ["", "a", "abc", "äb", "a𝒫z", "zz", "ab", "漢字b", "\x00x"]
@[noinline] def one (s : String) (k : Nat) : String :=
  let c := "abz漢𝒫".toList.getD (k % 5) 'q'; let b := s.toUTF8
  let p : String.Pos.Raw := ⟨k⟩
  s!"{p.isValid s} {s.pushn c (k % 4)} {(String.Internal.posOf s c).byteIdx} {(String.Internal.offsetOfPos s p).repr} {(String.Internal.length s)} {(String.Internal.next s p).byteIdx} {String.Internal.extract s ⟨k % 3⟩ p} {(b.set! k 65).data.toList.map (·.toNat)} " ++
  s!"{(b.foldl (fun h x => h ^^^ x ||| k.toUInt8) 7).toNat} {(~~~ k.toUInt32).toNat} {(k.toUInt32 * 977 % (k % 4).toUInt32).toNat} {words.map fun t => match compare s t with | .lt => 0 | .eq => 1 | .gt => 2}"
def all (i : Nat) : String := String.join ((words.getD i "xy" :: words).map fun s => one s i ++ "\n")
end Rand
