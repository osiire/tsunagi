import OwnWork
def le (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat + 256 * b[i+1]!.toNat + 65536 * b[i+2]!.toNat + 16777216 * b[i+3]!.toNat
def main (args : List String) : IO Unit := do
  let all ← IO.FS.readBinFile (args[0]! : String)
  if let some out := args[1]? then
    let h ← IO.FS.Handle.mk (out : String) .write
    let mut i := 0
    while i < all.size do
      let k := le all i
      let r := Own.one (all.extract (i + 4) (i + 4 + k)) (1798000000 + i)
      h.write (.mk #[r.size.toUInt8, (r.size / 256).toUInt8, (r.size / 65536).toUInt8, 0]); h.write r
      i := i + 4 + k
  else
    let mut i := 0
    for what in ["load", "browser"] do
      let k := le all i; let b := all.extract (i + 4) (i + 4 + k)
      let mut best := 1000000000
      for _ in [0:7] do
        let mut s := 0
        let a ← IO.monoNanosNow
        for j in [0:20000] do s := s + (Own.one b (1798000000 + j)).size
        let t := ((← IO.monoNanosNow) - a) / 20000
        if s > 0 && t < best then best := t
      IO.println s!"{what}: {best} ns"
      i := i + 4 + k
