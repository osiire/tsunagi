import Tsunagi.Gzip
def main (a : List String) : IO Unit := do
  let all ← IO.FS.readBinFile a[0]!; let d := all.extract 0 a[1]!.toNat!; let k := a[2]!.toNat!
  let mut r := Tsunagi.gzip.pack d
  let s ← IO.monoNanosNow
  for i in [0:k] do r := Tsunagi.gzip.pack (if i % 2 == 0 then d.push 32 else d.push 33)
  let e ← IO.monoNanosNow
  IO.eprintln s!"Lean: {d.size} bytes -> {(Tsunagi.gzip.pack d).size}, {(e - s) / 1000 / k} us, {r.size}"
  (← IO.getStdout).write (Tsunagi.gzip.pack d)
