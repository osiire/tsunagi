import Tsunagi.Gzip
def main : IO Unit := do
  let all ← IO.FS.readBinFile "gz.in"; let out ← IO.getStdout; let mut i := 0
  while i < all.size do
    let k := all[i]!.toNat + 256 * (all[i+1]!.toNat + 256 * all[i+2]!.toNat); i := i + 4
    let r := Tsunagi.gzip.pack (all.extract i (i + k)); i := i + k
    out.write ⟨#[r.size.toUInt8, (r.size / 256).toUInt8, (r.size / 65536).toUInt8, 0]⟩; out.write r
