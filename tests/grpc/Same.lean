/-! Reads messages of `all.proto`, and writes them again: each has four bytes before it with its length. What cannot be read comes back as `!`. -/
def all_ (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty; let mut i := 0
  for _ in [0:b.size] do
    if i + 4 > b.size then break
    let n := ((b[i]!.toNat * 256 + b[i+1]!.toNat) * 256 + b[i+2]!.toNat) * 256 + b[i+3]!.toNat
    let r := match odd.v1.All.read (b.extract (i + 4) (i + 4 + n)) with | some m => m.write | none => "!".toUTF8
    out := (((out.push (r.size / 16777216).toUInt8).push (r.size / 65536).toUInt8).push (r.size / 256).toUInt8).push r.size.toUInt8 ++ r; i := i + 4 + n
  return out
tsu function nothing -> ok (all : bytes) := ok .empty
tsu function add (all : bytes, data : bytes) -> ok (all : bytes) := ok (all ++ data)
tsu function same (all : bytes) -> ok (data : bytes) := ok (all_ all)
tsu main
  nothing
  openInput input=conn
    | err => exit status=1
  repeat
    receive most=65536
      | got => add; continue
      | eof => break
      | err => close it=conn; exit status=1
      | again =>
        after seconds=60
        waitRead
          | ready => continue
          | timeout | err => close it=conn; exit status=1
  close it=conn
  same
  write data=data
    | err => exit status=1
  exit status=0
