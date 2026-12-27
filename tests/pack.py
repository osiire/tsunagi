"""Tests `gzip`: what it packs, all at once and piece by piece, the zlib of Python must unpack to the same. And what it unpacks, broken files too, must be what zlib says."""
import build, glob, gzip, os, random, struct, subprocess, sys, tempfile, time, zlib
PROGRAM = '''tsu cell at_ : nat := 0
tsu function next (arguments : texts) -> all (from_ : text, to : text) | pieces (from_ : text, to : text) | done writes at_ :=
  match arguments with
  | [d, n] => if at_ ≥ n.toNat?.getD 0 then done at_ else (if at_ % 2 == 0 then all else pieces) s!"{d}/{at_ / 2}" s!"{d}/{at_ / 2}.{at_ % 2}" (at_ + 1)
  | _ => done at_
tsu function none -> ok (place : nat) := ok 0
tsu function cut (whole : bytes, place : nat) -> ok (data : bytes, place : nat) | done :=
  if place ≥ whole.size then done else ok (whole.extract place (place + 65536)) (place + 65536)

tsu part packed (whole : bytes) -> ok (whole : bytes)
  none
  gzip.begin data=out
  repeat
    cut
      | done => break
    gzip.piece
    join first=out second=data data=out
  gzip.finish
  join first=out second=data data=whole
  return ok

tsu main (outside : outside)
  arguments
    | err => exit status=9
  repeat
    next
      | done => exit status=0
      | all =>
        placeOf text=from_
          | bad => exit status=8
        loadFile
          | missing | err => exit status=7
        gzip.pack data=data
        placeOf text=to
          | bad => exit status=8
        saveFile
          | err => exit status=6
      | pieces =>
        placeOf text=from_
          | bad => exit status=8
        loadFile data=whole
          | missing | err => exit status=7
        packed
        placeOf text=to
          | bad => exit status=8
        saveFile data=whole
          | err => exit status=6
'''
UNPACK = '''tsu cell at_ : nat := 0
tsu function next (arguments : texts) -> one (from_ : text, to : text) | done writes at_ :=
  match arguments with
  | [d, n] => if at_ ≥ n.toNat?.getD 0 then done at_ else one s!"{d}/{at_}" s!"{d}/{at_}.un" (at_ + 1)
  | _ => done at_
tsu function good (data : bytes) -> ok (data : bytes) := ok ("ok".toUTF8 ++ data)
tsu function word (text : text) -> ok (data : bytes) := ok text.toUTF8

tsu main (outside : outside)
  arguments
    | err => exit status=9
  repeat
    next
      | done => exit status=0
    placeOf text=from_
      | bad => exit status=8
    loadFile
      | missing | err => exit status=7
    gzip.unpack most=3000000
      | bad => word text="bad"
      | tooLong => word text="tooLong"
      | ok => good
    placeOf text=to
      | bad => exit status=8
    saveFile
      | err => exit status=6
'''
def judge(b):
    """What zlib says. Python itself lets zeros stand behind the last file."""
    out = b""
    if not b: return b"bad"
    try:
        while b:
            o = zlib.decompressobj(31); out += o.decompress(b, 3000001 - len(out))
            if len(out) > 3000000: return b"tooLong"
            if not o.eof: return b"bad"
            b = o.unused_data
    except zlib.error: return b"bad"
    return b"ok" + out
def zipped(b, level=6, how=0, w=31): o = zlib.compressobj(level, 8, w, 8, how); return o.compress(b) + o.flush()
def strange():
    """Codes of all kinds, with nothing in the block but its end. The lengths: of 18 (many zeros) and 1, then of the symbols 255 and 256 and of a distance."""
    f = lambda x, k: "".join(str(x >> i & 1) for i in range(k)); out = []
    for L, many, one, zero in [({18: 1, 1: 1}, "1", "0", None), ({18: 2, 1: 1}, "10", "0", None), ({18: 2, 1: 1, 0: 2}, "11", "0", "10")]:
        for kinds in ((1, 1, 1), (0, 1, 1), (1, 1, 0), (0, 1, 0), (1, 0, 1)):
            if zero is None and 0 in kinds: continue
            for end in "01":
                b = "1" + f(2, 2) + f(0, 10) + f(14, 4) + "".join(f(L.get(x, 0), 3) for x in (16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1)) + many + f(127, 7) + many + f(106, 7) + "".join(one if k else zero for k in kinds) + end
                b += "0" * (-len(b) % 8); out.append(zipped(b"")[:10] + int(b[::-1], 2).to_bytes(len(b) // 8, "little") + bytes(8))
    return out
def dear():
    """A megabyte of blocks as short as can be, each with codes of its own, and nothing in them."""
    f = lambda x, k: "".join(str(x >> i & 1) for i in range(k)); L = {18: 1, 1: 1}
    b = "0" + f(2, 2) + f(0, 10) + f(14, 4) + "".join(f(L.get(x, 0), 3) for x in (16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1)) + "1" + f(127, 7) + "1" + f(106, 7) + "0001"
    b = b * (8000000 // len(b)) + "1" + f(1, 2) + "0000000"; b += "0" * (-len(b) % 8)
    return zipped(b"")[:10] + int(b[::-1], 2).to_bytes(len(b) // 8, "little") + bytes(8)

if sys.argv[1:] == ["apart"]:  # the same in other threads
    for a, b in (("gzip.piece\n", "gzip.pieceApart\n"), ("gzip.pack data", "gzip.packApart data")): assert a in PROGRAM; PROGRAM = PROGRAM.replace(a, b)
    assert "gzip.unpack most" in UNPACK; UNPACK = UNPACK.replace("gzip.unpack most", "gzip.unpackApart most")
failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
r = random.Random(3); lean = b"".join(open(p, "rb").read() for p in sorted(glob.glob(build.ROOT + "/Tsunagi/**/*.lean", recursive=True)))
files = {"nothing": b"", "one byte": b"a", "two": b"ab", "three": b"abc", "zeros": bytes(300000), "two in turn": b"ab" * 70000, "all bytes": bytes(range(256)) * 300, "noise": r.randbytes(200000), "a bit of noise": r.randbytes(70), "text": lean,
         "exactly a piece": lean[:65536], "one more": lean[:65537], "exactly a block": lean[:131072], "far apart": (x := r.randbytes(200)) + bytes(32768 - 200) + x + bytes(32769 - 200) + x}
# Counts like those of Fibonacci lead to the longest codes, which must be made shorter. Bytes with such counts repeat themselves, and then the copies change the counts: so the codes are looked at alone as well.
CODES = """open Tsunagi.gzip
def fibonacci : (n a b : Nat) → List Nat | 0, _, _ => [] | n + 1, a, b => a :: fibonacci n b (a + b)
/-- Whether a code with these lengths can be told apart, and leaves nothing out. -/
def fits (most : Nat) (l : Array Nat) : Bool := l.all (· ≤ most) && (l.toList.filter (· > 0)).foldl (fun n x => n + 2 ^ (most - x)) 0 == 2 ^ most
#guard (huffman (fibonacci 30 1 1).toArray).any (· > 15)
#guard [2, 5, 15, 17, 25, 30].all fun n => fits 15 (lengths 15 30 (fibonacci n 1 1).toArray)
#guard [2, 5, 8, 10, 19].all fun n => fits 7 (lengths 7 30 (fibonacci n 1 1).toArray)
#guard fits 15 (lengths 15 30 (Array.replicate 286 1))
"""
f = [1, 1]
while sum(f) < 130000: f.append(f[-1] + f[-2])
l = [i for i, k in enumerate(f) for _ in range(k)]; r.shuffle(l); files["long codes"] = bytes(l)
for i in range(400):
    k, n = r.choice([1, 2, 3, 20, 256]), r.choice([4, 10, 257, 258, 259, 300, 5000, 20000]); b = bytes(r.randrange(k) for _ in range(n))
    files[f"random {i}"] = b"".join(b[(j := r.randrange(n)):j + r.randrange(300)] for _ in range(40)) if i % 3 == 0 else b
with tempfile.TemporaryDirectory() as d:
    ok, out = build.check(d, "codes", CODES, "import Tsunagi.Gzip\n"); check("no code is too long", ok, out)
    ok, out = build.build(d, "p", PROGRAM, build.HEAD.replace("public import TsunagiHttp", "public import Tsunagi.Gzip")); check("builds", ok, out)
    if ok:
        os.mkdir(d + "/f")
        for i, b in enumerate(files.values()): open(f"{d}/f/{i}", "wb").write(b)
        p = subprocess.run([d + "/p", d + "/f", str(2 * len(files))], capture_output=True, timeout=60); check("runs", p.returncode == 0, p)
        bad, larger = [], []
        for i, (n, b) in enumerate(files.items()):
            for k in (0, 1):
                try: z = open(f"{d}/f/{i}.{k}", "rb").read(); same = gzip.decompress(z) == b or "another"; larger += [(n, k, len(z))] * (len(z) > len(b) + 20 + 10 * (len(b) // 65536 + 1))
                except Exception as e: same = e
                if same is not True: bad.append((n, k, same))
            if n == "text": check("text gets as small as with zlib at its fastest", len(open(f"{d}/f/{i}.0", "rb").read()) < len(zlib.compress(b, 1)))
        check(f"{len(files)} files, packed in both ways, are the same again", not bad, bad[:5]); check("and never much larger", not larger, larger[:5])
    ok, out = build.build(d, "u.bin", UNPACK, build.HEAD.replace("public import TsunagiHttp", "public import Tsunagi.Gzip")); check("builds", ok, out)
    if ok:
        os.mkdir(d + "/u"); head = b"\x1f\x8b\x08\x1f" + bytes(6) + b"\3\0abc" + b"name\0" + b"what it is\0"; head += struct.pack("<H", zlib.crc32(head) & 65535)
        l = [zipped(b, k, h) for b in (b"", b"a", lean, bytes(2000000), r.randbytes(300000)) for k in (0, 1, 6, 9) for h in range(5)]
        l += [b"", zipped(lean[:9]) + zipped(b"") + zipped(lean[:99]), head + zipped(lean, w=-15) + struct.pack("<II", zlib.crc32(lean), len(lean)), zipped(bytes(3000000)), zipped(bytes(3000001)), zipped(bytes(100000000), 9)]
        o = zlib.compressobj(9, 8, -15, 8, 0, lean[:3000]); x = o.compress(lean[:3000]) + o.flush(); l.append(zipped(lean[:3000]) + zipped(b"")[:10] + x + struct.pack("<II", zlib.crc32(lean[:3000]), 3000))  # copies from the file before it
        l += strange(); small = [zipped(lean[:n], k, h) for n in (5, 60, 900, 6000) for k in (1, 9) for h in (0, 2, 4)]
        for i in range(3000):
            b = bytearray(r.choice(small)); k = r.random()
            if k < .2: b = b[:r.randrange(len(b))]
            elif k < .3: b += r.randbytes(r.choice([1, 9, 30]))
            elif k < .4: b = b[:10] + r.randbytes(r.randrange(200))
            else:
                for _ in range(r.choice([1, 1, 3])): b[r.randrange(len(b))] ^= 1 << r.randrange(8)
            l.append(bytes(b))
        def unpack(l):
            for i, b in enumerate(l): open(f"{d}/u/{i}", "wb").write(b)
            t = time.time(); p = subprocess.run([d + "/u.exe", d + "/u", str(len(l))], capture_output=True, timeout=60); return p, time.time() - t, [open(f"{d}/u/{i}.un", "rb").read() for i in range(len(l))] if p.returncode == 0 else []
        os.rename(d + "/u.bin", d + "/u.exe"); p, _, got = unpack(l); check("runs, and says nothing", p.returncode == 0 and not p.stderr, p)
        want = [judge(b) for b in l]; bad = [(i, g[:20], w[:20]) for i, (g, w) in enumerate(zip(got, want)) if g != w]; check(f"{len(l)} files, many of them broken: the same as zlib says", got and not bad, bad[:5])
        check("of all kinds", want.count(b"bad") > 1000 and want.count(b"tooLong") == 2, (want.count(b"bad"), want.count(b"tooLong")))
        p, t, got = unpack([dear()]); check("what is dear to read has an end", got == [b"ok"] and t < 5, (t, p))
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
