"""Tests `gzip`: what it packs, all at once and piece by piece, the zlib of Python must unpack to the same."""
import build, glob, gzip, os, random, subprocess, sys, tempfile, zlib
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
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
