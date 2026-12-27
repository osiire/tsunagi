#!/usr/bin/env python3
"""plugin.py: `protoc-gen-tsunagi` with what the real `protoc` has sent it (`tests/grpc/requests.py`): the files here are what it makes, and what it makes of `all.proto` reads and writes messages just as `protoc` does."""
import build, os, random, subprocess, sys, tempfile
ROOT = build.ROOT; HERE = ROOT + "/tests/grpc"; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def fields(b):
    """The fields of a message, one after the other."""
    i = 0
    def number():
        nonlocal i; n = s = 0
        while True:
            c = b[i]; i += 1; n |= (c & 127) << s; s += 7
            if c < 128: return n
    while i < len(b):
        k = number()
        if k & 7 == 0: yield k >> 3, number()
        else: n = number(); yield k >> 3, b[i:i + n]; i += n
def packs(l): return b"".join(len(b).to_bytes(4, "big") + b for b in l)
def unpacks(b):
    out = []
    while b: n = int.from_bytes(b[:4], "big"); out.append(b[4:4 + n]); b = b[4 + n:]
    return out
r = subprocess.run(["nice", "-n", "19", "lake", "build", "protoc-gen-tsunagi"], cwd=ROOT + "/grpc", env=build.ENV, capture_output=True, text=True); check("it can be built", r.returncode == 0, r.stdout + r.stderr)
def plugin(b): return subprocess.run([ROOT + "/grpc/.lake/build/bin/protoc-gen-tsunagi"], input=b, capture_output=True, timeout=30).stdout
def made(name): return {d[1].decode(): d[15].decode() for n, v in fields(plugin(open(f"{HERE}/{name}.request", "rb").read())) if n == 15 for d in [dict(fields(v))]}
if failed: sys.exit(1)
if sys.argv[1:] == ["write"]:
    # For changes in the plugin: writes the files that belong to the project anew.
    for d, n in (("programs", "talk"), ("grpc", "google")):
        for p, t in made(n).items(): os.makedirs(os.path.dirname(f"{ROOT}/{d}/{p}"), exist_ok=True); open(f"{ROOT}/{d}/{p}", "w").write(t)
for d, n, count in (("programs", "talk", 1), ("grpc", "google", 7)):
    m = made(n); check(f"the files of `{n}` are as they stand here", len(m) == count and all(open(f"{ROOT}/{d}/{p}").read() == t for p, t in m.items()), list(m))
request = open(HERE + "/talk.request", "rb").read()
check("proto2 is refused", b"proto3" in dict(fields(plugin(request.replace(b"proto3", b"proto2")))).get(1, b""), plugin(request.replace(b"proto3", b"proto2"))[:200]); check("nonsense is refused", 1 in dict(fields(plugin(b"\xff\xff"))))
with tempfile.TemporaryDirectory() as d:
    text = made("all")["All.lean"]; head = "module\npublic import Tsunagi\n" + "".join(l + "\n" for l in text.split("\n") if l.startswith("public import"))
    ok, out = build.build(d, "same", text[text.index("set_option"):] + "\nend\npublic section\nopen Tsunagi\n" + open(HERE + "/Same.lean").read(), head); check("the program", ok, out)
    if failed: sys.exit(1)
    same = lambda l: unpacks(subprocess.run([d + "/same"], input=packs(l), capture_output=True, timeout=60).stdout)
    good = unpacks(open(HERE + "/all.messages", "rb").read()); got = same(good); bad = [(i, a.hex(), b.hex()) for i, (a, b) in enumerate(zip(good, got)) if a != b]
    check(f"{len(good)} messages of protoc are read and written as they were", len(got) == len(good) > 100 and not bad, (len(got), len(bad), bad[:1]))
    rnd = random.Random(int(os.environ.get("SEED", "1"))); wrong = []
    for _ in range(4000):
        b = bytearray(rnd.choice(good)) or bytearray(b"\0")
        for _ in range(rnd.randrange(1, 4)): b[rnd.randrange(len(b))] = rnd.randrange(256)
        wrong.append(bytes(b[:rnd.randrange(len(b) + 1)] if rnd.random() < .3 else b))
    once = same(wrong); left = [b for b in once if b != b"!"]; check("4000 broken ones do no harm, and what can be read is read again as the same", len(once) == 4000 and 100 < len(left) < 3900 and same(left) == left, (len(once), len(left)))
    def deep(n):
        b = b""
        for _ in range(n): b = bytes([18]) + (bytes([len(b)]) if len(b) < 128 else bytes([len(b) & 127 | 128, len(b) >> 7]) if len(b) < 1 << 14 else bytes([len(b) & 127 | 128, len(b) >> 7 & 127 | 128, len(b) >> 14])) + b
        return b"\xea\x01" + (bytes([len(b) & 127 | 128, len(b) >> 7 & 127 | 128, len(b) >> 14])) + b
    got = same([deep(90), deep(20000)]); check("a tree that is 90 deep is read, and one that is 20000 deep is refused", got[1:] == [b"!"] and len(got[0]) > 150, [len(x) for x in got])
sys.exit(1 if failed else 0)
