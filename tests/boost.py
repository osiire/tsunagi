#!/usr/bin/env python3
"""boost.py [NAME...]: the tsu compiler and its runtime against Lean. The same functions are made by both and must say the same, with the address sanitizer, also when the memory of loops is tidied in almost every round. And where a cell is copied or something is missing in C, the error must be at the right line. NAMEs are `copies lacks limited headers loops nest prims small`, a number for functions at random with that seed, and `n` with a number for calculations with large numbers."""
import build, concurrent.futures, os, re, subprocess, sys, tempfile, time; began = time.time()
ROOT = build.ROOT; HERE = ROOT + "/tests/boost"; LEAN = ROOT + "/.toolchain/lean-" + open(ROOT + "/lean-toolchain").read().split(":v")[1].strip() + "-linux"
CC = ["cc", "-g", "-O1", "-DCHECK", "-ffp-contract=off", "-fno-strict-aliasing", "-w", "-pthread", f"-I{ROOT}/Tsunagi/Boost", f"-I{ROOT}/Tsunagi/Linux"]; LIBS = [f"-L{LEAN}/lib", "-l:libgmp.a", "-lm"]
ENV = {**build.ENV, "ASAN_OPTIONS": "detect_leaks=0"}; failed = 0
def say(ok, name, got="nothing was said"):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", name, f"({time.time() - began:.0f} s)" if ok else str(got)[:1500], flush=True)
def run(*a, **k):
    k.setdefault("cwd", ROOT); return subprocess.run(["nice", "-n", "19", *a], capture_output=True, text=True, env={**ENV, **k.pop("env", {})}, **k)
MAIN = """#include "r.c"
int main(void) { stay(); leave(0); here.at = here.end = 0; more(&here, 8);
  for (int i = 0; i < ROUNDS; i++) { again(); Bytes *r = (Bytes *)f_Rand_all(N(i)); fwrite(r->d, 1, r->size, stdout); }
  fprintf(stderr, "tidied %lu\\n", tidied); }
"""
def compare(name, text, rounds, path):
    """`Rand.all` of a file, by Lean and by the tsu compiler."""
    with tempfile.TemporaryDirectory() as d:
        env = {"LEAN_PATH": f"{d}:{path}"}; open(d + "/R.lean", "w").write(text)
        r = run("lean", "-o", "R.olean", "-i", "R.ilean", "-c", "R.c", "R.lean", env=env, cwd=d)
        if r.returncode: return say(False, name, r.stdout + r.stderr)
        open(d + "/Side.lean", "w").write(f"import R\ndef main : IO Unit := do for i in [0:{rounds}] do IO.print (Rand.all i)\n"); run("lean", "-c", "Side.c", "Side.lean", env=env, cwd=d)
        r = run("leanc", "-O1", "-w", "-o", d + "/lean", d + "/R.c", d + "/Side.c"); want = run(d + "/lean").stdout
        if r.returncode or not want: return say(False, name, "by Lean: " + r.stderr)
        open(d + "/Go.lean", "w").write(f'import Tsunagi.Boost.Emit\nimport R\nset_option maxHeartbeats 0\n#eval Tsunagi.Boost.Write.writeAll [``Rand.all] "{d}/r.c"\n'); r = run("lean", "Go.lean", env=env, cwd=d)
        if r.returncode or not os.path.exists(d + "/r.c"): return say(False, name, r.stdout + r.stderr)
        open(d + "/main.c", "w").write(MAIN)
        def both(way, more):
            r = run(*CC, *more, f"-DROUNDS={rounds}", "-fsanitize=address,undefined", "-o", d + "/c" + str(len(more)), d + "/main.c", *LIBS)
            if r.returncode: return say(False, name + way, r.stderr)
            p = run(d + "/c" + str(len(more))); said = [l for l in p.stderr.split("\n") if "rror" in l]; tidied = int((re.findall(r"^tidied (\d+)$", p.stderr, re.M) or ["0"])[0])
            say(p.returncode == 0 and p.stdout == want and not said, f"{name}{way}", (p.returncode, said[:4], [(a, b) for a, b in zip(want.split("\n"), p.stdout.split("\n")) if a != b][:1]))
            if more and name.startswith("functions at random"): say(tidied > 0, f"{name}: something was tidied", tidied)
        with concurrent.futures.ThreadPoolExecutor(2) as two: list(two.map(both, ("", ", tidied all the time"), ([], ["-DCHUNK=256", "-DTIDY=0", "-DTIMES=0"])))
def told(d, name, mark, pattern):
    """The errors of a program against its lines with `-- MARK WHAT`."""
    text = open(f"{HERE}/{name}.lean").read(); ok, out = build.build(d, name, text, "")
    want = {(i, w) for i, l in enumerate(text.split("\n"), 1) if (m := re.search(f"-- {mark} ([\\w .]+)$", l)) for w in m[1].split()}; got = set()
    for i, l in re.findall(r"^error: \S+Main.lean:(\d+): (.*)", out, re.M):
        m = re.search(pattern, l.replace("`far` changes", "")); got.add((int(i), m[1] if m else l))
    say(not ok and want == got, f"errors at their lines: {name}", (want ^ got, out[-800:] if not got else ""))
def limited(d):
    ok, out = build.build(d, "limited", "tsu function little -> ok (most : nat) := ok 1000000000\ntsu main\n  little\n  limitMemory\n    | ok | err => exit status=0\n"); say(not ok and "`limitMemory` cannot be used" in out, "no `limitMemory`", out[-900:])
def listed(d, path):
    r = run("lean", HERE + "/List.lean", env={"LEAN_PATH": path, "LIST": d + "/list"}); return r.returncode == 0, r.stdout
def one(name, d, path):
    made = lambda *a: run(sys.executable, *a)
    if name == "copies": told(d, "Copies", "COPIES", r"`(\w+)`(?= is| changes|\. That|,| again|\.)")
    elif name == "lacks": told(d, "Lacks", "LACKS", r"`(\S+)` of Lean")
    elif name == "limited": limited(d)
    elif name == "headers":
        os.mkdir(d + "/h"); r = made(HERE + "/headers.py", LEAN + "/include/lean/lean.h", d + "/list", d + "/h")
        for f in ("small.h", "Known.lean"): say(r.returncode == 0 and open(f"{d}/h/{f}").read() == open(f"{ROOT}/Tsunagi/Boost/{f}").read(), f"{f} is what `headers.py` writes", r.stderr)
    elif name == "loops":
        text = open(HERE + "/Loops.lean").read(); want = None; build.BOOST = True
        ok, out = build.build(d, "loops", text, "")
        if not ok: return say(False, name, out)
        p = f"{d}/loops.project"; r = run("lake", "build", "main", cwd=p); want = run(p + "/.lake/build/bin/main").stderr
        r = run(*CC, "-DTIDY=0", "-DTIMES=0", "-DCHUNK=128", "-fsanitize=address", "-o", d + "/t", p + "/.lake/build/boost/main.c", *LIBS); got = run(d + "/t") if r.returncode == 0 else r
        say(want and want == run(d + "/loops").stderr, "loops over cells"); say(want == got.stderr, "loops over cells, tidied all the time", got.stderr[-600:])
    else:
        f = f"{d}/{name}.lean"; rounds = 3 if name[0] == "n" and name != "nest" else 12
        if name in ("nest", "prims"): text = open(f"{HERE}/{name.capitalize()}.lean").read(); title = {"nest": "arrays in arrays and objects", "prims": "texts, bytes and functions as values"}[name]
        else:
            r = made(HERE + "/small.py", d + "/list", f) if name == "small" else made(HERE + "/nums.py", name[1:], "150", f) if name[0] == "n" else made(HERE + "/rand.py", name, "60", f)
            if r.returncode: return say(False, name, r.stderr)
            text = open(f).read(); title = "numbers of a fixed size" if name == "small" else f"large numbers at random, {name[1:]}" if name[0] == "n" else f"functions at random, {name}"
        compare(title, text, rounds, path)
if __name__ == "__main__":
    names = sys.argv[1:] or ["copies", "lacks", "limited", "headers", "loops", "nest", "prims", "small", "1", "2", "3", "n1", "n2"]; build.BOOST = True
    r = subprocess.run(["nice", "-n", "19", "lake", "build", "Tsunagi.Boost.Steps", "Tsunagi.Boost.Straight", "tsunagi-boost"], cwd=ROOT, env=ENV, capture_output=True, text=True)
    if r.returncode: print("FAIL the tsu compiler", r.stdout, r.stderr); sys.exit(1)
    path = run("lake", "env", "printenv", "LEAN_PATH", cwd=ROOT).stdout.strip()
    with tempfile.TemporaryDirectory() as d:
        if {"headers", "small"} & set(names): say(*[(ok, "the functions that Lean has in C", out) for ok, out in [listed(d, path)]][0])
        with concurrent.futures.ThreadPoolExecutor(4) as many: list(many.map(lambda n: one(n, d, path), names))
    print(f"{failed} failed" if failed else "pass"); sys.exit(failed > 0)
