# tidybroken.py: tidy.h broken on purpose, one thing at a time. Random functions, and a program whose loops write into a cell, must notice each.
import subprocess, os, sys, concurrent.futures as F
os.chdir(os.path.expanduser("~/.cache/tsunagi-ownership/spike")); src = open("tidy.h").read(); W = "rnd/tb"; os.makedirs(W, exist_ok=True)
CASES = [("as it is", "", ""),
 ("what was written into cells is forgotten", "for (size_t i = 0; i < nslots; i++) toSee(slots[i]);", ""),
 ("older arrays are not looked at", "*k = end; for (uint64_t i = from; i < end; i++) toSee(&b->d[i]);", ""),
 ("an older array is looked at only as far as the first time", "if (from < end) {", "if (!from) {"),
 ("what lies in the first piece is not looked at", "(size_t)((uint8_t *)o - T.m->d) < T.m->size", "0"),
 ("what is in a moved array stays", "c->d[i] = b->d[i]; toSee(&c->d[i]);", "c->d[i] = b->d[i];"),
 ("a longer head of a moved array brings nothing", "for (uint64_t i = c->used; i < end; i++) { c->d", "for (uint64_t i = c->used; !c->used && i < end; i++) { c->d"),
 ("texts do not move", "if (p->tag == TEXT) bytesMove((Bytes *)p);", "if (0);"),
 ("what a function has with it stays", "for (uint32_t i = 0; i < c->have; i++) toSee(&c->a[i]); }\n    else", "}\n    else"),
 ("large numbers do not move", "if (o->size && young(o->d))", "if (0)"),
 ("what has moved moves again", "if (o->tag == MOVED) { *s = o->f[0]; continue; }", "if (o->tag == MOVED) o = (Obj *)o->f[0];"),
 ("the last input is not brought along", "for (int i = 0; i < n; i++) toSee(&x[i]);", "for (int i = 0; i + 1 < n; i++) toSee(&x[i]);")]
FLAGS = "-O1 -g -I. -DCHECK -DTIDY=0 -DTIMES=0 -fsanitize=address -fno-strict-aliasing -w -pthread".split()
def run(i, seed, ch):
    name, a, b = CASES[i]; assert src.count(a) >= 1 or not a, name
    d = f"{W}/{i}-{seed}-{ch}"; os.makedirs(d, exist_ok=True); open(d + "/tidy.h", "w").write(src.replace(a, b) if a else src); open(d + "/own.h", "w").write(open("own.h").read())
    open(d + "/main.c", "w").write(open(f"{W}/{seed}.c").read())
    r = subprocess.run(["./cc", f"-I{d}", *FLAGS, f"-DCHUNK={ch}", "-o", d + "/x", d + "/main.c"], capture_output=True, text=True)
    if r.returncode: return i, "GCC " + r.stderr[:200]
    try: q = subprocess.run([d + "/x"], stdout=subprocess.PIPE, stderr=(subprocess.STDOUT if seed == "loop" else subprocess.DEVNULL), timeout=40, env={"ASAN_OPTIONS": "detect_leaks=0"})
    except subprocess.TimeoutExpired: return i, "hangs"
    want = open(f"{W}/{seed}.want", "rb").read()
    return i, "same" if q.returncode == 0 and q.stdout == want else "FOUND"
seeds = sys.argv[1:]
with F.ThreadPoolExecutor(6) as p: l = list(p.map(lambda a: (a[1], *run(*a)), [(i, s, c) for i in range(len(CASES)) for s in seeds for c in (128, 4096)]))
for i, c in enumerate(CASES): r = [f"{s}:{x}" for s, j, x in l if j == i]; print("found " if any("FOUND" in x or "hangs" in x for x in r) else "same  ", c[0], "" if i else r)
