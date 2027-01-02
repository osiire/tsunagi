#!/usr/bin/env python3
"""small.py LEAN.H EXT.TXT: writes small.h, the functions of Lean that take and give only numbers of a fixed size, in the C of Lean itself. EXT.TXT is what `Ext.lean` writes: all functions that Lean has in C, with their types. What `own.h` and `num.h` have already is left out. And it writes Known.lean: the names of all that the headers have, so that the generator can say what is missing."""
import re, subprocess, sys
H = open(sys.argv[1]).read()
open("small.h", "w").close()
here = subprocess.run(["./cc", "-E", "-dD", "-w", "-x", "c", "own.h"], capture_output=True, text=True, check=True).stdout
T = {"uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double", "float"}
def source(c):
    m = re.search(r"^static inline [^\n;{]*\b%s\([^)]*\) \{" % re.escape(c), H, re.M)
    if not m: return None
    i, d = m.end(), 1
    while d: d += {"{": 1, "}": -1}.get(H[i], 0); i += 1
    return H[m.start():i]
done, out, left = {}, [], []
def take(c):
    """Whether it and all that it needs can be had."""
    if c in done: return done[c]
    s = source(c)
    if s is None or "obj" in s.split("{")[0]: done[c] = bool(re.search(r"\bsmall_%s\(" % c[5:], here)) if c.startswith("lean_") else True; return done[c]
    done[c] = all([take(d) for d in set(re.findall(r"\blean_\w+(?=\()", s)) - {c}])
    if done[c]: out.append(re.sub(r"\blean_(\w+)(?=\()", r"small_\1", s).replace("static inline", "INL"))
    return done[c]
wraps = []
for l in open(sys.argv[2]):
    p, c, r, a, m, _ = l.rstrip("\n").split("\t"); a = [x for x in a.strip("[]").split(", ") if x]
    if r not in T or not set(a) <= T or not a or m.startswith("Std.") or re.search(r"\b%s\b" % p, here): continue
    if re.fullmatch(r"(U?Int\d+|[UI]Size|Bool|Float|Float32|Char)_.*", p[2:]) and take(c):
        wraps.append(f"INL {r} {p}({', '.join(f'{t} {chr(97 + i)}' for i, t in enumerate(a))}) {{ return {c.replace('lean_', 'small_')}({', '.join(chr(97 + i) for i in range(len(a)))}); }}")
    else: left.append(p)
small = "\n".join(["// Made by small.py from the `lean.h` of Lean, which is under the Apache License 2.0 (Copyright (c) 2018 Microsoft Corporation). Not changed by hand.", *out, *wraps]) + "\n"
open("small.h", "w").write(small)
names = sorted(set(re.findall(r"\bp_\w+(?=\()", here + small)) | set(re.findall(r"#define (p_\w+)", here)))
open("Known.lean", "w").write("/-! Made by small.py: the functions of Lean that the headers have. -/\ndef Own.known : List String := \"" + " ".join(names) + "\".splitOn \" \"\n")
print("left out:", *left)
