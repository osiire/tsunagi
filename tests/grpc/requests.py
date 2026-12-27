#!/usr/bin/env python3
"""requests.py: makes the files `*.request` and `all.messages` here anew, with the real `protoc` in Docker (the image of `real.py`). `tests/plugin.py` needs them, but not `protoc`. Only for changes in a `.proto` file."""
import os, random, shutil, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = HERE + "/../.."; r = random.Random(1)
def quote(b): return '"' + "".join(f"\\{c:03o}" for c in b) + '"'
def word(): return "".join(r.choice(["a", "ü", "日", "🙂", "\n", " ", "x"]) for _ in range(r.randrange(8)))
def number(bits, signed): return r.choice([0, 1, 127, 128, 300, 2**(bits - signed) - 1, *([-1, -128, -2**(bits - 1)] if signed else []), r.randrange(-2**(bits - 1), 2**(bits - 1)) if signed else r.randrange(2**bits)])
def double(): return r.choice(["0", "-0.0", "1.5", "nan", "inf", "-inf", "1e-300", str(r.uniform(-1e9, 1e9))])
def inner(): return "{" + (f"x: {number(32, 1)} " if r.random() < .7 else "") + (f"kind: {r.choice(['A', 'B', '77'])}" if r.random() < .5 else "") + "}"
def tree(depth): return "{" + f"name: {quote(word().encode())} " + "".join("children " + tree(depth - 1) for _ in range(r.randrange(3) if depth else 0)) + ("leaf { back " + tree(depth - 1) + "}" if depth and r.random() < .3 else "") + "}"
def value(depth): return "{" + r.choice(["null_value: NULL_VALUE", f"number_value: {double()}", f"string_value: {quote(word().encode())}", "bool_value: true", *(["struct_value " + struct(depth - 1), "list_value {" + "".join("values " + value(depth - 1) for _ in range(r.randrange(3))) + "}"] if depth else [])]) + "}"
def struct(depth): return "{" + "".join(f'fields {{ key: "{k}" value {value(depth)} }}' for k in range(r.randrange(3))) + "}"
FIELDS = {"a": double, "b": lambda: r.choice(["0", "-0.0", "1.5", "nan", "inf", "0.1"]), "c": lambda: number(32, 1), "d": lambda: number(64, 1), "e": lambda: number(32, 0), "f": lambda: number(64, 0), "g": lambda: number(32, 1), "h": lambda: number(64, 1), "i": lambda: number(32, 0), "j": lambda: number(64, 0), "k": lambda: number(32, 1), "l": lambda: number(64, 1),
          "m": lambda: r.choice(["true", "false"]), "n": lambda: quote(word().encode()), "o": lambda: quote(r.randbytes(r.randrange(200))), "maybe": lambda: number(32, 1), "color": lambda: r.choice(["COLOR_NONE", "COLOR_RED", "COLOR_BLUE", "5", "-9"]), "one": inner, "when": lambda: f"{{seconds: {number(64, 1)} nanos: {number(32, 1)}}}", "tree": lambda: tree(4), "json": lambda: struct(3)}
MANY = {"many": lambda: number(32, 1), "texts": FIELDS["n"], "loose": lambda: number(32, 1), "colors": FIELDS["color"], "doubles": double}
def message():
    p = r.choice([.1, .5, 1]); out = [f"{k}: {f()}" if k not in ("one", "when", "tree", "json") else f"{k} {f()}" for k, f in FIELDS.items() if r.random() < p]
    out += [f"{k}: {f()}" for k, f in MANY.items() if r.random() < p for _ in range(r.randrange(5))]
    if r.random() < p: out += [f"counts {{ key: {quote(k.encode())} value: {number(32, 1)} }}" for k in {word() for _ in range(3)}] + [f"inners {{ key: {k} value {inner()} }}" for k in {number(64, 1) for _ in range(3)}]
    if r.random() < p: out.append(r.choice([f"text: {quote(word().encode())}", "inner " + inner(), f"end: {number(32, 1)}"]))
    return "\n".join(out)
with tempfile.TemporaryDirectory() as d:
    os.makedirs(d + "/Talk"); shutil.copy(ROOT + "/programs/Talk/talk.proto", d + "/Talk"); shutil.copy(HERE + "/all.proto", d); N = 200
    for i in range(N): open(f"{d}/{i}.txt", "w").write(message() if i else "")
    open(d + "/dump", "w").write("#!/bin/sh\ncat > /d/$DUMP.request\n"); os.chmod(d + "/dump", 0o755)
    google = " ".join(f"google/protobuf/{x}.proto" for x in ("any", "duration", "empty", "field_mask", "struct", "timestamp", "wrappers"))
    subprocess.run(["docker", "run", "--rm", "--cpuset-cpus", ",".join(map(str, sorted(os.sched_getaffinity(0)))), "--network", "none", "-u", str(os.getuid()), "-v", d + ":/d", "--entrypoint", "sh", "tsunagi-grpc-peer", "-ec", f'''cd /d; p() {{ DUMP=$1; export DUMP; shift; protoc --plugin=protoc-gen-dump=/d/dump --dump_out=/d -I/d -I/usr/include "$@" 2> /dev/null || test -s $DUMP.request; }}
        p talk Talk/talk.proto; p all all.proto; p google {google}; i=0; while [ $i -lt {N} ]; do protoc --deterministic_output --encode=odd.v1.All -I/d -I/usr/include all.proto < $i.txt > $i.bin; i=$((i+1)); done'''], check=True)
    for n in ("talk", "all", "google"): shutil.copyfile(f"{d}/{n}.request", f"{HERE}/{n}.request")
    open(HERE + "/all.messages", "wb").write(b"".join(len(b).to_bytes(4, "big") + b for i in range(N) for b in [open(f"{d}/{i}.bin", "rb").read()]))
