"""Compares how `json.read` reads JSON with how Python does, for much that is right and more that is nearly right. Then long and deep ones."""
import json, random, subprocess, sys, tempfile, time, build
from decimal import Decimal
failed = 0; rnd = random.Random(11)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900])
# A line in is a body in hexadecimal digits. A line out is what was read, written again. With `quiet` it says only whether there was something.
PROGRAM = """
def nibble (b : UInt8) : UInt8 := if b < 58 then b - 48 else b - 87
partial def bytes (l : ByteArray) (i : Nat) (done : ByteArray) : ByteArray := if i + 1 < l.size then bytes l (i + 2) (done.push (nibble l[i]! * 16 + nibble l[i + 1]!)) else done
partial def go (input : IO.FS.Stream) (quiet : Bool) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let j := json.readBytes (bytes line.trimAsciiEnd.copy.toUTF8 0 .empty)
  IO.println (if quiet then (if j.isSome then "some" else "none") else match j with | some j => j.line | none => "none")
  go input quiet
def main (arguments : List String) : IO Unit := do go (← IO.getStdin) (arguments == ["quiet"])
"""
def refuse(_): raise ValueError
def half(v): return any(0xd800 <= ord(c) < 0xe000 for c in v) if isinstance(v, str) else any(map(half, v)) if isinstance(v, (list, tuple)) else False
def decimal(s):
    _, digits, e = Decimal(s).as_tuple(); n = int("".join(map(str, digits)))
    while n and n % 10 == 0: n //= 10; e += 1
    return ("decimal", (-n if s[0] == "-" else n), e if n else 0)
def python(b):
    """Objects as pairs, so that order and names that are there twice count. Python also takes `NaN` and half characters."""
    try: v = json.loads(b.decode(), parse_constant=refuse, parse_float=decimal, object_pairs_hook=lambda l: ("object", l))
    except ValueError: return "none"
    return "none" if half(v) else v
def same(b, line):
    want = python(b); got = "none" if line == "none" else python(line.encode())
    return repr(want) == repr(got)
TEXTS = ["", "a", "é漢😀", "\"\\/", "\n\t\b\f\r\0\x1f\x7f", "\u2028", "</script>", "\\u0041"]
def number(): return rnd.choice(["0", "-0", "7", "-12", "1.5", "0.0", "-0.25", "1e3", "1E+3", "2.50e-7", "1.5E2", "0e0", "10", "9007199254740993", "1e999999999999"])
def text():
    s = rnd.choice(TEXTS); return json.dumps(s, ensure_ascii=rnd.random() < .5) if rnd.random() < .7 else rnd.choice(['"\\/"', '"\\u00E9\\u00e9"', '"\\uD83D\\uDE00"', '"\\ud83d"', '"\\ude00\\ud83d"', '"\\ud83d\\u0041"', '"\\udbff\\udfff"', '"\\ud7ff\\ue000"'])
def space(): return rnd.choice(["", "", "", " ", "\n", "\t\r "])
def some(depth):
    k = rnd.randrange(4 if depth == 0 else 8)
    if k == 0: v = rnd.choice(["null", "true", "false"])
    elif k == 1: v = number()
    elif k < 4: v = text()
    elif k < 6: v = "[" + (",".join(some(depth - 1) for _ in range(rnd.randrange(4))) or space()) + "]"
    else: v = "{" + (",".join(space() + text() + space() + ":" + some(depth - 1) for _ in range(rnd.randrange(4))) or space()) + "}"
    return space() + v + space()
def spoil(s):
    for _ in range(rnd.choice([1, 1, 2, 3])):
        i = rnd.randrange(len(s) + 1); s = s[:i] + rnd.choice(["", "", *"[]{},:\"\\ue0-+.19tn \n\x01\x0b\u00a0٣_"]) + s[i + rnd.randrange(2):]
    return s
right = [some(rnd.randrange(4)) for _ in range(5000)]
odd = ["", " ", "nul", "nulll", "True", "NaN", "Infinity", "-", "+1", "01", "-01", "00", "1.", ".5", "1e", "1e+", "1.e1", "0x1", "1_000", "--1", "1 2", "[1,]", "[,]", "{,}", "{\"a\":1,}", "{1:2}", "{\"a\" 1}", "[1}", "{\"a\":1]", "]", "[[]", "\"", "\"\\\"", "\"\\u12\"", "\"\\u 123\"", "\"\\u+123\"", "\"\\x41\"", "\"\n\"", "'a'", "\"a\"\"b\"", "\"a\"1", "1\"a\"", "[1 2]", "// a\n1", "\ufeff1", "1\0"]
bodies = [s.encode() for s in right + [spoil(s) for s in right for _ in range(4)] + odd] + [b'"\xff"', b'"\xc3"', b'"\xed\xa0\x80"', b"\xff\xfe1\x00"]
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "json", PROGRAM, "module\npublic import Tsunagi.Data\npublic section\nopen Tsunagi\n"); check("it builds", ok, out)
    if failed: sys.exit(1)
    def run(bodies, *a):
        r = subprocess.run([d + "/json", *a], input="".join(b.hex() + "\n" for b in bodies), capture_output=True, text=True, timeout=100)
        return r.stdout.split("\n")[:-1] if r.returncode == 0 else [f"ended with {r.returncode}", r.stderr[-300:]]
    lines = run(bodies); check("one answer for each", len(lines) == len(bodies), lines[-3:])
    wrong = [(b, l) for b, l in zip(bodies, lines) if not same(b, l)]; good = sum(l != "none" for l in lines)
    check(f"{len(bodies)} texts, {good} of them JSON", not wrong and good > 3000 and len(bodies) - good > 3000, wrong[:4])
    # The limits that `http/README.md` names.
    digits = lambda n: b"1" * n
    limits = [(b"[" * 500 + b"]" * 500, "some"), (b"[" * 501 + b"]" * 501, "none"), (b'{"a":' * 500 + b"1" + b"}" * 500, "some"), (b'{"a":' * 501 + b"1" + b"}" * 501, "none"),
        (b"[" + b",".join([b"[" * 499 + b"]" * 499] * 3) + b"]", "some"), (digits(1000), "some"), (digits(1001), "none")]
    got = run([b for b, _ in limits], "quiet"); check("how deep and how long", got == [w for _, w in limits], got)
    # Nobody can end the program with these, or keep it busy for long.
    n = 2_000_000
    big = {"a long text": (b'"' + b"a" * n + b'"', "some"), "a long list": (b"[" + b"1," * (n // 2) + b"1]", "some"), "a long object": (b"{" + b'"a":1,' * (n // 6) + b'"a":1}', "some"), "escapes": (b'"' + b"\\u0041" * (n // 6) + b'"', "some"),
        "only [": (b"[" * n, "none"), "only {": (b'{"a":' * (n // 5), "none"), "a long number": (digits(n), "none"), "spaces": (b" " * n, "none"), "only \\": (b'"' + b"\\" * n, "none")}
    for name, (b, want) in big.items():
        t = time.time(); got = run([b], "quiet"); t = time.time() - t
        check(f"2 MB: {name}, {t:.2f} s", got == [want] and t < 10, (got, t))
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
