"""Compares the forms and the JSON of `tsunagi-http` with those of Python, for many texts."""
import json, os, random, subprocess, sys, tempfile, urllib.parse, build
failed = 0; rnd = random.Random(7)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900])
SIGNS = "ab Z09-._~+&=%;?#/\\\"'<>\n\r\t\0\x1f\x7f\x80é漢あ😀\u2028\uffff"
texts = ["", "+", "%", "%2B", "a=b&c", "</script>", *SIGNS] + ["".join(rnd.choice(SIGNS) for _ in range(rnd.randrange(1, 25))) for _ in range(500)]
# As browsers write it, with all as %XX, and what makes no sense.
forms = [urllib.parse.urlencode(list(zip(l[::2], l[1::2]))) for l in (rnd.choices(texts, k=2 * rnd.randrange(1, 5)) for _ in range(200))] + ["", "a", "a=", "=a", "a&b", "a=b=c", "a=1&a=2", "%41%6a=%c3%A9", "a+b=c+d"]
odd = ["%", "a=%4", "%zz=1", "a=%ff", "a=%c3", "a=1&b=%", "%ed%a0%80"]
def value(depth):
    k = rnd.randrange(5 if depth == 0 else 7); return [None, rnd.random() < .5, rnd.randrange(-10**20, 10**20), rnd.choice(texts), rnd.randrange(100)][k] if k < 5 else [value(depth - 1) for _ in range(rnd.randrange(4))] if k == 5 else {rnd.choice(texts): value(depth - 1) for _ in range(rnd.randrange(4))}
values = [value(3) for _ in range(200)]
def lit(s): return '"' + "".join(f"\\u{ord(c):04x}" if ord(c) < 32 or 126 < ord(c) < 160 else "\\" + c if c in '"\\' else c for c in s) + '"'
def lean(v):
    if v is None: return ".null"
    if isinstance(v, bool): return f"(.bool {str(v).lower()})"
    if isinstance(v, int): return f"(.int ({v}))"
    if isinstance(v, str): return f"(.text {lit(v)})"
    if isinstance(v, list): return "(.list [" + ", ".join(map(lean, v)) + "])"
    return "(.object [" + ", ".join(f"({lit(k)}, {lean(x)})" for k, x in v.items()) + "])"
# Method, headers, scheme, and whether another site sent it. The host is `a.test:81`.
F, O = "sec-fetch-site", "origin"
SITES = [("GET", [(F, "cross-site"), (O, "http://b.test")], "", 0), ("HEAD", [(F, "cross-site")], "", 0), *[(m, [(F, "cross-site")], "", 1) for m in ("POST", "PUT", "DELETE", "PATCH", "get")], ("POST", [], "", 0),
    ("POST", [(F, "same-origin")], "", 0), ("POST", [(F, "none")], "", 0), ("POST", [(F, "same-site"), (O, "http://a.test:81")], "", 1), ("POST", [(F, "")], "", 1), ("POST", [(F, "new-word")], "", 1), ("POST", [(F, "same-origin"), (F, "cross-site")], "", 1), ("POST", [(F, "same-origin"), (O, "null")], "", 0),
    ("POST", [(O, "http://a.test:81")], "", 0), ("POST", [(O, "https://A.test:81")], "", 0), *[("POST", [(O, o)], "", 1) for o in ("null", "", "http://a.test", "http://a.test:810", "http://b.a.test:81", "a.test:81", "ftp://a.test:81", "http://a.test:81.b.test", "http://a.test:81/")],
    ("POST", [(O, "http://a.test:81"), (O, "http://b.test")], "", 1), ("POST", [(O, "http://a.test:81")], "https://", 1), ("POST", [(O, "https://a.test:81")], "https://", 0)]
with tempfile.TemporaryDirectory() as d:
    # One line in, one line out: base64 is not needed, since JSON itself carries every text.
    text = "def out (s : String) : IO Unit := IO.println s\n" + "def pairs (o : Option (List (String × String))) : String := (json.Value.option (o.map fun l => .list (l.map fun (k, v) => .list [k, v]))).line\n"
    text += "".join(f"#eval out (json.Value.list [{lit(t)}, http.fieldText {lit(t)}, .option ((http.fieldValue (http.fieldText {lit(t)})).map .text)]).line\n" for t in texts)
    text += "".join(f"#eval out (pairs (http.fieldsOf {lit(f)}))\n" for f in forms + odd) + "".join(f"#eval out ({lean(v)} : json.Value).line\n" for v in values)
    text += "".join(f'#eval out (json.Value.bool (({{ method := {lit(m)}, host := "a.test:81", headers := [{", ".join(f"({lit(k)}, {lit(v)})" for k, v in h)}] }} : http.Request).foreign {lit(s)})).line\n' for m, h, s, _ in SITES)
    ok, out = build.check(d, "forms", text, "import TsunagiHttp\nopen Tsunagi\n"); lines = out.split("\n")[:-1]; check("it runs", ok and len(lines) == len(texts) + len(forms) + len(odd) + len(values) + len(SITES), out[:900])
if failed: sys.exit(1)
def take(n): global lines; l, lines = lines[:n], lines[n:]; return l
wrong = [(t, l) for t, l in zip(texts, take(len(texts))) if json.loads(l) != [t, urllib.parse.quote(t, safe=""), t]]; check(f"{len(texts)} texts, as JSON and in an address", not wrong, wrong[:2])
want = lambda f: [[a, b] for a, b in urllib.parse.parse_qsl(f, keep_blank_values=True, errors="strict")]
wrong = [(f, l) for f, l in zip(forms, take(len(forms))) if json.loads(l) != want(f)]; check(f"{len(forms)} forms", not wrong, wrong[:2])
l = take(len(odd)); check("forms that make no sense", l == ["null"] * len(odd), l)
rest = take(len(values)); sites = take(len(SITES)); wrong = [x for x, l in zip(SITES, sites) if json.loads(l) != bool(x[3])]; check(f"{len(SITES)} requests, from here or from another site", not wrong, wrong); wrong = [(v, l) for v, l in zip(values, rest) if json.loads(l) != v]; check(f"{len(values)} values", not wrong, wrong[:2])
check("no tag and no new line in any of them", not any("<" in l or any(ord(c) < 32 for c in l) for l in rest))
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
