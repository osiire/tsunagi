#!/usr/bin/env python3
"""Compares `Decimal` with that of Python: reading, writing, calculating, and each way to round."""
import json, random, subprocess, sys, tempfile, build
import decimal; from decimal import Decimal as D
decimal.getcontext().prec = 400; failed = 0; rnd = random.Random(5)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:900])
# A line in is a word and what it needs, with a tab between them.
PROGRAM = """
def ways : List Rounding := [.halfUp, .halfEven, .down, .up, .floor, .ceiling]
def shown (a : Option Decimal) : String := match a with | some a => a.text | none => "none"
def answer (l : List String) : String := match l with
  | ["read", s] => shown (Decimal.read s)
  | ["any", s] => shown (Decimal.readAny s)
  | ["json", s] => shown ((json.read s).bind json.Value.asDecimal)
  | ["both", a, b] => match Decimal.read a, Decimal.read b with
    | some a, some b => s!"{a + b} {a - b} {a * b} {-a} {a.abs} {max a b} {min a b} {decide (a < b)} {decide (a ≤ b)} {a == b} {compare a b == .lt}".replace "true" "True" |>.replace "false" "False"
    | _, _ => "none"
  | ["one", a] => match Decimal.read a with | some a => s!"{a.short} {a.whole} {a.json.line} {(json.read a.json.line).bind json.Value.asDecimal}" | none => "none"
  | ["round", a, n] => match Decimal.read a with | some a => " ".intercalate (ways.map fun how => (a.round n.toNat! how).text) | none => "none"
  | ["rat", a, b, n] => match Decimal.read a, Decimal.read b with | some a, some b => " ".intercalate (ways.map fun how => (Decimal.ofRat (a.rat / b.rat) n.toNat! how).text) | _, _ => "none"
  | ["div", a, b, n] => match Decimal.read a, Decimal.read b with | some a, some b => " ".intercalate (ways.map fun how => shown (a.div b n.toNat! how)) | _, _ => "none"
  | _ => "what?"
partial def go (input : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  -- Only the end of the line, as there may be a space before it.
  IO.println (answer ((line.dropEnd 1).toString.splitOn "\\t"))
  go input
def main : IO Unit := do go (← IO.getStdin)
"""
HEAD = "module\npublic import Tsunagi public import Tsunagi.Data\npublic section\nopen Tsunagi\n"
WAYS = [decimal.ROUND_HALF_UP, decimal.ROUND_HALF_EVEN, decimal.ROUND_DOWN, decimal.ROUND_UP, decimal.ROUND_FLOOR, decimal.ROUND_CEILING]
def text(x): x = x if x else abs(x); return f"{x:f}"
def number():
    n = rnd.randrange(10 ** rnd.randrange(1, rnd.choice([4, 20, 60]))); k = rnd.choice([0, 1, 2, 2, 3, 10, 40]); s = str(n).zfill(k + 1)
    if rnd.random() < .3: s = s[:-1] + rnd.choice("05")
    return rnd.choice(["", "-"]) + (s if k == 0 else s[:-k] + "." + s[-k:])
def rounded(x, n, how): return text(x.quantize(D(1).scaleb(-n), rounding=how))
def divided(a, b, n):
    """Python would round twice, so from whole numbers: what is just enough to see on which side of the middle it is."""
    if not b: return " ".join(["none"] * 6)
    from fractions import Fraction; q = Fraction(a) / Fraction(b) * 10 ** n; whole = q.numerator // q.denominator; rest = q - whole; near = D(whole) + (D(0) if rest == 0 else D(".25") if rest < Fraction(1, 2) else D(".5") if rest == Fraction(1, 2) else D(".75"))
    return " ".join(text(near.quantize(D(1), rounding=how).scaleb(-n)) for how in WAYS)
ask = []; want = []
def one(line, answer): ask.append("\t".join(map(str, line))); want.append(answer)
for s, w in [("12.50", "12.50"), ("0", "0"), ("-0", "0"), ("-0.00", "0.00"), ("007.10", "7.10"), ("-0.05", "-0.05")] + [(s, "none") for s in ["", "-", ".", ".5", "5.", "-.5", "+1", "--1", "1e5", "1E5", "NaN", "Infinity", "1.2.3", "1_0", "1,0", " 1", "1 ", "٣", "１", "1.-5", "0x1", "1.5-"]]: one(["read", s], w)
for s, w in [("12.50", "12.50"), ("7", "7"), ("-1.5e-3", "-0.0015"), ("1e3", "1000"), ("1.25e1", "12.5"), ("1e1000", "1" + "0" * 1000), ("1e1001", "none"), ("1e999999999999", "none"), ("1e-999999999999", "none"), ('"1"', "none"), ("null", "none")]: one(["json", s], w)
for s, w in [("1.5E+10", "15000000000"), ("1.5e-3", "0.0015"), ("-1.23E-2", "-0.0123"), ("1E3", "1000"), ("0E-3", "0.000"), ("1.250e1", "12.50"), ("1.250e3", "1250"), ("12.50", "12.50"), ("1e1000", "1" + "0" * 1000)] + [(s, "none") for s in ["1e1001", "1e-1001", "1e999999999999", "1e", "1e+", "e5", ".5e1", "5.e1", "1e1.5", "1e5e5", "1e--5", "+1e5", "1 e5", "1e 5", "1e5 ", "1_0e5", "1e1_0", "1e٣", ""]]: one(["any", s], w)
for a, b, n in [("1", "3", 5), ("2", "3", 5), ("-1", "3", 0), ("1", "0", 2), ("1", "0.00", 2), ("0", "-3", 2), ("1", "-8", 2), ("-1", "-8", 2), ("0.05", "0.1", 0), ("10", "4", 0), ("-10", "4", 0)]: one(["div", a, b, n], divided(D(a), D(b), n))
for x in ["2.5", "3.5", "-2.5", "-3.5", "0.5", "-0.5", "2.4999", "2.5001", "-0.001", "999.995", "0.00"]:
    for n in (0, 1, 2, 5): one(["round", x, n], " ".join(rounded(D(x), n, how) for how in WAYS))
for _ in range(4000):
    a, b = number(), rnd.choice([number, number, number, lambda: a + ("0" if "." in a else ".0")])(); x, y = D(a), D(b); n = rnd.choice([0, 1, 2, 5, 30])
    one(["read", a], text(x))
    # As Python writes it with an exponent, which is as Java does.
    k = rnd.randrange(-60, 60); one(["any", f"{x.scaleb(k):E}"], text(x.scaleb(k)))
    # The larger of two that are the same is either; so there only the numbers are compared, below.
    one(["both", a, b], " ".join([text(x + y), text(x - y), text(x * y), text(-x), text(abs(x)), text(max(x, y)), text(min(x, y)), str(x < y), str(x <= y), str(x == y), str(x < y)]))
    one(["round", a, n], " ".join(rounded(x, n, how) for how in WAYS)); one(["div", a, b, n], divided(x, y, n))
    if y: one(["rat", a, b, n], divided(x, y, n))
    s = text(x.normalize() if x else D(0)); s = s if "." in s else text(D(int(x))) if x == int(x) else s; one(["one", a], (s, x))
def same(line, w, got):
    l = line.split("\t")
    if l[0] == "one":
        s, x = w; g = got.replace("(some ", "").replace(")", "").split(" "); return g[0] == s and g[1] == (str(int(x)) if x == int(x) else "none") and json.loads(g[2], parse_float=D, parse_int=D) == x and g[3] == text(x)
    if l[0] == "both" and D(l[1]) == D(l[2]): g, w = got.split(" "), w.split(" "); return g[:5] + g[7:] == w[:5] + w[7:] and D(g[5]) == D(w[5]) and D(g[6]) == D(w[6])
    return got == w
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "exact", PROGRAM, HEAD); check("the program", ok, out)
    if not ok: sys.exit(1)
    r = subprocess.run([d + "/exact"], input="\n".join(ask) + "\n", capture_output=True, text=True, timeout=60); got = r.stdout.split("\n")[:-1]
    bad = [(a, w, g) for a, w, g in zip(ask, want, got) if not same(a, w, g)]; check(f"{len(ask)} answers", len(got) == len(ask) and not bad, (len(got), len(bad), bad[:3], r.stderr[-300:]))
    ok, out = build.check(d, "literals", """example : (12.50 : Decimal) = ⟨1250, 2⟩ := rfl
example : (2.5e3 : Decimal) = 2500 := rfl
example : (0.1 : Decimal) + 0.2 == 0.3 := by decide
example : (1.5 : Decimal) == 1.50 && (-1.5 : Decimal) < -1.49 := by decide
example : ([1.10, 2, 3.05] : List Decimal).sum == 6.15 := by decide +kernel
example : (((7 : Nat) : Decimal), ((-7 : Int) : Decimal)) = (7, -7) := rfl
example : json.Value := .object [("price", (12.50 : Decimal))]
example : (2.345 : Decimal).round 2 == 2.35 := by decide +kernel
example : Decimal.ofRat (2 / 3) 2 == 0.67 := by decide +kernel
example (a : Decimal) : (Decimal.ofRat a.rat a.scale).rat = a.rat := Decimal.ofRat_back a _ _ (Nat.le_refl _)
/-- What one takes a part of and what is left are together the whole again. -/
example (a b : Decimal) : (a - b + b).rat = a.rat := by rw [Decimal.add_rat, Decimal.sub_rat]; grind
""", HEAD.replace("import Tsunagi.Data", "import Tsunagi.Data public meta import Tsunagi.Data")); check("in a program", ok, out)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
