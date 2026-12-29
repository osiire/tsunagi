#!/usr/bin/env python3
"""No text can end its line in the head of an answer: compares what runs, `plainHeaderFast`, with what Python says, for many texts."""
import json, random, subprocess, sys, tempfile, build
failed = 0; rnd = random.Random(7)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:900])
# A line in is a text in JSON. A line out is a head with it, also in JSON, so that every character can be seen.
PROGRAM = """
def head (s : String) : String := (String.fromUTF8? (http.headOf 200 0 s)).getD "no text"
def lines (s : String) : String := (String.fromUTF8? (http.headBytes { headers := [("X-Mine", s)] } (.size 0) true false 0)).getD "no text"
partial def go (input : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  match json.read line with
  | some (.text s) => IO.println (json.Value.list [.text (head s), .text (lines s)]).line
  | _ => IO.println "null"
  go input
def main : IO Unit := do go (← IO.getStdin)
"""
texts = ["", "text/plain", "a\r\nSet-Cookie: b=c", "\n", "a\n", "\nb", "\0", "a\x1fb", "a b", "\x7f", "é\nü", "\u0100", "\u0a0a\u0d0d", "日本\r語", "😀", "\U00010a0a\n😀", "\u2028\u0085"]
texts += [chr(i) for i in range(300)] + ["ab" + chr(i) + "cd" for i in range(300)]
some = [chr(i) for i in (0, 9, 10, 13, 31, 32, 33, 126, 127, 128, 0x7ff, 0x800, 0xffff, 0x10000, 0x10ffff)] + list("abc") * 12
texts += ["".join(rnd.choice(some) for _ in range(rnd.randrange(1, 40))) for _ in range(5000)]
def plain(s): return "".join(c for c in s if ord(c) >= 32)
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "headers", PROGRAM); check("the program", ok, out)
    if ok:
        r = subprocess.run([d + "/headers"], input="".join(json.dumps(s, ensure_ascii=False) + "\n" for s in texts), capture_output=True, encoding="utf-8")
        got = [json.loads(l) for l in r.stdout.split("\n") if l]
        check("an answer for each", len(got) == len(texts), (len(got), len(texts), r.stderr))
        wrong = [(s, g) for s, g in zip(texts, got) if not g or f"\r\nContent-Type: {plain(s)}\r\nContent-Length: 0\r\n" not in g[0] or f"\r\nX-Mine: {plain(s)}\r\n" not in g[1] or g[0].count("\n") != 5]
        check(f"{len(texts)} texts", not wrong, (len(wrong), wrong[:2]))
sys.exit(failed > 0)
