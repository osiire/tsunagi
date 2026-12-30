#!/usr/bin/env python3
"""How texts with quotes, line breaks and signs for terminals stand in a line of the log: compares what runs, `putFast`, with what Python says, byte by byte, for many texts."""
import json, random, subprocess, sys, tempfile, build
failed = 0; rnd = random.Random(11)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:900])
# A line in is a text in JSON. A line out is one of the log with it, as message and as value.
PROGRAM = """
partial def go (input : IO.FS.Stream) (output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  match json.read line with
  | some (.text s) => output.write ((({ name := "a", level := .info, message := s, fields := [("v", .text s)] } : log.Event).line .json "now").push 10)
  | _ => output.write "null\\n".toUTF8
  go input output
def main : IO Unit := do go (← IO.getStdin) (← IO.getStdout)
"""
def marked(s): return "".join("\\" + c if c in '"\\' else f"\\u{ord(c):04x}" if ord(c) < 32 or 127 <= ord(c) < 160 else c for c in s)
texts = ["", "plain", '"', "\\", "\n", '""', 'a"', '"a', 'ab"c\n' * 50, "日本語 ✓ ü", "\u0080", "\u009f", "\u00a0", "a\u009bb", "\u00bf\u0080\u00c2", '{"a": "b\\n"}', "x" * 5000 + "\n" + "y" * 5000]
texts += [chr(i) for i in range(400)] + ["ab" + chr(i) + "cd" for i in range(400)]
some = [chr(i) for i in (0, 9, 10, 13, 31, 32, 34, 92, 126, 127, 128, 0x9b, 0x9f, 0xa0, 0xbf, 0xc0, 0xc2, 0x7ff, 0x800, 0xffff, 0x10000, 0x10ffff)]
for share in (1, 12, 200): texts += ["".join(rnd.choice(some) if rnd.randrange(share) == 0 else rnd.choice("abc é") for _ in range(rnd.randrange(1, 400))) for _ in range(1500)]
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "marks", PROGRAM, build.HEAD.replace("TsunagiHttp\n", "TsunagiHttp public import Tsunagi.Log\n")); check("the program", ok, out)
    if ok:
        r = subprocess.run([d + "/marks"], input="".join(json.dumps(s, ensure_ascii=False) + "\n" for s in texts).encode(), capture_output=True)
        got = r.stdout.split(b"\n")[:-1]; want = [f'{{"time":"now","level":"info","name":"a","message":"{marked(s)}","v":"{marked(s)}"}}'.encode() for s in texts]
        check("a line for each", len(got) == len(texts), (len(got), len(texts), r.stderr))
        wrong = [(w, g) for w, g in zip(want, got) if w != g]; check(f"{len(texts)} texts", not wrong, (len(wrong), wrong[:1]))
sys.exit(failed > 0)
