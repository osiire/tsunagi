#!/usr/bin/env python3
"""threads.py: what the runtime of Lean starts by itself. In a program of `tsu` that is one thread, in which it runs, and no open files.
With `Std.Async` in it, libuv begins as Lean does it and works, in a program of `tsu` and in one of Lean alone. See `Tsunagi/Linux/runtime.c`."""
import os, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import build
failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
WAIT = "tsu main\n  afterMilliseconds milliseconds=2000\n  sleepUntil\n  exit status=0\n"
SLEEP = "def slept : IO String := do\n  let t ← IO.monoMsNow\n  (Std.Async.sleep 100 : Std.Async.Async Unit).block\n  return if (← IO.monoMsNow) - t < 100 then \"early\" else \"slept\"\n"
HEAD = "module\npublic import Tsunagi\npublic import Std.Async\npublic section\nopen Tsunagi\n"
with tempfile.TemporaryDirectory() as d:
    def make(name, text, head=build.HEAD):
        ok, out = build.build(d, name, text, head); check(f"{name} is built", ok, out); return ok
    def seen(name):
        """How many threads, and what is open besides the first three."""
        p = subprocess.Popen([f"{d}/{name}"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, close_fds=True); time.sleep(1)
        try: return len(os.listdir(f"/proc/{p.pid}/task")), sorted(os.readlink(f"/proc/{p.pid}/fd/{f}") for f in os.listdir(f"/proc/{p.pid}/fd") if int(f) > 2)
        finally: check(f"{name} ends", p.wait(10) == 0, p.returncode)
    if make("plain", WAIT):
        n, fds = seen("plain"); check("one thread, and the first one, which waits for it", n == 2, n); check("only its own epoll is open", fds == ["anon_inode:[eventpoll]"], fds)
    # The other two ways to make `main`.
    os.makedirs(d + "/graph.project"); open(d + "/graph.project/Parts.lean", "w").write(build.functions("Parts", build.HEAD + WAIT)[0])
    made = make("graph", "tsu graph\n", "module\npublic import Parts\n"); build.FUNCTIONS = True; made = make("functions", WAIT) and made; build.FUNCTIONS = False
    if made:
        for name in ("graph", "functions"): n, fds = seen(name); check(f"`tsu {name}` does the same", (n, len(fds)) == (2, 1), (n, fds))
    if make("both", WAIT, HEAD): n, fds = seen("both"); check("with `Std.Async`, one more for libuv", n == 3 and len(fds) > 1, (n, fds))
    if make("async", SLEEP + "def main : IO Unit := do IO.println (← slept)\n", HEAD):
        r = subprocess.run([d + "/async"], capture_output=True, text=True, timeout=20); check("a program of Lean alone waits with libuv", (r.returncode, r.stdout) == (0, "slept\n"), r)
print("FAILED" if failed else "pass"); sys.exit(failed > 0)
