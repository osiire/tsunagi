#!/usr/bin/env python3
"""early.py PORT: a connection that is still being made must not pass for one that is there."""
import os, socket, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/.."); import build; PORT = int(sys.argv[1])
PROGRAM = '''tsu main
  address text="127.0.0.1:%d"
    | bad => exit status=9
  connect
    | err => exit status=2
  connected
    | err => close it=conn; exit status=3
  close it=conn
  exit status=4
''' % PORT
with tempfile.TemporaryDirectory() as d, socket.socket() as full, socket.socket() as a, socket.socket() as b, socket.socket() as c:
    ok, out = build.build(d, "x", PROGRAM)
    if not ok: sys.exit(out)
    full.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1); full.bind(("127.0.0.1", PORT)); full.listen(5)
    ready = subprocess.run([d + "/x"], timeout=9).returncode
    print("ok  " if ready == 4 else "FAIL", "one that is there:", ready)
    full.listen(0)  # with one in the queue, Linux leaves the next ones waiting
    for s in (a, b, c): s.setblocking(False); s.connect_ex(("127.0.0.1", PORT))
    early = subprocess.run([d + "/x"], timeout=9).returncode
    print("ok  " if early == 3 else "FAIL", "one that is not there yet:", early)
sys.exit((ready, early) != (4, 3))
