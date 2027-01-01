#!/usr/bin/env python3
"""states.py PORT: an answer in pieces. The library knows how much of it is missing, and lets nobody send more."""
import build, os, socket, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); failed = 0
PROGRAM = '''tsu part pieces (conn : http.owing, size : nat) -> full | short | tooMuch
  http.begin status=200 type="text/plain" seconds=2
    | failed => return short
  http.more data="one " seconds=2
    | tooMuch =>
      http.«end»
        | short => return tooMuch
      return tooMuch
    | failed => return short
  http.more data="two " seconds=2
    | tooMuch =>
      http.«end»
        | short => return tooMuch
      return tooMuch
    | failed => return short
  http.«end»
    | short => return short
  return full
tsu part visit (conn : connection) -> done
  http.readHead seconds=1
    | tooLong => http.answer status=431 body="long"; return done
    | late => http.answer status=408 body="late"; return done
    | gone => close it=conn; return done
  startsWith data=request start="GET /exact "
    | yes =>
      pieces size=8
        | short | tooMuch => return done
      return done
  startsWith data=request start="GET /more "
    | yes =>
      pieces size=5
        | short | tooMuch => return done
      return done
  startsWith data=request start="GET /less "
    | yes =>
      pieces size=100
        | short | tooMuch => return done
      return done
  http.answer status=404 body="no"
  return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=%d
    | failed => exit status=1
  repeat
    door.next most=9
      | over | failed => exit status=1
    guest.spawn
''' % PORT
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:500])
def ask(data, wait=0):
    with socket.create_connection(("127.0.0.1", PORT), 5) as s:
        for piece in data: s.sendall(piece); time.sleep(wait)
        got = b""
        while p := s.recv(65536): got += p
        return got.split(b"\r\n\r\n", 1)
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "p", PROGRAM.replace("        | short | tooMuch => return done\n", "", 1)); check("outcomes that nobody handles", not ok and "have no `|` line" in out, out)
    ok, out = build.build(d, "p", PROGRAM); check("builds", ok, out)
    if ok:
        p = subprocess.Popen([d + "/p"], cwd=d); time.sleep(.3); fds = lambda: sorted(os.readlink(f"/proc/{p.pid}/fd/{f}") for f in os.listdir(f"/proc/{p.pid}/fd")); idle = fds()
        try:
            h, b = ask([b"GET /exact HTTP/1.1\r\n\r\n"]); check("all of it", b"Content-Length: 8" in h and b == b"one two ", (h, b))
            h, b = ask([b"GET /more HTTP/1.1\r\n\r\n"]); check("no more than the head said", b"Content-Length: 5" in h and b == b"one ", (h, b))
            h, b = ask([b"GET /less HTTP/1.1\r\n\r\n"]); check("less", b"Content-Length: 100" in h and b == b"one two ", (h, b))
            text = b"GET /exact HTTP/1.1\r\nA: b\r\n\r\n"
            check("a head cut at every place", all(ask([text[:i], text[i:]], .01)[1] == b"one two " for i in range(1, len(text))))
            check("a head byte by byte", ask([bytes([c]) for c in text], .005)[1] == b"one two ")
            full = b"GET /exact HTTP/1.1\r\nA: "; at = lambda n: full + b"a" * (n - len(full) - 4) + b"\r\n\r\n"
            check("4096 bytes", ask([at(4096)])[1] == b"one two "); check("4097 bytes", ask([at(4097)[:4096]])[1] == b"long")
            t = time.time(); r = ask([b"GET /ex"]); check("late", r[1] == b"late" and .8 < time.time() - t < 1.6, r)
            check("nothing left open", fds() == idle and p.poll() is None, (fds(), idle))
        finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
