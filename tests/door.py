#!/usr/bin/env python3
"""door.py PORT: who comes in through `door.next`, how many at a time, and what happens when the computer has no more open files. PORT must be free."""
import build, signal, socket, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
# Says how many are here to who comes in, and lets everybody stay until they go.
PROGRAM = """tsu function number (arguments : texts) -> ok (most : nat, files : nat) := ok ((arguments[0]?.bind (·.toNat?)).getD 1) ((arguments[1]?.bind (·.toNat?)).getD 1000)
tsu function hello (guests : nat) -> ok (data : bytes) := ok s!"<{guests}>".toUTF8
tsu part guest (conn : connection, seat : door.seat) -> ok
  door.count
  hello
  net.sendAll seconds=5
    | failed => close it=conn; door.leave; return ok
  after seconds=60
  net.receiveBy most=100
    | got | eof | late | failed => close it=conn; door.leave; return ok
tsu part stopper -> never
  http.untilStopped
    | failed => exit status=9
  http.drain seconds=1
    | late => exit status=3
  exit status=0
tsu main
  arguments
    | err => exit status=9
  number
  stopper.spawn
  net.listenOn port=%d
    | failed => exit status=1
  limitOpen most=files
    | err => close it=socket; exit status=8
  repeat
    door.next
      | over => print text="over\\n"; door.rest
      | failed => exit status=7
    guest.spawn
""" % PORT
HEAD = "module\npublic import Tsunagi public import TsunagiHttp\npublic section\nopen Tsunagi\n"
def connect():
    for _ in range(200):
        try: s = socket.create_connection(("127.0.0.1", PORT), 5); return s
        except ConnectionRefusedError: time.sleep(.02)
    raise SystemExit("FAIL nobody listens")
def hears(s, seconds=5):
    s.settimeout(seconds)
    try: return s.recv(99)
    except TimeoutError: return "nothing"
    except OSError as e: return type(e).__name__
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "app", PROGRAM, HEAD); check("it is built", ok, out[-3000:])
    if not ok: sys.exit(1)
    def start(*a): global p; p = subprocess.Popen([d + "/app", *map(str, a)], stderr=subprocess.PIPE)
    try:
        start(3); l = [connect() for _ in range(3)]; got = [hears(s) for s in l]; check("three come in", all(x in (b"<1>", b"<2>", b"<3>") for x in got), got)
        more = [connect() for _ in range(2)]; got = hears(more[0], .3); check("the fourth has to wait", got == "nothing", got)
        l[1].close(); got = hears(more[0]), hears(more[1], .3); check("until somebody goes, and the fifth still does", got == (b"<3>", "nothing"), got)
        for s in (l[0], l[2], more[0]): s.close()
        got = hears(more[1]); more[1].close(); check("then the fifth too", got in (b"<1>", b"<2>", b"<3>"), got)
        n = 0
        for _ in range(300): s = connect(); n += hears(s)[:1] == b"<"; s.close()
        check("no seat is lost", n == 300, n)
        l = [connect() for _ in range(3)]; [hears(s) for s in l]; out_ = connect(); t = time.time(); p.send_signal(signal.SIGTERM); got = hears(out_); r = p.wait(5); check("the end: who waits outside is not let in, and it does not wait longer than it was told", got[:1] != b"<" and r == 3 and .9 < time.time() - t < 2 and p.stderr.read() == b"over\n", (got, r, time.time() - t))
        # All files are open. So it waits for somebody to go, and does not end.
        start(500, 40); connect().close(); l = [connect() for _ in range(60)]; time.sleep(.3); got = [hears(s, .02) for s in l]; n = sum(x != "nothing" for x in got); check("no more open files", 10 < n < 40 and p.poll() is None, (n, got))
        for s, x in zip(l, got): x != "nothing" and s.close()
        got = [hears(s) for s, x in zip(l, got) if x == "nothing"]; check("the others come in when these go", len(got) == 60 - n and all(x[:1] == b"<" for x in got), got)
        p.send_signal(signal.SIGTERM); r = p.wait(5); check("and it ends", r in (0, 3), r)
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
