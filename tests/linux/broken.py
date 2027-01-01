#!/usr/bin/env python3
"""broken.py PORT: connections that fail. What can be done with them, what the reason is, and answers that must arrive."""
import os, random, re, socket, struct, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/.."); import build as tools; PORT = int(sys.argv[1]); failed = 0
HEAD = '''tsu function number (why : reason) -> ok (n : nat) := ok (match why with | .refused => 40 | .reset => 41 | .inUse => 42 | .impossible => 43 | .timeout => 44 | _ => 45)
'''
def server(body):
    """A server whose clients do this."""
    return "tsu part visit (conn : connection) -> done\n" + re.sub(r"\bfinish\b", "return done", body) + f'''tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done
tsu main
  net.listenOn port={PORT}
    | failed => number; exit status=n
  repeat
    door.next most=9
      | over | failed => exit status=1
    guest.spawn
'''
CLIENT = '''tsu main
  address text="127.0.0.1:%d"
    | bad => exit status=1
  net.connectTo seconds=2
    | failed => number; exit status=n
  close it=conn
  exit status=0
'''
READ = '''  net.receiveSome seconds=%d
    | got | eof => close it=conn; exit status=2
    | failed => %s
'''
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:500])
with tempfile.TemporaryDirectory() as d:
    def build(name, text):
        ok, out = tools.build(d, name, HEAD + text); return int(not ok), out
    def start(name): p = subprocess.Popen([f"{d}/{name}"], cwd=d); time.sleep(.3); return p
    # Linux tells an error once. Whoever reads again would see a normal end.
    code, out = build("again", server(READ % (2, "\n      net.receiveSome seconds=2\n        | got | eof | failed => close it=conn; finish"))); check("read again after an error", code != 0 and "needs conn: connection, but 'conn' is handle" in out, out)
    code, out = build("again2", server("  send data=\"one\"\n    | err => close it=conn; finish\n    | done => close it=conn; finish\n    | part => send data=\"two\"\n        | done | part | err => close it=conn; finish\n")); check("something new before the rest", "needs conn: connection, but 'conn' is unsent" in out, out)
    code, out = build("half", server("  send data=\"one\"\n    | done | err => close it=conn; finish\n    | part => endSending\n        | ok | err => close it=conn; finish\n")); check("the end before the rest", "needs conn: connection, but 'conn' is unsent" in out, out)
    code, out = build("sent", server("  endSending\n    | err => close it=conn; finish\n  net.sendAll data=\"x\" seconds=1\n    | done | failed => close it=conn; finish\n")); check("send after the end", code != 0 and "'conn' is receiving" in out, out)
    code, out = build("read", server(READ % (1, "number; close it=conn; exit status=n"))); check("builds", code == 0, out)
    if code == 0:
        p = start("read"); second = subprocess.run([d + "/read"], timeout=5).returncode; check("the port is in use", second == 42, second)
        s = socket.create_connection(("127.0.0.1", PORT)); s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); s.close()
        check("broken off", p.wait(5) == 41, p.returncode)
        p = start("read"); s = socket.create_connection(("127.0.0.1", PORT)); check("too slow", p.wait(5) == 44, p.returncode); s.close()
    code, out = build("client", CLIENT % PORT); r = subprocess.run([d + "/client"], timeout=5).returncode if code == 0 else out; check("nobody listens", r == 40, r)
    def errors(name, part):
        code, out = build(name, server(f'''  http.readHead seconds=2
    | gone => close it=conn; finish
    | late => http.answer status=408 body="late"; finish
    | tooLong => http.{part} status=431 body="long"; finish
  http.answer status=200 body="ok"
  finish
''')); p = start(name); bad = 0
        fds = lambda: sorted(os.readlink(f"/proc/{p.pid}/fd/{f}") for f in os.listdir(f"/proc/{p.pid}/fd")); idle = fds()
        try:
            for i in range(40):
                with socket.create_connection(("127.0.0.1", PORT), 5) as s:
                    got = b""
                    try:
                        s.sendall(b"GET /" + b"a" * 3000000 + b"\r\n\r\n"); s.shutdown(socket.SHUT_WR)
                        while x := s.recv(999): got += x
                    except OSError: bad += 1; continue
                    bad += b"431" not in got
            time.sleep(.3); return bad, fds() == idle
        finally: p.kill(); p.wait()
    r = errors("rude", "answer"); print(f"     closing at once: {r[0]} of 40 clients see an error")
    r = errors("gentle", "refuse"); check("a long request gets its answer", r == (0, True), r)
    # Three pieces of different sizes to clients that read a little now and then: each byte must be there once and in order.
    code, out = build("pieces", """def bytesFrom (start size : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity size
  for i in [start:start + size] do b := b.push (.ofNat ((i * i / 251 + i) % 256))
  return b
tsu cell all : bytes := bytesFrom 0 3000000
tsu function piece (from_ : nat, to : nat) -> ok (data : bytes) reads all := ok (all.extract from_ to)
""" + server("".join(f"  piece from_={x} to={y}\n  net.sendAll seconds=5\n    | failed => close it=conn; finish\n" for x, y in ((0, 1), (1, 2000003), (2000003, 3000000))) + "  close it=conn\n  finish\n"))
    check("three pieces build", code == 0, out)
    if code == 0:
        p = start("pieces"); want = bytes((i * i // 251 + i) % 256 for i in range(3000000)); rnd = random.Random(1)
        try:
            ss = [socket.socket() for _ in range(8)]; got = {c: b"" for c in ss}; there = list(ss)
            for c in ss: c.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 20000); c.connect(("127.0.0.1", PORT))
            while there:
                c = rnd.choice(there); x = c.recv(rnd.choice([1, 777, 30000, 500000])); got[c] += x
                if not x: there.remove(c)
                if rnd.random() < .02: time.sleep(.001)
            check("each byte once and in order", all(g == want for g in got.values()), [len(g) for g in got.values()])
        finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
