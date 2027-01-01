#!/usr/bin/env python3
"""drain.py PORT [tls]: how a web server ends. Whoever waits for an answer gets it, nobody new comes in, and all others are let go at once. PORT must be free."""
import build, os, signal, socket, ssl, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv; failed = 0; lock = threading.Lock()
def check(n, ok, got=""):
    global failed
    with lock: failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
PROGRAM = """tsu function route (request : http.Request) -> slow (seconds : nat) | stream | hello := match request.path with | "/slow" => slow 1 | "/stuck" => slow 30 | "/stream" => stream | _ => hello
tsu function answer_ -> ok (answer : http.Answer) := ok (.text "whole\\n")
tsu function events -> ok (answer : http.Answer) := ok { type := "text/event-stream", body := http.event "begun" }
tsu function lateText (tasks : nat) -> ok (text : text) := ok s!"late {tasks}\\n"
namespace app
tsu part client (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=5
      | over => return done
    route
      | slow => after; sleepUntil
      | stream =>
        events
        http.replyStream seconds=5
          | over => return done
        repeat
          after seconds=30
          httpEnd.comes.orRead
            | ok | err => http.breakOff; return done
            | late => continue
            | ready =>
              http.heard
                | over => return done
    answer_
    http.reply seconds=5
      | over => return done
end app
tsu use app as safeApp with http as https, connection as served
tsu part guest (conn : connection, seat : door.seat) -> ok
  app.client
  door.leave
  return ok
tsu part safeGuest (conn : connection, seat : door.seat, identity : identity) -> ok
  tlsServer.agree seconds=5
    | failed => door.leave; return ok
  safeApp.client
  door.leave
  return ok
tsu part stopper -> never
  http.untilStopped
    | failed => exit status=9
  print text="asked\\n"
  http.drain seconds=3
    | late => lateText; print; exit status=3
  exit status=0
tsu main
  stopper.spawn
  net.listenOn port=%d
    | failed => exit status=1
  print text="ready\\n"
""" % PORT
PROGRAM += """  repeat
    door.next most=50
      | over => print text="closed\\n"; door.rest
      | failed => exit status=1
    guest.spawn
""" if not TLS else """  loadFile name=".cert" data=certificate
    | missing | err => close it=socket; exit status=4
  loadFile name=".key" data=key
    | missing | err => close it=socket; exit status=4
  identityIn
    | bad => close it=socket; exit status=4
  repeat
    door.next most=50
      | over => print text="closed\\n"; door.rest
      | failed => exit status=1
    safeGuest.spawn
"""
HEAD = "module\npublic import Tsunagi public import TsunagiHttp.Https public import TsunagiHttp\npublic section\nopen Tsunagi\n"
class Client:
    def __init__(self, *ask):
        self.s = socket.create_connection(("127.0.0.1", PORT)); self.s.settimeout(8)
        if TLS: self.s = trust.wrap_socket(self.s, server_hostname="127.0.0.1")
        for a in ask: self.s.sendall(a)
    def rest(self):
        """All until the end, and when that was."""
        b = b""
        try:
            while x := self.s.recv(65536): b += x
        except (ConnectionResetError, ssl.SSLEOFError): b += b" reset"
        return b, time.time()
def get(path): return b"GET %s HTTP/1.1\r\nHost: a\r\n\r\n" % path
def start(): p = subprocess.Popen([d + "/app"], cwd=d, stderr=subprocess.PIPE); assert p.stderr.readline() == b"ready\n"; servers.append(p); time.sleep(.1); return p  # until it listens to signals
def end(p): r = p.wait(10); return r, p.stderr.read()
with tempfile.TemporaryDirectory() as d:
    servers = []
    if TLS:
        subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=a", "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", d + "/.key", "-out", d + "/.cert"], check=True, capture_output=True); os.chmod(d + "/.key", 0o600); trust = ssl.create_default_context(cafile=d + "/.cert")
    ok, out = build.build(d, "app", PROGRAM, HEAD); check("it is built", ok, out[-3000:])
    if not ok: sys.exit(1)
    try:
        p = start(); t = time.time(); p.send_signal(signal.SIGTERM); r = end(p); check("with nobody there it ends at once", r[0] == 0 and time.time() - t < .5, (r, time.time() - t))

        p = start(); idle = [Client(get(b"/")) for _ in range(20)]
        for c in idle:
            b = b""
            while not b.endswith(b"whole\n"): b += c.s.recv(999)
        slow = [Client(get(b"/slow")) for _ in range(5)]; streams = [Client(get(b"/stream")) for _ in range(5)]; half = Client(get(b"/")[:9]); new = Client(); silent = Client()
        for c in streams: assert b"text/event-stream" in c.s.recv(999)
        time.sleep(.2); t = time.time(); p.send_signal(signal.SIGTERM); time.sleep(.2); refused = socket.socket().connect_ex(("127.0.0.1", PORT)); half.s.sendall(get(b"/")[9:]); new.s.sendall(get(b"/"))
        r = [c.rest() for c in idle]; check("clients without a request are let go at once", all(b == b"" and e - t < .6 for b, e in r), [(b, e - t) for b, e in r][:3])
        r = [c.rest() for c in streams]; check("and those who listen", all(b"whole" not in b and e - t < .7 for b, e in r), [(b, e - t) for b, e in r])
        check("nobody new comes in", refused != 0, refused)
        for n, c in (("a request that was half here", half), ("the first request of one who was here", new)): b, e = c.rest(); check(f"{n} is answered, and it is told to go", b.endswith(b"whole\n") and b"Connection: close" in b, b)
        r = [c.rest() for c in slow]; check("what takes long is answered as a whole", all(b.endswith(b"\r\n\r\nwhole\n") for b, _ in r), r)
        b, e = silent.rest(); check("who has never said anything has a second", b == b"" and .8 < e - t < 1.5, (b, e - t)); r = end(p); check("then it ends", r[0] == 0 and time.time() - t < 2 and b"closed" in r[1], (r, time.time() - t))

        p = start(); c = [Client(get(b"/stuck")) for _ in range(2)]; time.sleep(.2); t = time.time(); p.send_signal(signal.SIGTERM); r = end(p); check("it does not wait longer than it was told", r[0] == 3 and b"late 2\n" in r[1] and 2.8 < time.time() - t < 3.8, (r, time.time() - t))
        # New clients all the time: none that got in is left without an answer, if it had asked before the end began.
        p = start(); got = []; stop = [False]
        def many():
            while not stop[0]:
                try: t = time.time(); c = Client(get(b"/")); b = b""
                except OSError: return
                try:
                    while not b.endswith(b"whole\n") and (x := c.s.recv(999)): b += x
                except OSError: pass
                got.append((t, b.endswith(b"whole\n")))
        l = [threading.Thread(target=many) for _ in range(8)]; [x.start() for x in l]; time.sleep(.5); t = time.time(); p.send_signal(signal.SIGTERM); r = end(p); stop[0] = True; [x.join() for x in l]
        check(f"it ends under load, and {len(got)} had an answer", r[0] == 0 and time.time() - t < 2.5 and len(got) > 50 and all(g for s, g in got if s < t - .05), (r, len(got), [x for x in got if not x[1]][:5], t))
    finally:
        for p in servers: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
