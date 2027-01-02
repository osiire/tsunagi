#!/usr/bin/env python3
"""idle.py PORT [tls]: how many clients may stay without a request (`http.limitIdle`). Whoever may not stay is told so in the head of its answer, and nobody else is sent away. However an answer ends, nobody stays counted who has gone. PORT must be free."""
import build, concurrent.futures, os, select, socket, ssl, struct, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
PROGRAM = """def large : ByteArray := (String.ofList ((List.range 3000000).map fun i => Char.ofNat (97 + i * i %% 23))).toUTF8
tsu function route (request : http.Request) -> limit (most : nat) | file (path : path) | packed | large | stream | hello := match request.path with
  | "/packed" => packed | "/large" => large | "/stream" => stream
  | p => if p.startsWith "/limit/" then limit ((p.drop 7).toNat?.getD 0) else match http.nameIn (p ++ " ").toUTF8 "/file/" http.plain http.plain_safe with | some p => file p | none => hello
tsu function hello -> ok (answer : http.Answer) := ok (.text "hello\\n")
tsu function missing -> ok (answer : http.Answer) := ok (.text "missing\\n" 404)
tsu function largeText -> ok (answer : http.Answer) := ok { type := "text/plain", body := large }
tsu function packedText -> ok (answer : http.Answer) := ok { type := "text/plain", body := large, packs := true }
tsu function begun -> ok (answer : http.Answer) := ok { type := "text/plain", body := "begun ".toUTF8 }
namespace app
tsu part client (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=3 seconds=5
      | over => return done
    route
      | limit => http.limitIdle; hello
      | packed => packedText
      | large => largeText
      | file =>
        http.replyFile cache="" seconds=2
          | over => return done
          | missing => missing; http.reply seconds=2
              | over => return done
        continue
      | stream =>
        begun
        http.replyStream seconds=2
          | over => return done
        afterMilliseconds milliseconds=500
        sleepUntil
        http.last seconds=2
          | over => return done
        continue
      | hello => hello
    http.reply seconds=2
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
tsu main
  net.listenOn port=%d
    | failed => exit status=1
""" % PORT
PROGRAM += """  repeat
    door.next most=200
      | over | failed => exit status=1
    guest.spawn
""" if not TLS else """  loadFile name=".cert" data=certificate
    | missing | err => close it=socket; exit status=4
  loadFile name=".key" data=key
    | missing | err => close it=socket; exit status=4
  identityIn
    | bad => close it=socket; exit status=4
  repeat
    door.next most=200
      | over | failed => exit status=1
    safeGuest.spawn
"""
HEAD = "module\npublic import Tsunagi public import TsunagiHttp.Https public import TsunagiHttp\npublic section\nopen Tsunagi\n"
class Client:
    def __init__(self):
        s = socket.create_connection(("127.0.0.1", PORT), 20)
        if TLS: c = ssl.create_default_context(); c.check_hostname = False; c.verify_mode = ssl.CERT_NONE; s = c.wrap_socket(s)
        self.s = s; self.b = b""
    def send(self, path, method="GET", more="", version="1.1"): self.s.sendall(f"{method} {path} HTTP/{version}\r\nHost: x\r\n{more}\r\n".encode())
    def more(self):
        q = self.s.recv(65536)
        if not q: raise EOFError
        self.b += q
    def answer(self, head=False):
        """Whether the client may stay, by what the head says."""
        while b"\r\n\r\n" not in self.b: self.more()
        h, self.b = self.b.split(b"\r\n\r\n", 1); h = h.lower()
        if head: pass
        elif b"chunked" in h:
            while not self.b.endswith(b"0\r\n\r\n"): self.more()
            self.b = b""
        else:
            n = int(h.split(b"content-length: ")[1].split(b"\r\n")[0])
            while len(self.b) < n: self.more()
            self.b = self.b[n:]
        return b"connection: close" not in h
    def ask(self, path="/", **k): self.send(path, **k); return self.answer(k.get("method") == "HEAD")
    def closed(self, seconds=1.0):
        """Whether the server has closed the connection."""
        self.s.settimeout(seconds)
        try: return self.s.recv(1) == b""
        except TimeoutError: return False
        except OSError: return True
        finally: self.s.settimeout(20)
    def go(self): self.s.close()
    def breakOff(self):
        self.s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); self.s.close()
def limit(n): c = Client(); c.ask(f"/limit/{n}", more="Connection: close\r\n"); c.go(); time.sleep(.1)
def free(n, name):
    """With room for two, two can stay and a third cannot: so nobody is counted who has gone, and nobody forgotten."""
    l = [Client() for _ in range(3)]; got = [c.ask() for c in l]; check(f"{name}: nobody stays counted", got == [True, True, False], got)
    for c in l: c.go()
    time.sleep(.2)
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "idle", PROGRAM, HEAD)
    if not ok: print("FAIL it cannot be built\n" + out[-4000:]); sys.exit(1)
    os.makedirs(d + "/w"); open(d + "/w/small.txt", "w").write("x" * 500); open(d + "/w/large.bin", "wb").write(bytes(range(256)) * 20000)
    if TLS: subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-keyout", d + "/w/.key", "-out", d + "/w/.cert", "-days", "2", "-subj", "/CN=localhost"], check=True, capture_output=True)
    p = subprocess.Popen([d + "/idle"], cwd=d + "/w")
    try:
        build.listens(PORT, p)
        # As it was reported: one may stay. The second is told that it may not.
        limit(1); a, b = Client(), Client()
        check("the first may stay", a.ask() and not a.closed(.3))
        check("the second is told that it may not", not b.ask()); check("and its connection is closed", b.closed())
        check("who stays can ask again and again", all(a.ask() for _ in range(50)))
        check("with a file too", a.ask("/file/small.txt") and a.ask("/file/small.txt", method="HEAD") and a.ask("/file/none"))
        check("and with what is packed, and with a stream", a.ask("/packed", more="Accept-Encoding: gzip\r\n") and a.ask("/stream"))
        for path, more in (("/file/small.txt", ""), ("/file/none", ""), ("/packed", "Accept-Encoding: gzip\r\n"), ("/stream", "")):
            c = Client(); check(f"{path} tells it as well", not c.ask(path, more=more) and c.closed())
        # Several requests in one piece: between them the client is not silent, so it is not sent away.
        c = Client(); c.s.sendall(b"GET / HTTP/1.1\r\nHost: x\r\n\r\n" * 3); got = [c.answer() for _ in range(3)]
        check("only the last of several requests in one piece is told", got == [True, True, False], got)
        a.go(); time.sleep(.2); c = Client(); check("when it has gone, another may stay", c.ask())
        time.sleep(3.5); check("who is silent for too long is let go", c.closed()); e = Client(); check("and another may stay", e.ask()); e.go(); time.sleep(.2)
        limit(2)
        # A client that listens is not silent: it does not take the place of another one.
        l = [Client() for _ in range(4)]
        for c in l: c.send("/stream")
        time.sleep(.2); x = Client(); check("who listens to a stream is not counted", x.ask()); x.go()
        check("those who listen stay, as they were told", all(c.answer() for c in l) and all(not c.closed(.2) for c in l) and all(c.ask() in (True, False) for c in l))
        for c in l: c.go()
        time.sleep(.2); free(2, "after streams")
        # Answers that break off, each way.
        for name, path, more in (("a whole answer", "/large", ""), ("a packed one", "/packed", "Accept-Encoding: gzip\r\n"), ("a file", "/file/large.bin", ""), ("a stream", "/stream", "")):
            for _ in range(4): c = Client(); c.send(path, more=more); select.select([c.s], [], [], 5); c.breakOff()
            time.sleep(.8); free(2, f"after {name} that broke off")
        for _ in range(3): c = Client(); c.ask("/", more="Connection: close\r\n"); c = Client(); c.ask(version="1.0"); c = Client(); c.s.sendall(b"what\r\n\r\n"); c.closed(3)
        free(2, "after clients that did not want to stay")
        # Many at once: what each is told is what happens, and no more than the limit may stay.
        limit(5)
        for path in ("/", "/file/small.txt"):
            l = [Client() for _ in range(60)]
            with concurrent.futures.ThreadPoolExecutor(60) as many: got = list(many.map(lambda c: c.ask(path), l))
            check(f"60 at once, {path}: five may stay", sum(got) == 5, sum(got))
            check("and those who may not are sent away, and no others", [c.closed(.5) for c in l] == [not g for g in got])
            for c in l: c.go()
            time.sleep(.3)
        check("the server is still there", p.poll() is None)
    finally: p.kill()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
