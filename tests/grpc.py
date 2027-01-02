#!/usr/bin/env python3
"""grpc.py PORT: our server of gRPC with our client, in the clear and over TLS, and then with clients that do what they should not. PORT and the next five must be free. grpc-go, `protoc` and h2spec are asked in `tests/grpc/real.py`."""
import build, concurrent.futures, os, random, signal, socket, ssl, struct, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); HERE = os.path.dirname(os.path.abspath(__file__)); failed = 0; servers = []; lock = threading.Lock()
HEAD = "module\npublic import Tsunagi public import TsunagiGrpc.Tls public import Talk.Talk\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed
    with lock: failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1500], flush=True)
def certificate(d, days=30):
    """An authority, and a certificate of it for `localhost`."""
    r = lambda *l: subprocess.run(["openssl", *l], cwd=d, check=True, capture_output=True); new = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
    r("req", "-x509", *new, "-days", str(days), "-keyout", "ca.key", "-out", "ca.pem", "-subj", "/CN=ca"); r("req", *new, "-keyout", "k.pem", "-out", "r.csr", "-subj", "/CN=localhost")
    open(d + "/e", "w").write("subjectAltName=DNS:localhost,IP:127.0.0.1\n"); r("x509", "-req", "-in", "r.csr", "-CA", "ca.pem", "-CAkey", "ca.key", "-CAcreateserial", "-days", str(days), "-extfile", "e", "-out", "c.pem")
def server(d, port, *more):
    p = subprocess.Popen([d + "/talk", str(port), *more], stdout=subprocess.PIPE, stderr=subprocess.STDOUT); servers.append(p)
    for _ in range(100):
        try: socket.create_connection(("127.0.0.1", port)).close(); return p
        except OSError: time.sleep(.05)
    raise SystemExit("FAIL no server")
def stop(p, wait=5):
    p.send_signal(signal.SIGTERM); return p.wait(wait)

# As little of HTTP/2 as one needs to be a nuisance.
PREFACE = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
def frame(kind, flags, id, body=b""): return struct.pack(">I", len(body))[1:] + bytes([kind, flags]) + struct.pack(">I", id) + body
def text(s): s = s.encode(); assert len(s) < 127; return bytes([len(s)]) + s
def headers(path="/test.v1.Talk/One", more=(), type="application/grpc"): return b"".join(b"\0" + text(n) + text(v) for n, v in [(":method", "POST"), (":scheme", "http"), (":path", path), (":authority", "x"), ("content-type", type), ("te", "trailers"), *more])
def message(b): return b"\0" + struct.pack(">I", len(b)) + b
class Raw:
    def __init__(self, port, settings=b""):
        self.s = socket.create_connection(("127.0.0.1", port)); self.s.settimeout(5); self.rest = b""; self.send(PREFACE + frame(4, 0, 0, settings))
    def send(self, b): self.s.sendall(b)
    def frames(self, until=lambda k, f, i, b: False, seconds=5):
        """What comes, to the end or to the first for which `until` holds."""
        out = []; self.s.settimeout(seconds)
        while True:
            while len(self.rest) >= 9 and len(self.rest) >= 9 + int.from_bytes(self.rest[:3], "big"):
                n = int.from_bytes(self.rest[:3], "big"); x = (self.rest[3], self.rest[4], int.from_bytes(self.rest[5:9], "big"), self.rest[9:9 + n]); self.rest = self.rest[9 + n:]; out.append(x)
                if until(*x): return out
            try: b = self.s.recv(65536)
            except (TimeoutError, OSError) as e: return out + [("late" if isinstance(e, TimeoutError) else "gone",)]
            if not b: return out + [("eof",)]
            self.rest += b
    def call(self, id, body, **k): self.send(frame(1, 4, id, headers(**k)) + frame(0, 1, id, body))
last = lambda id: lambda k, f, i, b: i == id and (k == 3 or k in (0, 1) and f & 1)
def memory(p): return int(next(l for l in open(f"/proc/{p.pid}/status") if l.startswith("VmRSS")).split()[1]) / 1024

def nuisance(d, port):
    p = server(d, port)
    c = Raw(port); c.call(1, message(b"")); got = c.frames(last(1)); check("a call by hand", got[-1][:3] == (1, 5, 1), got)
    # What is wrong with one call harms no other.
    c.send(frame(1, 4, 3, headers()) + frame(3, 0, 3, struct.pack(">I", 8))); c.call(5, message(b"\xff\xff")); got = c.frames(last(5)); check("a message that is none", b"13" in got[-1][3] and got[-1][0] == 1, got)
    c.call(7, message(b"")[:4]); got = c.frames(last(7)); check("a message that is cut", got[-1][0] == 1 and b"13" in got[-1][3], got)
    c.call(9, message(b"") * 2); got = c.frames(last(9)); check("two messages where one is wanted", got[-1][0] == 1 and b"12" in got[-1][3], got)
    c.call(11, b"\1" + message(b"")[1:]); got = c.frames(last(11)); check("a packed message", got[-1][0] == 1 and b"12" in got[-1][3], got)
    c.call(13, b"\0\xff\xff\xff\xff" + b"x" * 1000); got = c.frames(last(13)); check("a message of 4 GB", got[-1][0] == 1 and b"8" in got[-1][3], got)
    c.call(15, b"", type="text/html"); got = c.frames(last(15)); check("no gRPC at all", any(b"415" in x[3] for x in got), got)
    begin = time.time(); c.send(frame(1, 4, 17, headers(more=[("grpc-timeout", "300m")]))); got = c.frames(last(17)); check("a client that says nothing has no more time", b"4" in got[-1][3] and .25 < time.time() - begin < 2, (time.time() - begin, got))
    c.call(19, message(b"")); got = c.frames(last(19)); check("and the connection still works", got[-1][:3] == (1, 5, 19), got)
    # No answer, but the end of the connection.
    for n, b in [("another protocol", None), ("data for no call", frame(0, 0, 1, b"x")), ("a large frame", frame(0, 0, 1, b"")[:0] + b"\xff\xff\xff\0\0\0\0\0\1"), ("headers of nonsense", frame(1, 4, 1, b"\xff" * 50)), ("headers without an end", b"".join([frame(1, 0, 1, headers())] + [frame(9, 0, 1, b"\0\1a" + bytes([120]) + b"b" * 120) for _ in range(3000)]))]:
        if b is None: c = Raw.__new__(Raw); c.s = socket.create_connection(("127.0.0.1", port)); c.rest = b""; c.send(b"GET / HTTP/1.1\r\nHost: x\r\n\r\n")
        else: c = Raw(port)
        try: c.send(b or b"")
        except OSError: pass
        got = c.frames(seconds=7); check(f"{n}: that is all", got[-1][0] in ("eof", "gone"), got[-3:])
    c = Raw(port)
    try:
        for i in range(200): c.send(b"".join(frame(1, 4, 2 * (100 * i + j) + 1, headers()) + frame(3, 0, 2 * (100 * i + j) + 1, struct.pack(">I", 8)) for j in range(100)))
    except OSError: pass
    got = c.frames(); check("20000 calls that are broken off at once", got[-1][0] in ("eof", "gone"), got[-3:])
    # Who reads nothing gets no more than what fits, and everybody else goes on. 200 KB each are kept, and not 100 MB.
    before = memory(p); slow = []
    for _ in range(20): c = Raw(port, struct.pack(">HI", 4, 2**31 - 1)); c.call(1, message(b"\x10\xc0\x84\x3d\x1a\xe8\x07" + b"x" * 1000), path="/test.v1.Talk/Many"); slow.append(c)
    c = Raw(port); time.sleep(1); begin = time.time(); c.call(1, message(b"")); got = c.frames(last(1)); check("20 clients that read nothing", got[-1][:3] == (1, 5, 1) and time.time() - begin < 1 and memory(p) - before < 60, (got[-1], time.time() - begin, before, memory(p)))
    for x in slow: x.s.close()
    # Random bytes after a good beginning, and good frames with something changed.
    r = random.Random(int(os.environ.get("SEED", "1"))); good = b"".join([frame(1, 4, 1, headers()), frame(0, 0, 1, message(b"\x0a\x01a")), frame(8, 0, 0, b"\0\0\1\0"), frame(1, 5, 3, headers()), frame(0, 1, 1), frame(3, 0, 3, b"\0\0\0\7"), frame(6, 0, 0, b"12345678")])
    for i in range(400):
        c = Raw(port); b = bytearray(good)
        for _ in range(r.randrange(1, 5)): b[r.randrange(len(b))] = r.randrange(256)
        try: c.send(bytes(b) if i % 4 else r.randbytes(200))
        except OSError: pass
        c.s.close()
    c = Raw(port); c.call(1, message(b"")); got = c.frames(last(1)); check("400 clients that say nonsense", got[-1][:3] == (1, 5, 1) and p.poll() is None, got)
    # The end: what is there may finish, and nothing new begins.
    # These two want an answer after 30 seconds, and go before: one breaks the call off, one the connection. Nobody works for them any more, or the server would not end in time.
    for bye in (lambda c: c.send(frame(3, 0, 1, struct.pack(">I", 8))), lambda c: c.s.close()): w = Raw(port); w.call(1, message(b"\x0a\x04slow\x10\xb0\xea\x01")); w.frames(lambda k, *_: k == 4, 1); time.sleep(.2); bye(w)
    h = Raw(port); h.call(1, message(b""), path="/grpc.health.v1.Health/Watch"); got = h.frames(lambda k, *_: k == 0); check("health: it works", got[-1][0] == 0 and got[-1][3].endswith(b"\x08\1"), got)
    c = Raw(port); c.send(frame(1, 4, 1, headers("/test.v1.Talk/Both")) + frame(0, 0, 1, message(b"\x0a\x01a"))); c.frames(lambda k, f, i, b: k == 0); p.send_signal(signal.SIGTERM); got = c.frames(lambda k, *_: k == 7); check("the client is told that the server ends", got[-1][0] == 7 and got[-1][3][:4] == b"\0\0\0\1", got)
    got = h.frames(lambda k, *_: k == 0); check("health: it is about to end", got[-1][0] == 0 and got[-1][3].endswith(b"\x08\2"), got); h.s.close()
    c.send(frame(0, 1, 1, message(b"\x0a\x01b"))); got = c.frames(last(1)); check("and its call can still end", got[-1][:3] == (1, 5, 1) and any(x[0] == 0 and x[3].endswith(b"b") for x in got), got)
    try: code = p.wait(5)
    except subprocess.TimeoutExpired: code = "late"
    check("then the server ends", code == 0, code)

def alpn(d, port):
    p = server(d, port, d + "/c.pem", d + "/k.pem")
    def agree(names):
        c = ssl.create_default_context(cafile=d + "/ca.pem"); c.verify_flags &= ~ssl.VERIFY_X509_STRICT; names and c.set_alpn_protocols(names)
        try:
            with c.wrap_socket(socket.create_connection(("127.0.0.1", port)), server_hostname="localhost") as s: s.settimeout(5); s.sendall(PREFACE + frame(4, 0, 0)); return s.selected_alpn_protocol(), s.recv(100)[3:4]
        except OSError as e: return type(e).__name__, getattr(e, "reason", e)
    check("TLS: both speak h2", agree(["h2"]) == ("h2", b"\4"), agree(["h2"])); check("TLS: h2 among others", agree(["http/1.1", "x" * 200, "h2"]) == ("h2", b"\4"))
    got = agree(["http/1.1", "h"]); check("TLS: only others", got[0] == "SSLError" and "NO_APPLICATION_PROTOCOL" in str(got[1]), got); check("TLS: who says nothing about it", agree(None) == (None, b"\4"), agree(None)); check("TLS: the server ends", stop(p) == 0)
    # Our client does not go on with a server that does not say h2, nor with one whose certificate is of somebody else.
    s = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); s.load_cert_chain(d + "/c.pem", d + "/k.pem"); l = socket.create_server(("127.0.0.1", port + 2)); seen = []
    def serve():
        while True:
            try: c, _ = l.accept()
            except OSError: return
            try:
                with s.wrap_socket(c, server_side=True) as t: seen.append(t.recv(100))
            except OSError as e: seen.append(b"")
    threading.Thread(target=serve, daemon=True).start()
    r = subprocess.run([d + "/client", str(port + 2), d + "/ca.pem", "one"], capture_output=True, text=True, timeout=60); check("our client wants h2", r.returncode == 1 and "14 UNAVAILABLE: both sides speak TLS, but no protocol in common" in r.stdout and not any(seen), (r.stdout, seen)); s.set_alpn_protocols(["h2"]); seen.clear()
    os.mkdir(d + "/other"); certificate(d + "/other"); r = subprocess.run([d + "/client", str(port + 2), d + "/other/ca.pem", "one"], capture_output=True, text=True, timeout=60); check("our client wants a good certificate", r.returncode == 1 and "14 UNAVAILABLE: nobody that we trust vouches" in r.stdout and not any(seen), (r.stdout, seen)); l.close()

class Front:
    """Stands before the servers, as a balancer does: a new connection goes to `to`, and those that are there stay where they are."""
    def __init__(self, port, to): self.to = to; self.l = socket.create_server(("127.0.0.1", port)); threading.Thread(target=self.run, daemon=True).start()
    def run(self):
        while True:
            try: c, _ = self.l.accept(); s = socket.create_connection(("127.0.0.1", self.to))
            except OSError: return
            for a, b in ((c, s), (s, c)): threading.Thread(target=self.copy, args=(a, b), daemon=True).start()
    def copy(self, a, b):
        try:
            while x := a.recv(65536): b.sendall(x)
            b.shutdown(socket.SHUT_WR)
        except OSError: pass
def unwilling(d, port):
    """A server that is slow to say that it is one, and takes a call only when it is asked for the third time."""
    l = socket.create_server(("127.0.0.1", port)); seen = []; call = lambda k, *_: k == 1
    def raw(): c = Raw.__new__(Raw); c.s, _ = l.accept(); c.rest = b""; got = c.s.recv(24, socket.MSG_WAITALL); return c, got
    def serve():
        c, got = raw(); seen.append(got == PREFACE and all(x[0] != 1 for x in c.frames(seconds=.5))); c.send(frame(4, 0, 0)); a = c.frames(call); c.send(frame(7, 0, 0, bytes(8))); c.s.shutdown(1); seen.append(a[-1][:3] == (1, 4, 1))
        c, _ = raw(); c.send(frame(4, 0, 0)); a = c.frames(call); seen.append(a[-1][2] == 1); c.send(frame(3, 0, 1, struct.pack(">I", 7))); a = c.frames(call); seen.append(a[-1][2] == 3)
        h = lambda *l: b"".join(b"\0" + text(n) + text(v) for n, v in l); c.send(frame(1, 4, 3, h((":status", "200"), ("content-type", "application/grpc"))) + frame(0, 0, 3, message(b"\x0a\x06hello ")) + frame(1, 5, 3, h(("grpc-status", "0")))); c.frames(seconds=2)
    t = threading.Thread(target=serve, daemon=True); t.start(); r = subprocess.run([d + "/client", str(port), "one"], capture_output=True, text=True, timeout=30); t.join(5); l.close()
    check("a call that the server has not taken is made again, and none before it speaks", r.returncode == 0 and seen == [True] * 4, (r.stdout, seen))
def early(d, port):
    """A server that answers with a status alone, and says in the same breath that it wants no more of the call. The status counts."""
    l = socket.create_server(("127.0.0.1", port))
    def serve():
        c = Raw.__new__(Raw); c.s, _ = l.accept(); c.rest = b""; c.s.recv(24, socket.MSG_WAITALL); c.send(frame(4, 0, 0)); c.frames(lambda k, *_: k == 1)
        c.send(frame(1, 5, 1, b"".join(b"\0" + text(n) + text(v) for n, v in ((":status", "200"), ("content-type", "application/grpc"), ("grpc-status", "12")))) + frame(3, 0, 1, bytes(4))); c.frames(seconds=2)
    t = threading.Thread(target=serve, daemon=True); t.start(); r = subprocess.run([d + "/client", str(port), "one"], capture_output=True, text=True, timeout=30); t.join(5); l.close()
    check("a status counts, also if the call is broken off right after it", r.returncode == 1 and "12 UNIMPLEMENTED" in r.stdout and "HTTP/2 error" not in r.stdout, r.stdout)
def again(d, port):
    """A new server takes the place of the old one, four times, while a client asks all the time."""
    p = server(d, port + 4); f = Front(port, port + 4); c = subprocess.Popen([d + "/client", str(port), "steady"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); codes = []
    for i in range(4): time.sleep(.7); old = p; f.to = port + 4 + (i + 1) % 2; p = server(d, f.to); codes.append(stop(old))
    out, _ = c.communicate(timeout=30); check("a client that asks while four servers take each other's place", c.returncode == 0 and codes == [0] * 4, (out, codes)); stop(p); f.l.shutdown(2); f.l.close()
    one = lambda: subprocess.run([d + "/client", str(port), "one"], capture_output=True, text=True, timeout=30)
    r = one(); check("nobody is there", r.returncode == 1 and "14 UNAVAILABLE" in r.stdout, r.stdout)
    l = socket.create_server(("127.0.0.1", port)); n = []
    def shut():
        while True:
            try: c, _ = l.accept(); c.close(); n.append(1)
            except OSError: return
    threading.Thread(target=shut, daemon=True).start(); r = one(); check("a server that ends each connection at once", r.returncode == 1 and "14 UNAVAILABLE: the server has ended" in r.stdout and len(n) < 4, (r.stdout, len(n))); l.shutdown(2); l.close()

with tempfile.TemporaryDirectory() as d:
    certificate(d)
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        a = pool.submit(build.build, d, "client", open(HERE + "/grpc/Client.lean").read(), HEAD); b = pool.submit(build.build, d, "talk", open(build.ROOT + "/programs/Talk/Main.lean").read(), "")
        for n, x in (("the client", a), ("the server", b)):
            ok, out = x.result(); check(n, ok, out[-3000:])
        if failed: sys.exit(1)
        def whole(port, *tls):
            p = server(d, port, *(tls and (d + "/c.pem", d + "/k.pem"))); r = subprocess.run([d + "/client", str(port), *(tls and (d + "/ca.pem",))], capture_output=True, text=True, timeout=90)
            for l in r.stdout.splitlines(): check(("TLS: " if tls else "") + l[5:], l.startswith("ok"), l)
            check("all was asked", r.returncode == 0 and r.stdout.count("\n") == 13, r); check("the server ends well", stop(p) == 0)
        def both(): whole(PORT); again(d, PORT); unwilling(d, PORT); early(d, PORT)
        def tls(): whole(PORT + 1, True); alpn(d, PORT + 1)
        jobs = [pool.submit(both), pool.submit(tls), pool.submit(nuisance, d, PORT + 2)]
        try:
            for x in jobs: x.result(150)
        finally:
            # Also when something went wrong: none may stay behind.
            for p in servers: p.kill()
sys.exit(1 if failed else 0)
