#!/usr/bin/env python3
"""rabbitmq.py [tls]: the connection to RabbitMQ, against a server that is made here, and that lies, breaks off, or is silent where it is told to.
`tests/rabbitmq/real.py` does the same with the real one. Linux chooses the ports."""
import build, concurrent.futures, os, socket, ssl, struct, subprocess, sys, tempfile, threading, time
TLS = sys.argv[1:] == ["tls"]; failed = 0; PASSWORD = "pen cil,=ü"; trust = {}
HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def frame(kind, body=b"", channel=0): return struct.pack("!BHI", kind, channel, len(body)) + body + b"\xce"
def method(group, number, body=b""): return frame(1, struct.pack("!HH", group, number) + body)
def short(b): return bytes([len(b)]) + b
def long(b): return struct.pack("!I", len(b)) + b
def start(ways=b"PLAIN AMQPLAIN", version=b"\0\x09", about=short(b"version") + b"S" + long(b"4.0.0") + short(b"more") + b"F" + long(short(b"yes") + b"t\1")): return method(10, 10, version + long(about) + long(ways) + long(b"en_US"))
def tune(channels=2047, size=131072, beat=60): return method(10, 30, struct.pack("!HIH", channels, size, beat))
OPEN = method(10, 41, short(b"")); BEAT = frame(8); CLOSE_OK = method(10, 51)
def close(code, text): return method(10, 50, struct.pack("!H", code) + short(text) + bytes(4))
class Gone(Exception): pass
class Server:
    """For one client. `parts`: what it says after the first words, after the password and after the name of the virtual host, and `after` is called then. `cut`: after so many bytes it goes; `change`: this byte is another one; `slices`: one byte at a time."""
    def __init__(self, parts=None, after=None, cut=None, change=None, slices=False):
        self.l = socket.create_server(("127.0.0.1", 0)); self.port = self.l.getsockname()[1]
        self.parts = (parts or [start(), tune(), OPEN]) + [b""] * 3; self.after = after or Server.rest; self.cut, self.change, self.slices = cut, change, slices
        self.sent = 0; self.got = []; self.when = []; self.wrong = None; self.t = threading.Thread(target=self.run, daemon=True); self.t.start()
    def read(self, n):
        b = b""
        while len(b) < n:
            x = self.s.recv(n - len(b))
            if not x: raise Gone
            b += x
        return b
    def take(self):
        kind, channel, size = struct.unpack("!BHI", self.read(7)); body = self.read(size); assert self.read(1) == b"\xce" and channel == 0
        self.got.append((kind, body)); self.when.append(time.monotonic()); return kind, body
    def wants(self, group, number):
        while True:
            kind, body = self.take()
            if kind == 8: continue
            assert body[:4] == struct.pack("!HH", group, number), body; return body[4:]
    def put(self, b):
        if self.change is not None and self.sent <= self.change < self.sent + len(b): i = self.change - self.sent; b = b[:i] + bytes([b[i] ^ 1]) + b[i + 1:]
        if self.cut is not None: b = b[:max(0, self.cut - self.sent)]
        self.sent += len(b)
        for x in ([b[i:i + 1] for i in range(len(b))] if self.slices else [b]): self.s.sendall(x)
        if self.cut is not None and self.sent >= self.cut: raise Gone
    def heard(self):
        """The client has to say that it has heard why the server ends the connection."""
        try: self.wants(10, 51)
        except (Gone, OSError): self.wrong = "no close-ok"
    def rest(self):
        """Until the client says goodbye."""
        self.goodbye = self.wants(10, 50); self.put(CLOSE_OK)
    def run(self):
        try:
            self.s, _ = self.l.accept(); self.s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1); self.s.settimeout(30)
            if TLS: self.s = trust["context"].wrap_socket(self.s, server_side=True, suppress_ragged_eofs=True)
            assert self.read(8) == b"AMQP\0\0\x09\1"; self.put(self.parts[0]); self.start = self.wants(10, 11)
            # Whoever is refused says that it has heard it.
            for i in (1, 2):
                if self.parts[i][7:11] == b"\0\x0a\0\x32": self.refused = i
            if getattr(self, "refused", 0) == 1: self.put(self.parts[1]); self.heard(); return
            self.put(self.parts[1]); self.tune = struct.unpack("!HIH", self.wants(10, 31)); self.open = self.wants(10, 40); self.put(self.parts[2])
            if hasattr(self, "refused"): self.heard(); return
            self.after(self)
        except (Gone, OSError): pass
        except Exception as e: self.wrong = repr(e)
        finally:
            try: self.s.shutdown(socket.SHUT_WR); self.s.settimeout(1); self.s.recv(65536)
            except (OSError, AttributeError): pass
            try: self.s.close()
            except AttributeError: pass
    def end(self): self.l.close(); self.t.join(7)
def visit(d, port, beat=10, stay=100, space="/", host="127.0.0.1", limit=40):
    t = time.monotonic()
    try: r = subprocess.run([d + "/visit", host, str(port), "ann", PASSWORD, space, str(beat), str(stay)], env={"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}, capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired: return "it hangs", -1, limit
    return r.stdout + r.stderr, r.returncode, time.monotonic() - t
def once(d, beat=10, stay=100, space="/", **how):
    s = Server(**how); out, code, t = visit(d, s.port, beat, stay, space); s.end(); return out, code, t, s
def says(b, seconds=0, then=None):
    def go(s):
        time.sleep(seconds); s.put(b); (then or Server.rest)(s)
    return go
def silent(s):
    """Says nothing, but hears."""
    while True: s.take()
def beats(s):
    s.s.settimeout(.4)
    while True:
        s.put(BEAT)
        try:
            kind, body = s.take()
            if kind == 1: assert body[:4] == b"\0\x0a\0\x32"; s.put(CLOSE_OK); return
        except TimeoutError: pass
# Over TLS an end without a goodbye of TLS is one that somebody else may have made.
ENDED = "failed the other side broke off\n" if TLS else "failed the server has ended the connection\n"
GOOD = "open 4.0.0\nclosed\n"
with tempfile.TemporaryDirectory() as d:
    if TLS:
        run = lambda *l: subprocess.run(["openssl", *l], cwd=d, check=True, capture_output=True); new = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
        run("req", "-x509", *new, "-days", "9", "-subj", "/CN=ca", "-keyout", "ca.key", "-out", "ca.pem")
        run("req", "-x509", *new, "-days", "9", "-subj", "/CN=leaf", "-CA", "ca.pem", "-CAkey", "ca.key", "-addext", "subjectAltName=IP:127.0.0.1", "-addext", "basicConstraints=critical,CA:FALSE", "-keyout", "leaf.key", "-out", "leaf.pem")
        c = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); c.load_cert_chain(d + "/leaf.pem", d + "/leaf.key"); trust.update(context=c, pem=open(d + "/ca.pem").read())
    ok, out = build.build(d, "visit", open(os.path.dirname(os.path.abspath(__file__)) + "/rabbitmq/Visit.lean").read(), HEAD); check("the program", ok, out)
    if not ok: sys.exit(1)
    if not TLS:
        text = open(build.ROOT + "/rabbitmq/README.md").read().split("```lean\n")[1].split("```")[0]; ok, out = build.check(d, "readme", text, ""); check("the example in the README", ok and "warning" not in out, out)
        # Tables as RabbitMQ writes them, with each kind of value, and what we write read again. Each table that ends too early is none.
        fields = b"".join(short(n) + v for n, v in [(b"a", b"t\1"), (b"b", b"b\xff"), (b"c", b"B\xff"), (b"d", b"s\xff\xfe"), (b"e", b"u\xff\xfe"), (b"f", b"I\xff\xff\xff\xfd"), (b"g", b"i\xff\xff\xff\xfd"), (b"h", b"l" + struct.pack("!q", -(1 << 63))), (b"i", b"S" + long("ü".encode())),
            (b"j", b"S" + long(b"\xff")), (b"k", b"x" + long(b"\0\1")), (b"l", b"T" + struct.pack("!Q", 1798333200)), (b"m", b"V"), (b"n", b"A" + long(b"I\0\0\0\1" + b"S" + long(b"x"))), (b"o", b"F" + long(short(b"p") + b"t\0")), (b"q", b"d" + struct.pack("!d", 1.5)), (b"r", b"D\2\0\0\0\7")])
        text = f"""import TsunagiRabbitmq
open Tsunagi rabbitmq
partial def show_ : Value → String
  | .none => "none" | .bool b => s!"{{b}}" | .int n => s!"{{n}}" | .text s => s!"'{{s}}'" | .bytes b => s!"{{b.toList}}" | .time n => s!"at {{n}}"
  | .list l => s!"{{l.map show_}}" | .table l => s!"{{l.map fun (n, v) => n ++ "=" ++ show_ v}}" | .other k b => s!"{{k}}:{{b.toList}}"
def b : ByteArray := ⟨#{list(long(fields))}⟩
def t := (tableAt b 0).get!
#eval IO.println (show_ (.table t.1))
#eval IO.println s!"{{t.2 == b.size}} {{(List.range b.size).all fun n => (tableAt (b.extract 0 n) 0).isNone}}"
#eval IO.println s!"{{(Table.written t.1).bind fun w => (tableAt w 0).map fun (a, n) => show_ (.table a) == show_ (.table t.1) && n == w.size}}"
#eval IO.println s!"{{(Table.written [("x", .int (2 ^ 63))]).isNone}} {{(Table.written [(String.ofList (.replicate 256 'x'), 1)]).isNone}} {{(Table.written [(String.ofList (.replicate 255 'x'), 1)]).isSome}}"
"""
        want = "[a=true, b=-1, c=255, d=-2, e=65534, f=-3, g=4294967293, h=-9223372036854775808, i='ü', j=[255], k=[0, 1], l=at 1798333200, m=none, n=[1, 'x'], o=[p=false], q=100:[63, 248, 0, 0, 0, 0, 0, 0], r=68:[2, 0, 0, 0, 7]]\ntrue true\n(some true)\ntrue true true\n"
        ok, out = build.check(d, "tables", text, ""); check("tables", ok and out == want, out)
    # Who we are, and what is agreed on.
    out, code, t, s = once(d, space="/shop"); check("there and back", (out, code) == (GOOD, 0) and s.wrong is None, (out, code, s.wrong))
    check("the password", s.start.endswith(short(b"PLAIN") + long(b"\0ann\0" + PASSWORD.encode()) + short(b"en_US")), s.start)
    check("what we can do", all(short(x) + b"t\1" in s.start for x in (b"authentication_failure_close", b"connection.blocked", b"publisher_confirms", b"consumer_cancel_notify", b"basic.nack")) and b"\x0fconnection_nameS" + long(b"visit") in s.start, s.start)
    check("the virtual host", s.open == short(b"/shop") + b"\0\0", s.open); check("our goodbye", s.goodbye[:2] == b"\0\xc8", s.goodbye)
    for n, said, beat, want in [("we want it shorter", (2047, 131072, 60), 7, (2047, 131072, 7)), ("the server wants it shorter", (9, 8192, 3), 7, (9, 8192, 3)), ("no limits", (0, 0, 0), 7, (2047, 131072, 7)), ("less than we can", (65535, 1 << 30, 60), 7, (2047, 131072, 7))]:
        out, code, t, s = once(d, beat=beat, parts=[start(), tune(*said), OPEN]); check("agreed: " + n, code == 0 and s.tune == want, (out, s.tune))
    out, code, t, s = once(d, slices=True); check("byte by byte", (out, code) == (GOOD, 0), out)
    out, code, t, s = once(d, parts=[start(), tune(), OPEN + BEAT * 3 + method(10, 60, short(b"low on disk"))]); check("blocked", out == "open 4.0.0\nblocked low on disk\nclosed\n", out)
    out, code, t, s = once(d, parts=[start(), tune(), OPEN + method(10, 60, short(b"low on disk")) + method(10, 61)]); check("and not any more", out == GOOD, out)
    # What makes no sense, or is said in the wrong place.
    odd = "failed the server does not speak as RabbitMQ does\n"; jobs = {}
    with concurrent.futures.ThreadPoolExecutor(24) as pool:
        def later(name, want, code=4, t=(0, 9), **how): jobs[name] = want, code, t, pool.submit(once, d, **how)
        for n, first in [("another version", b"AMQP\0\1\0\0"), ("version 0-10", start(version=b"\0\x0a"))]: later(n, "failed the server speaks another version of AMQP\n", parts=[first])
        later("no password", "failed the server takes no password (PLAIN)\n", parts=[start(ways=b"EXTERNAL PLAINER")])
        for n, first in [("HTTP", b"HTTP/1.1 400 Bad Request\r\n\r\n"), ("a wrong end", start()[:-1] + b"\0"), ("an endless frame", struct.pack("!BHI", 1, 0, 1 << 31)), ("an open too early", OPEN), ("a method without a name", frame(1, b"\0\x0a")), ("another channel", frame(1, b"\0\x14\0\x0b", 1)), ("a table without an end", method(10, 10, b"\0\x09" + struct.pack("!I", 99) + b"x"))]: later(n, odd, parts=[first])
        later("one more question", "failed the server wants to know who we are in a way that is not here\n", parts=[start(), method(10, 20, long(b"?"))])
        later("frames that are too small", odd, parts=[start(), tune(size=4095)]); later("a short tune", odd, parts=[start(), method(10, 30, b"\0")]); later("a message for nobody", "open 4.0.0\n" + odd, stay=5000, after=says(frame(1, b"\0\x3c\0\x3c", 1), .3))
        later("a wrong password", "refused 403 ACCESS_REFUSED\n", 3, parts=[start(), close(403, b"ACCESS_REFUSED"), OPEN]); later("no such host", "refused 530 no\n", 3, parts=[start(), tune(), close(530, b"no")])
        later("it is stopped", "open 4.0.0\nrefused 320 CONNECTION_FORCED\n", 3, stay=5000, after=says(close(320, b"CONNECTION_FORCED"), .3, Server.heard))
        later("both go at once", GOOD, 0, after=lambda s: (s.wants(10, 50), s.put(close(320, b"x")), s.heard()))
        later("it goes without a word", "open 4.0.0\n" + ENDED, stay=5000, after=lambda s: time.sleep(.3))
        # Silence. With a heartbeat of one second the connection is broken after two.
        later("silence", "open 4.0.0\nfailed the server has fallen silent\n", 4, (1.8, 4), beat=1, stay=20000, after=silent)
        later("silence that the server wants shorter", "open 4.0.0\nfailed the server has fallen silent\n", 4, (1.8, 4), beat=100, stay=20000, parts=[start(), tune(beat=1), OPEN], after=silent)
        later("signs of life", GOOD, 0, (4.9, 8), beat=1, stay=5000, after=beats)
        for i in range(3): later(f"silence at step {i}", "failed the server has not answered in time\n", 4, (9.5, 13), parts=[[start(), tune(), OPEN][k] if k < i else b"" for k in range(3)], after=silent)
        later("nobody answers our goodbye", GOOD, 0, (4.5, 12), after=silent)
        for n, (want, code, (low, high), j) in jobs.items():
            out, c, t, s = j.result(); check(n, (out, c) == (want, code) and low <= t <= high and s.wrong is None, (out, c, t, s.wrong))
            if n == "silence": gaps = [b - a for a, b in zip(s.when, s.when[1:])][2:]; check("we have said that we are there", sum(k == 8 for k, _ in s.got) >= 3 and max(gaps) < .8, gaps)
        # The end after each byte, and each byte wrong: it always ends, and never says that all is well when something is missing.
        whole = len(start() + tune() + OPEN); cuts = list(pool.map(lambda n: once(d, cut=n, stay=3000)[:3], range(1, whole + 1)))
        bad = [(n + 1, o) for n, o in enumerate(cuts) if o[1] != 4 or not o[0].endswith(ENDED) or ("open" in o[0] and n + 1 < whole)]; check("the end after each byte", not bad, bad[:5])
        some = list(pool.map(lambda n: once(d, change=n, stay=100)[:3], range(whole))); bad = [(n, o) for n, o in enumerate(some) if o[1] not in (0, 3, 4) or o[2] > 13]; check("each byte wrong", not bad, bad[:5])
    if TLS:
        s = Server(); mine = trust["pem"]; trust["pem"] = open(d + "/leaf.pem").read(); out, code, t = visit(d, s.port); trust["pem"] = mine; s.end(); check("a certificate from somebody else", code == 4 and not hasattr(s, "start"), out)
        s = Server(); out, code, t = visit(d, s.port, host="localhost"); s.end(); check("for another name", code == 4 and not hasattr(s, "start"), out)
        l = socket.create_server(("127.0.0.1", 0)); got = []
        def clear():
            c, _ = l.accept(); got.append(c.recv(99)); c.sendall(start()); c.close()
        threading.Thread(target=clear, daemon=True).start(); out, code, t = visit(d, l.getsockname()[1]); check("a server without TLS hears no password", code == 4 and b"AMQP" not in got[0], (out, got))
    else:
        for h in ("192.0.2.1", "rabbit.test"): out, code, t = visit(d, 5672, host=h); check(f"no password in the clear to {h}", code == 4 and "needs TLS" in out or "need TLS" in out and code == 4, out)
        for h in ("localhost", "127.0.0.1"): s = Server(); out, code, t = visit(d, s.port, host=h); s.end(); check(f"this computer as {h}", out == GOOD, out)
        out, code, t = visit(d, 1); check("nobody there", code == 4 and "nobody listens" in out, out)
        out, code, t = visit(d, 1, space="x" * 256); check("a name that is too long", "too long" in out, out); out, code, t = visit(d, 1, beat=0); check("no heartbeat", "between 1 and 600" in out, out)
sys.exit(1 if failed else 0)
