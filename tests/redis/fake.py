"""A Redis that lies, breaks off, or is silent where it is told to. `trust` makes it speak TLS."""
import os, socket, ssl, subprocess, sys, threading, time
def bulk(b): return b"$%d\r\n%s\r\n" % (len(b), b)
def push(*l): return b">%d\r\n" % len(l) + b"".join(bulk(x) if type(x) is bytes else b":%d\r\n" % x for x in l)
def about(role=b"master", proto=3, version=b"8.0.0", more=b""): return b"%%%d\r\n" % (5 if more else 4) + bulk(b"server") + bulk(b"redis") + bulk(b"version") + bulk(version) + bulk(b"proto") + b":%d\r\n" % proto + more + bulk(b"role") + bulk(role)
MODULES = bulk(b"modules") + b"*1\r\n%2\r\n" + bulk(b"name") + bulk(b"x") + bulk(b"args") + b"*0\r\n"
def message(channel, body): return push(b"message", channel, body)
def pmessage(pattern, channel, body): return push(b"pmessage", pattern, channel, body)
trust = {}
class Gone(Exception): pass
class Server:
    """For one client. `hello`: what it says to the first `HELLO`, `role`: to the later ones, from the number `turns` on. `joined`: to `SUBSCRIBE` and `PSUBSCRIBE` in place of the truth. `after` is called when all is heard. `slices`: byte by byte."""
    def __init__(self, listener, hello=None, role=b"master", turns=1, joined=None, after=None, slices=False, silent=False, answer=lambda s, n: b":0\r\n"):
        self.l = listener; self.hello = about(more=MODULES) if hello is None else hello; self.role, self.turns, self.joined, self.after, self.slices, self.silent, self.answer = role, turns, joined, after, slices, silent, answer
        self.got = []; self.hellos = 0; self.published = []; self.wrong = None; self.t = threading.Thread(target=self.run, daemon=True); self.t.start()
    def line(self):
        b = b""
        while not b.endswith(b"\r\n"): b += self.read(1)
        return b[:-2]
    def read(self, n):
        b = b""
        while len(b) < n:
            x = self.s.recv(n - len(b))
            if not x: raise Gone
            b += x
        return b
    def command(self):
        head = self.line(); assert head[:1] == b"*", head; l = []
        for _ in range(int(head[1:])):
            n = self.line(); assert n[:1] == b"$", n; l.append(self.read(int(n[1:]))); assert self.read(2) == b"\r\n"
        self.got.append(l); return l
    def put(self, b):
        with self.lock:
            for x in ([b[i:i + 1] for i in range(len(b))] if self.slices else [b]): self.s.sendall(x)
    def run(self):
        try:
            self.lock = threading.Lock(); self.s, _ = self.l.accept(); self.s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1); self.s.settimeout(30)
            if trust: self.s = trust["context"].wrap_socket(self.s, server_side=True, suppress_ragged_eofs=True)
            started = False
            while True:
                name, *rest = self.command()
                if name == b"HELLO":
                    self.hellos += 1
                    if self.hellos == 1: self.put(self.hello)
                    elif not self.silent: self.put(about(self.role if self.hellos > self.turns else b"master"))
                elif name in (b"SUBSCRIBE", b"PSUBSCRIBE"): self.put(self.joined if self.joined is not None else b"".join(push(name.lower(), x, i + 1) for i, x in enumerate(rest)))
                elif name == b"PUBLISH": self.published.append(rest[1].rstrip(b".").decode()); self.put(self.answer(self, len(self.published)))
                else: raise ValueError(name)
                if self.after and not started and (name == b"PSUBSCRIBE" or name == b"SUBSCRIBE" and self.wants == 1): started = True; self.after(self)
        except (Gone, OSError): pass
        except Exception as e: self.wrong = repr(e)
        finally:
            for f in (lambda: self.s.shutdown(socket.SHUT_WR), lambda: self.s.settimeout(1), lambda: self.s.recv(65536), lambda: self.s.close()):
                try: f()
                except (OSError, AttributeError): pass
    wants = 1
class Row:
    """One after the other for the same client, each a dictionary for `Server`. `closed`: nobody listens at the port at first, for so many seconds."""
    def __init__(self, *hows, closed=0):
        self.l = socket.create_server(("127.0.0.1", 0)); self.port = self.l.getsockname()[1]; self.servers = []; self.closed = closed
        if closed: self.l.close()
        self.t = threading.Thread(target=self.run, args=(hows,), daemon=True); self.t.start()
    def run(self, hows):
        if self.closed: time.sleep(self.closed); self.l = socket.create_server(("127.0.0.1", self.port))
        for how in hows: s = Server(self.l, **how); self.servers.append(s); s.t.join()
        self.l.close()
    wrong = property(lambda self: next((s.wrong for s in self.servers if s.wrong), None))
    def end(self): self.t.join(2); self.l.close()
def certificate(d):
    """ca.pem in `d` and leaf.pem, signed by it, for 127.0.0.1. From now on the server speaks TLS."""
    run = lambda *l: subprocess.run(["openssl", *l], cwd=d, check=True, capture_output=True); new = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=ca", "-keyout", "ca.key", "-out", "ca.pem")
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=leaf", "-CA", "ca.pem", "-CAkey", "ca.key", "-addext", "subjectAltName=IP:127.0.0.1", "-addext", "basicConstraints=critical,CA:FALSE", "-keyout", "leaf.key", "-out", "leaf.pem")
    c = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); c.load_cert_chain(d + "/leaf.pem", d + "/leaf.key"); trust.update(context=c, pem=open(d + "/ca.pem").read())
HEAD = "module\npublic import Tsunagi public import TsunagiRedis public import TsunagiRedis.Tls\npublic section\nopen Tsunagi\n"
def words(port, others="", user="default", password="secret", name="hear", channel="", pattern="", beat=5, most=1048576, keep=16777216, wait=0, count=0, size=0, pause=0, seconds=5, tenths=3):
    return list(map(str, ("127.0.0.1", port, others, user, password, name, channel, pattern, beat, most, keep, wait, count, size, pause, seconds, tenths)))
