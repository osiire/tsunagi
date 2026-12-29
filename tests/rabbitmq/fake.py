"""A RabbitMQ that lies, breaks off, or is silent where it is told to. `trust` makes it speak TLS."""
import socket, struct, subprocess, ssl, threading, time
def frame(kind, body=b"", channel=0): return struct.pack("!BHI", kind, channel, len(body)) + body + b"\xce"
def method(group, number, body=b"", channel=0): return frame(1, struct.pack("!HH", group, number) + body, channel)
def short(b): return bytes([len(b)]) + b
def long(b): return struct.pack("!I", len(b)) + b
def start(ways=b"PLAIN AMQPLAIN", version=b"\0\x09", about=short(b"version") + b"S" + long(b"4.0.0") + short(b"more") + b"F" + long(short(b"yes") + b"t\1")): return method(10, 10, version + long(about) + long(ways) + long(b"en_US"))
def tune(channels=2047, size=131072, beat=60): return method(10, 30, struct.pack("!HIH", channels, size, beat))
OPEN = method(10, 41, short(b"")); BEAT = frame(8); CLOSE_OK = method(10, 51)
def made(exchanges=0): return method(20, 11, long(b""), 1) + method(85, 11, b"", 1) + method(40, 11, b"", 1) * exchanges
def close(code, text): return method(10, 50, struct.pack("!H", code) + short(text) + bytes(4))
def close_channel(code, text): return method(20, 40, struct.pack("!H", code) + short(text) + bytes(4), 1)
def ack(tag, multiple=False): return method(60, 80, struct.pack("!QB", tag, multiple), 1)
def nack(tag, multiple=False): return method(60, 120, struct.pack("!QB", tag, multiple), 1)
trust = {}
class Gone(Exception): pass
class Server:
    """For one client. `parts`: what it says after the first words, after the password and after the name of the virtual host and after the exchanges, `exchanges` of them, and `after` is called then. `cut`: after so many bytes it goes; `change`: this byte is another one; `slices`: one byte at a time."""
    def __init__(self, parts=None, after=None, cut=None, change=None, slices=False, exchanges=0):
        self.l = socket.create_server(("127.0.0.1", 0)); self.port = self.l.getsockname()[1]
        self.exchanges = exchanges; self.parts = (parts or []) + [start(), tune(), OPEN, made(exchanges)][len(parts or []):]; self.after = after or Server.rest; self.cut, self.change, self.slices = cut, change, slices
        self.sent = 0; self.got = []; self.when = []; self.wrong = None; self.t = threading.Thread(target=self.run, daemon=True); self.t.start()
    def read(self, n):
        b = b""
        while len(b) < n:
            x = self.s.recv(n - len(b))
            if not x: raise Gone
            b += x
        return b
    def take(self):
        kind, channel, size = struct.unpack("!BHI", self.read(7)); body = self.read(size); assert self.read(1) == b"\xce"; self.channel = channel
        self.got.append((kind, body)); self.when.append(time.monotonic()); return kind, body
    def wants(self, group, number, channel=0):
        while True:
            kind, body = self.take()
            if kind == 8: continue
            assert body[:4] == struct.pack("!HH", group, number) and self.channel == channel, body; return body[4:]
    def message(self):
        """The next one that is sent to us: exchange, key, properties, body, and how long its frames are."""
        b = self.wants(60, 40, 1); n = b[2]; exchange = b[3:3 + n]; m = b[3 + n]; key = b[4 + n:4 + n + m]; assert b[4 + n + m:] == b"\0", b
        kind, head = self.take(); assert kind == 2 and head[:4] == b"\0\x3c\0\0"; size = struct.unpack("!Q", head[4:12])[0]; body = b""; frames = [len(head)]
        while len(body) < size: kind, x = self.take(); assert kind == 3 and x; body += x; frames.append(len(x))
        assert len(body) == size; return exchange.decode(), key.decode(), head[12:], body, frames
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
            if trust: self.s = trust["context"].wrap_socket(self.s, server_side=True, suppress_ragged_eofs=True)
            assert self.read(8) == b"AMQP\0\0\x09\1"; self.put(self.parts[0]); self.start = self.wants(10, 11)
            # Whoever is refused says that it has heard it.
            for i in (1, 2):
                if self.parts[i][7:11] == b"\0\x0a\0\x32": self.refused = i
            if getattr(self, "refused", 0) == 1: self.put(self.parts[1]); self.heard(); return
            self.put(self.parts[1]); self.tune = struct.unpack("!HIH", self.wants(10, 31)); self.open = self.wants(10, 40); self.put(self.parts[2])
            if hasattr(self, "refused"): self.heard(); return
            self.wants(20, 10, 1); self.wants(85, 10, 1); self.made = [self.wants(40, 10, 1) for _ in range(self.exchanges)]; self.put(self.parts[3]); self.after(self)
        except (Gone, OSError): pass
        except Exception as e: self.wrong = repr(e)
        finally:
            try: self.s.shutdown(socket.SHUT_WR); self.s.settimeout(1); self.s.recv(65536)
            except (OSError, AttributeError): pass
            try: self.s.close()
            except AttributeError: pass
    def end(self): self.l.close(); self.t.join(7)
def says(b, seconds=0, then=None):
    def go(s):
        time.sleep(seconds); s.put(b); (then or Server.rest)(s)
    return go
def certificate(d):
    """ca.pem in `d` and leaf.pem, signed by it, for 127.0.0.1. From now on the server speaks TLS."""
    run = lambda *l: subprocess.run(["openssl", *l], cwd=d, check=True, capture_output=True); new = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=ca", "-keyout", "ca.key", "-out", "ca.pem")
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=leaf", "-CA", "ca.pem", "-CAkey", "ca.key", "-addext", "subjectAltName=IP:127.0.0.1", "-addext", "basicConstraints=critical,CA:FALSE", "-keyout", "leaf.key", "-out", "leaf.pem")
    c = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); c.load_cert_chain(d + "/leaf.pem", d + "/leaf.key"); trust.update(context=c, pem=open(d + "/ca.pem").read())
