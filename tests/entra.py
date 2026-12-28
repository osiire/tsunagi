"""An Entra ID for the tests, on 127.0.0.1. `nonce` is what the token has in it."""
import base64, json, re, socket, ssl, subprocess, threading, time
from urllib.parse import parse_qsl
OID = "abcdef01-2345-6789-abcd-ef0123456789"
def text64(b): return base64.urlsafe_b64encode(b).rstrip(b"=").decode()
def certificate(d, name, says): subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", f"/CN={name}", "-days", "9", "-addext", f"subjectAltName={says}", "-keyout", f"{d}/{name}.key", "-out", f"{d}/{name}.pem"], check=True, capture_output=True)

class Entra:
    """`token` changes what the token says, `reply` what goes out, both for the next one only."""
    def __init__(self, d, port, tenant, client): self.d, self.port, self.tenant, self.client = d, port, tenant, client; self.asked = []; self.keys = None; self.token = self.reply = None; self.shows = "good"; self.l = socket.create_server(("127.0.0.1", port)); threading.Thread(target=self.run, daemon=True).start()
    def run(self):
        while True: c, _ = self.l.accept(); threading.Thread(target=self.one, args=(c,), daemon=True).start()
    def one(self, c):
        x = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); x.load_cert_chain(f"{self.d}/{self.shows}.pem", f"{self.d}/{self.shows}.key"); c.settimeout(20)
        try:
            c = x.wrap_socket(c, server_side=True); b = b""
            while b"\r\n\r\n" not in b: b += c.recv(65536) or 1 / 0
            head, body = b.split(b"\r\n\r\n", 1); m = re.search(rb"Content-Length: (\d+)", head); n = int(m[1]) if m else 0
            while len(body) < n: body += c.recv(65536) or 1 / 0
            self.asked.append((head.decode(), dict(parse_qsl(body.decode(), strict_parsing=True)) if body else {}))
            reply, self.reply = self.reply or plain, None; reply(c, json.dumps(self.keys if head.startswith(b"GET ") else {"token_type": "Bearer", "id_token": self.make()}).encode())
        except (OSError, ZeroDivisionError): pass
        finally: c.close()
    def make(self):
        now = int(time.time()); j = {"iss": f"https://127.0.0.1:{self.port}/{self.tenant}/v2.0", "aud": self.client, "tid": self.tenant, "nonce": self.nonce, "exp": now + 3600, "nbf": now, "oid": OID, "name": "山田 <b>", "preferred_username": "ann@example.com"}
        change, self.token = self.token, None
        if callable(change): return change(j)
        for k, v in (change or {}).items():
            if v is None: j.pop(k)
            else: j[k] = v
        return token(j)
def token(j): return ".".join([text64(b'{"alg":"RS256"}'), text64(json.dumps(j).encode()), "c2ln"])
def end(c): c.unwrap()
def plain(c, b, status="200 OK"): c.sendall(f"HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {len(b)}\r\n\r\n".encode() + b)
def chunked(c, b):
    c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
    for i in range(0, len(b), 7): p = b[i:i + 7]; c.sendall(b"%x\r\n" % len(p) + p + b"\r\n")
    c.sendall(b"0\r\n\r\n")
def bytewise(c, b):
    for x in b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % len(b) + b: c.sendall(bytes([x]))
def toEnd(c, b): c.sendall(b"HTTP/1.1 200 OK\r\n\r\n" + b); end(c)
def cut(c, b): c.sendall(b"HTTP/1.1 200 OK\r\n\r\n" + b); c.shutdown(socket.SHUT_RDWR)
def short(c, b): c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % (len(b) + 1) + b); end(c)
def twice(c, b): c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\nTransfer-Encoding: chunked\r\n\r\n" % len(b) + b)
def huge(c, b): plain(c, b + b" " * 1000000)
def silent(c, b): time.sleep(4)
def flood(c, b):
    """Always has something more to say, for five seconds."""
    c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"); stop = time.time() + 5
    while time.time() < stop:
        for x in b"1;aaaaaaaaaaaaaaaa\r\n \r\n" * 20: c.sendall(bytes([x]))
def drips(c, b):
    c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\n")
    for _ in range(40): c.sendall(b" "); time.sleep(.2)
def junk(c, b): c.sendall(b"SSH-2.0-x\r\n\r\n")
def says(status, j): return lambda c, b: plain(c, json.dumps(j).encode(), status)

