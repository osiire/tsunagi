"""Tests HTTP/1.1 with programs/Web/Main.lean: clients that stay, bodies in chunks, files and ranges, and what no client should send.
Usage: web.py ELF PORT"""
import concurrent.futures, email.utils, gzip, hashlib, http.client, os, random, re, shutil, signal, socket, struct, subprocess, sys, tempfile, time
elf = os.path.abspath(sys.argv[1]); PORT = int(sys.argv[2]); ADDRESS = ("127.0.0.1", PORT); failed = 0
if socket.socket().connect_ex(ADDRESS) == 0: sys.exit(f"port {PORT} is in use")
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:700], flush=True)
def connect(timeout=10): return socket.create_connection(ADDRESS, timeout)
def rest(s):
    b = b""
    try:
        while p := s.recv(65536): b += p
    except ConnectionResetError: b += b"<reset>"
    return b
def raw(data, end=False):
    with connect() as s:
        s.sendall(data)
        if end: s.shutdown(socket.SHUT_WR)
        return rest(s)
class Reader:
    """Reads answers from one connection, and nothing beyond their end."""
    def __init__(self, s): self.s, self.b = s, b""
    def fill(self):
        p = self.s.recv(65536)
        if not p: raise EOFError(self.b)
        self.b += p
    def line(self):
        while b"\r\n" not in self.b: self.fill()
        l, self.b = self.b.split(b"\r\n", 1); return l
    def take(self, n):
        while len(self.b) < n: self.fill()
        d, self.b = self.b[:n], self.b[n:]; return d
    def answer(self, head=False):
        status = int(self.line().split(b" ")[1]); h = {}
        while l := self.line(): k, v = l.decode().split(": ", 1); assert k.lower() not in h; h[k.lower()] = v
        if head or status in (100, 204, 304): return status, h, b""
        if h.get("transfer-encoding") == "chunked":
            d = b""
            while n := int(self.line(), 16): d += self.take(n); assert self.take(2) == b"\r\n"
            assert self.line() == b""; return status, h, d
        return status, h, self.take(int(h["content-length"]))
H = b"Host: x\r\n"; END = H + b"Connection: close\r\n\r\n"
def summed(b):
    s = 7
    for c in b: s = (s * 31 + c) % 1000003
    return b"%d %d\n" % (len(b), s)
def get(path, *headers, method=b"GET"):
    with connect() as s: s.sendall(method + b" " + path + b" HTTP/1.1\r\n" + b"".join(h + b"\r\n" for h in headers) + END); return Reader(s).answer(method == b"HEAD")
def fds(p): return len(os.listdir(f"/proc/{p.pid}/fd"))

d = tempfile.mkdtemp(); root = d + "/www"; os.makedirs(root + "/sub"); big = random.Random(1).randbytes(3_000_001)
text = b"".join(b"line %d of a long text\n" % i for i in range(20000)); files = {"long.txt": text, "short.txt": b"a" * 999, "p.png": b"a" * 5000, "index.html": b"<h1>hi</h1>", "a.txt": bytes(range(65, 91)), "empty": b"", "big.bin": big, "sub/index.html": b"below", "a b.txt": b"space", ".secret": b"SECRET"}
for n, b in files.items(): open(f"{root}/{n}", "wb").write(b); os.utime(f"{root}/{n}", (1e9, 1e9))
os.symlink("a.txt", root + "/link"); open(root + "/fresh", "w").write("new")
p = subprocess.Popen([elf], cwd=root, stderr=subprocess.DEVNULL); 
for _ in range(100):
    if socket.socket().connect_ex(ADDRESS) == 0: break
    time.sleep(.05)
time.sleep(.2); idle = fds(p)
try:
    # Clients that stay.
    with connect() as s:
        r = Reader(s); got = []
        for path, body in [(b"/", files["index.html"]), (b"/a.txt", files["a.txt"]), (b"/sub/", b"below"), (b"/a%20b.txt", b"space"), (b"/empty", b""), (b"/nope", b"not found\n"), (b"/big.bin", big), (b"/numbers/3", b"0\n1\n2\n")] * 5:
            s.sendall(b"GET " + path + b" HTTP/1.1\r\n" + H + b"\r\n"); a = r.answer(); got.append(a[2] == body and "connection" not in a[1] and a[0] == (404 if path == b"/nope" else 200))
        check("40 requests over one connection", all(got) and not r.b, got)
        s.sendall(b"GET /a.txt HTTP/1.1\r\n" + END); a = r.answer(); t = time.time(); left = rest(s)
        check("the client says that this was the last", a[1].get("connection") == "close" and left == b"" and time.time() - t < .5, (a, left))
    many = b"".join(b"GET /numbers/%d HTTP/1.1\r\n" % n + H + b"\r\n" for n in range(300))
    with connect() as s: s.sendall(many); r = Reader(s); check("300 requests at once are answered in their order", all(r.answer()[2] == b"".join(b"%d\n" % i for i in range(n)) for n in range(300)))
    mixed = b"POST /echo HTTP/1.1\r\n" + H + b"Content-Length: 3\r\n\r\nabc" + b"POST /echo HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n2;x=\"y\"\r\nde\r\nA\r\n0123456789\r\n00\r\nMore: x\r\n\r\n" + b"\r\nHEAD /a.txt HTTP/1.1\r\n" + H + b"\r\n" + b"GET /a.txt HTTP/1.1\r\n" + END
    want = [b"abc", b"de0123456789", b"", files["a.txt"]]
    def answers(s): r = Reader(s); l = [r.answer(i == 2)[2] for i in range(4)]; return l == want and rest(s) == r.b == b""
    def cut(i):
        with connect() as s: s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1); s.sendall(mixed[:i]); time.sleep(.005); s.sendall(mixed[i:]); return answers(s)
    with concurrent.futures.ThreadPoolExecutor(8) as pool: got = list(pool.map(cut, range(1, len(mixed))))
    check("bodies of both kinds, and requests cut in two at every place", all(got), [i + 1 for i, g in enumerate(got) if not g])
    with connect() as s:
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        for c in mixed: s.sendall(bytes([c])); time.sleep(.0005)
        check("byte by byte", answers(s))
    # HTTP/1.0
    a = raw(b"GET /a.txt HTTP/1.0\r\n\r\n"); check("HTTP/1.0 ends with the connection", a.endswith(b"\r\n\r\n" + files["a.txt"]) and b"Connection: close" in a, a)
    a = raw(b"GET /numbers/3 HTTP/1.0\r\nConnection: keep-alive\r\n\r\n"); check("HTTP/1.0 gets no chunks", a.endswith(b"\r\n\r\n0\n1\n2\n") and b"Transfer" not in a and b"Connection: close" in a, a)
    with connect() as s:
        r = Reader(s); s.sendall(b"GET /a.txt HTTP/1.0\r\nConnection: Keep-Alive\r\n\r\n" * 2); a, b = r.answer(), r.answer(); check("HTTP/1.0 that wants to stay", a == b and a[1]["connection"] == "keep-alive" and a[2] == files["a.txt"], (a, b))
    # HEAD
    for path in (b"/a.txt", b"/nope", b"/numbers/5"):
        with connect() as s:
            s.sendall((b"HEAD " + path + b" HTTP/1.1\r\n" + H + b"\r\n") + b"GET " + path + b" HTTP/1.1\r\n" + END); r = Reader(s); a, b = r.answer(True), r.answer()
            for h in (a[1], b[1]): h.pop("date"); h.pop("connection", 0)
            check(f"HEAD {path.decode()} says the same as GET, and has no body", a[:2] == b[:2] and rest(s) == b"", (a, b))
    # Uploads
    def upload(body, how):
        with connect(30) as s:
            s.sendall(b"POST /upload HTTP/1.1\r\n" + H)
            if how: 
                rng = random.Random(len(body)); out = b""; i = 0
                while i < len(body): n = rng.choice([1, 7, 1000, 70000]); q = body[i:i + n]; out += b"%x\r\n" % len(q) + q + b"\r\n"; i += n
                s.sendall(b"Transfer-Encoding: Chunked\r\n\r\n" + out + b"0\r\n\r\n")
            else: s.sendall(b"Content-Length: %d\r\n\r\n" % len(body) + body)
            r = Reader(s); a = r.answer(); s.sendall(b"GET /a.txt HTTP/1.1\r\n" + H + b"\r\n"); return a[2] == summed(body) and r.answer()[2] == files["a.txt"]
    for n in (0, 1, 65536, 3_000_001):
        for how in (False, True): check(f"an upload of {n} bytes{' in chunks' if how else ''}, and the client stays", upload(big[:n], how))
    with connect() as s:
        s.sendall(b"POST /echo HTTP/1.1\r\n" + H + b"Expect: 100-continue\r\nContent-Length: 5\r\n\r\n"); r = Reader(s); a = r.answer(); s.sendall(b"hello"); b = r.answer(); check("100 Continue", a == (100, {}, b"") and b[2] == b"hello", (a, b))
    with connect() as s:
        s.sendall(b"POST /echo HTTP/1.1\r\n" + H + b"Expect: 100-continue\r\nContent-Length: 5000000\r\n\r\n"); a = Reader(s).answer(); check("too long: said before it is sent", a[0] == 413 and a[1]["connection"] == "close", a)
    a = raw(b"POST /echo HTTP/1.1\r\n" + H + b"Content-Length: 5000000\r\n\r\n" + b"x" * 5000000); check("too long: the answer comes all the same", a.startswith(b"HTTP/1.1 413") and a.endswith(b"too long.\n"), a[-200:])
    a = raw(b"POST /echo HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n" + b"10000\r\n" + b"x" * 65536 + b"\r\n" + b"FFFFF\r\n" + b"x" * 1048575 + b"\r\n0\r\n\r\n"); check("too long in chunks", a.startswith(b"HTTP/1.1 413"), a[-200:])
    # A body that nobody reads must not be taken for a request.
    inner = b"GET /a.txt HTTP/1.1\r\n" + H + b"\r\n"
    a = raw(b"POST /nope HTTP/1.1\r\n" + H + b"Content-Length: %d\r\n\r\n" % len(inner) + inner + b"GET /sub/ HTTP/1.1\r\n" + END); check("a body that nobody has read is skipped", a.count(b"HTTP/1.1 ") == 2 and a.endswith(b"below") and files["a.txt"] not in a, a)
    a = raw(b"POST /nope HTTP/1.1\r\n" + H + b"Content-Length: 500000\r\n\r\n" + inner); check("or the connection ends", a.count(b"HTTP/1.1 ") == 1 and b"Connection: close" in a and files["a.txt"] not in a, a)
    # What two servers could read in two ways, and other things that make no sense. Each has a second request behind it, which must not be answered.
    G = b"GET /a.txt HTTP/1.1\r\n"; P = b"POST /echo HTTP/1.1\r\n" + H; C = P + b"Transfer-Encoding: chunked\r\n\r\n"
    for n, data, status in [
        ("no Host", G + b"\r\n", 400), ("two Hosts", G + H + H + b"\r\n", 400), ("a Host with a path", G + b"Host: x/y\r\n\r\n", 400), ("a Host with a name before it", G + b"Host: a@b\r\n\r\n", 400), ("a Host with two ports", G + b"Host: a:1:2\r\n\r\n", 400),
        ("a space before the colon", G + H + b"A : b\r\n\r\n", 400), ("a folded line", G + H + b"A: b\r\n c\r\n\r\n", 400), ("a line without a colon", G + H + b"what\r\n\r\n", 400), ("an empty name", G + H + b": b\r\n\r\n", 400),
        ("LF alone", b"GET /a.txt HTTP/1.1\nHost: x\n\n", 400), ("LF alone in the middle", G + b"A: b\n" + H + b"\r\n", 400), ("CR alone", G + H + b"A: b\rC: d\r\n\r\n", 400), ("a zero byte", G + H + b"A: b\0\r\n\r\n", 400), *((f"the control character {c}", G + H + b"A: b%cc\r\n\r\n" % c, 400) for c in (1, 8, 31, 127)),
        ("two spaces", b"GET  /a.txt HTTP/1.1\r\n" + H + b"\r\n", 400), ("a tab", b"GET\t/a.txt HTTP/1.1\r\n" + H + b"\r\n", 400), ("no version", b"GET /a.txt\r\n\r\n", 400), ("small letters", b"GET /a.txt http/1.1\r\n" + H + b"\r\n", 400), ("HTTP/1.10", b"GET /a.txt HTTP/1.10\r\n" + H + b"\r\n", 400),
        ("HTTP/2", b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n", 505), ("CONNECT", b"CONNECT x:1 HTTP/1.1\r\n" + H + b"\r\n", 501), ("a target without /", b"GET a.txt HTTP/1.1\r\n" + H + b"\r\n", 400), ("a #", b"GET /a.txt#b HTTP/1.1\r\n" + H + b"\r\n", 400), ("letters that are not ASCII", "GET /あ HTTP/1.1\r\n".encode() + H + b"\r\n", 400), ("* for GET", b"GET * HTTP/1.1\r\n" + H + b"\r\n", 400),
        ("noise", bytes(range(256)) + b"\r\n\r\n", 400), ("TLS", b"\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03\n", 400), ("a long target", b"GET /" + b"a" * 9000 + b" HTTP/1.1\r\n" + H + b"\r\n", 414), ("a long head", G + H + b"A: " + b"b" * 17000 + b"\r\n\r\n", 431), ("an endless head", G + b"A: " + b"b" * 100000, 431), ("101 headers", G + H + b"A: b\r\n" * 100 + b"\r\n", 431),
        ("two lengths", P + b"Content-Length: 1\r\nContent-Length: 1\r\n\r\na", 400), ("a list of lengths", P + b"Content-Length: 1, 1\r\n\r\na", 400), ("a length and chunks", P + b"Content-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", 400), ("-1", P + b"Content-Length: -1\r\n\r\n", 400), ("+1", P + b"Content-Length: +1\r\n\r\na", 400), ("0x1", P + b"Content-Length: 0x1\r\n\r\na", 400), ("no length", P + b"Content-Length:\r\n\r\n", 400), ("a huge length", P + b"Content-Length: " + b"9" * 30 + b"\r\n\r\n", 413),
        ("chunks with HTTP/1.0", b"POST /echo HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", 400), ("chunks twice", P + b"Transfer-Encoding: chunked, chunked\r\n\r\n0\r\n\r\n", 400), ("chunks not at the end", P + b"Transfer-Encoding: chunked, gzip\r\n\r\n", 400), ("packed chunks", P + b"Transfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", 501), ("an unknown way", P + b"Transfer-Encoding: xchunked\r\n\r\n0\r\n\r\n", 400), ("an empty way", P + b"Transfer-Encoding:\r\n\r\n", 400),
        ("a chunk without a size", C + b"\r\n\r\n", 400), ("a size that is no number", C + b"xyz\r\n\r\n", 400), ("0x5", C + b"0x5\r\nhello\r\n0\r\n\r\n", 400), ("a negative size", C + b"-1\r\n\r\n", 400), ("a huge size", C + b"F" * 16 + b"\r\n", 400), ("a chunk that is longer", C + b"3\r\nhello\r\n0\r\n\r\n", 400), ("a chunk that ends with LF", C + b"5\r\nhello\n0\r\n\r\n", 400), ("a size that ends with LF", C + b"5\nhello\r\n0\r\n\r\n", 400), ("a CR in a size", C + b"5\r;\r\nhello\r\n0\r\n\r\n", 400), ("two words as a size", C + b"5 5\r\nhello\r\n0\r\n\r\n", 400),
        ("LF alone behind the chunks", C + b"0\r\nA: b\n\r\n", 400), ("a zero byte behind the chunks", C + b"0\r\nA: \0\r\n\r\n", 400), ("an endless line of a size", C + b"5;" + b"a" * 5000, 400), ("endless headers behind the chunks", C + b"0\r\n" + b"A: b\r\n" * 2000, 400)]:
        a = raw(data + inner); check("refused: " + n, a.startswith(b"HTTP/1.1 %d " % status) and a.count(b"HTTP/1.1 ") == 1 and b"Connection: close" in a and files["a.txt"] not in a, a)
    t = time.time(); a = raw(b"GET / HTTP/1.1\nHost: x\n\n"); check("LF alone is refused at once", a.startswith(b"HTTP/1.1 400") and time.time() - t < 1, (a, time.time() - t))
    for n, data in [("empty lines before it", b"\r\n\r\n" + G + END), ("the whole address", b"GET http://y:80/a.txt?q HTTP/1.1\r\n" + END), ("no space behind the colon", G + b"Host:x\r\nConnection:close\r\n\r\n"), ("spaces around a value", G + H + b"Connection: \t foo , close \t\r\n\r\n"), ("Latin-1 in a value", G + b"A: \xe9\r\n" + END), ("IPv6", G + b"Host: [::1]:80\r\nConnection: close\r\n\r\n"), ("small letters", G + b"hOST: x\r\nconnection: CLOSE\r\n\r\n"), ("HTTP/1.7", G.replace(b"1.1", b"1.7") + END)]:
        a = raw(data); check("fine: " + n, a.startswith(b"HTTP/1.1 200 ") and a.endswith(files["a.txt"]), a)
    # Files
    s, h, b = get(b"/a.txt"); tag, changed = h["etag"].encode(), h["last-modified"].encode()
    check("a date, a tag and a type", changed == b"Sun, 09 Sep 2001 01:46:40 GMT" and re.fullmatch(rb'"[0-9a-f]+-1a"', tag) and h["content-type"] == "text/plain; charset=utf-8" and h["cache-control"] == "no-cache" and abs(email.utils.parsedate_to_datetime(h["date"]).timestamp() - time.time()) < 3, h)
    for n, hs, status in [("the same tag", [b"If-None-Match: " + tag], 304), ("one of many", [b'If-None-Match: "x", W/' + tag], 304), ("any", [b"If-None-Match: *"], 304), ("another tag", [b'If-None-Match: "x"'], 200), ("the tag counts, not the date", [b'If-None-Match: "x"', b"If-Modified-Since: " + changed], 200), ("the same date", [b"If-Modified-Since: " + changed], 304), ("another date", [b"If-Modified-Since: Sun, 09 Sep 2001 01:46:39 GMT"], 200), ("no date", [b"If-Modified-Since: x"], 200), ("If-Match", [b"If-Match: " + tag], 200), ("If-Match with another", [b'If-Match: "x"'], 412), ("If-Match, weak", [b"If-Match: W/" + tag], 412)]:
        a = get(b"/a.txt", *hs); check("what the client has: " + n, a[0] == status and (status != 304 or a[1]["etag"].encode() == tag and "content-length" not in a[1] and "content-type" not in a[1]) and (status != 200 or a[2] == b), a)
    for n, r, want in [("begin", b"0-4", (0, 5)), ("middle", b"5-6", (5, 7)), ("one byte", b"25-25", (25, 26)), ("to the end", b"20-", (20, 26)), ("beyond the end", b"20-999", (20, 26)), ("the last ones", b"-3", (23, 26)), ("more than all", b"-99", (0, 26)), ("all", b"0-", (0, 26))]:
        a = get(b"/a.txt", b"Range: bytes=" + r); check("a range: " + n, a[0] == 206 and a[2] == b[want[0]:want[1]] and a[1]["content-range"] == f"bytes {want[0]}-{want[1] - 1}/26", a)
    for r in (b"bytes=26-", b"bytes=99-100", b"bytes=-0"): a = get(b"/a.txt", b"Range: " + r); check(f"outside: {r.decode()}", a[0] == 416 and a[1]["content-range"] == "bytes */26", a)
    check("a range of an empty file", get(b"/empty", b"Range: bytes=0-")[0] == 416)
    for r in (b"bytes=3-2", b"bytes=a-", b"bytes=-", b"bytes=1-2,4-5", b"lines=1-2", b"bytes=" + b"9" * 40 + b"-"): a = get(b"/a.txt", b"Range: " + r); check(f"no range: {r.decode()[:20]}", a[0] == 200 and a[2] == b, a)
    for n, v, status in [("the same tag", tag, 206), ("the same date", changed, 206), ("another tag", b'"x"', 200), ("a weak one", b"W/" + tag, 200)]: check("If-Range with " + n, get(b"/a.txt", b"Range: bytes=1-2", b"If-Range: " + v)[0] == status)
    a = get(b"/big.bin", b"Range: bytes=2900000-2999999"); check("a range far behind", a[2] == big[2900000:3000000], (a[:2], len(a[2])))
    check("HEAD knows no ranges", get(b"/a.txt", b"Range: bytes=1-2", method=b"HEAD")[0] == 200)
    os.utime(root + "/fresh"); a = get(b"/fresh"); check("what was changed just now has no tag", "etag" not in a[1] and "last-modified" not in a[1], a); check("a link", get(b"/link")[2] == b)
    open(root + "/a.txt", "ab").write(b"!"); check("a changed file is sent again", get(b"/a.txt", b"If-None-Match: " + tag)[2] == b + b"!"); open(root + "/a.txt", "wb").write(b)
    a = get(b"/a.txt", method=b"DELETE"); check("files can only be read", a[0] == 405 and a[1]["allow"] == "GET, HEAD", a)
    for path in (b"/.secret", b"/%2esecret", b"/../www/a.txt", b"/%2e%2e/www/a.txt", b"/sub", b"/sub/../a.txt", b"//a.txt", b"/a.txt%00", b"/a%", b"/%zz"): a = get(path); check(f"not found: {path.decode()}", a[0] == 404, a)
    # Packed
    Z = b"Accept-Encoding: gzip"; page = b"<p>all the same</p>\n"; numbers = b"".join(b"%d\n" % i for i in range(5000))
    for path, body in [(b"/long.txt", text), (b"/numbers/5000", numbers), (b"/numbers/0", b""), (b"/large", page * 20000), (b"/small", page * 100)]:
        a, b_ = get(path, Z), get(path); check(f"packed: {path.decode()}", a[0] == 200 and a[1].get("content-encoding") == "gzip" and a[1]["vary"] == b_[1]["vary"] == "Accept-Encoding" and gzip.decompress(a[2]) == body == b_[2] and "content-encoding" not in b_[1] and (not body or len(a[2]) < len(body) / 2), (a[:2], len(a[2]), b_[:2]))
        with connect() as s:
            s.sendall((b"HEAD " + path + b" HTTP/1.1\r\n" + Z + b"\r\n" + H + b"\r\n") + b"GET " + path + b" HTTP/1.1\r\n" + Z + b"\r\n" + H + b"\r\n" + b"GET /a.txt HTTP/1.1\r\n" + END); q = Reader(s); x, y = q.answer(True), q.answer(); z = q.answer()
            for h in (x[1], y[1]): h.pop("date")
            check(f"packed: HEAD {path.decode()}, and the client stays", x[:2] == y[:2] and gzip.decompress(y[2]) == body and z[2] == files["a.txt"], (x, y[:2], z))
    for n, v, want in [("many", b"br, GZIP;q=0.5 , x", True), ("x-gzip", b"x-gzip", True), ("any", b"*", True), ("q=0", b"gzip;q=0", False), ("q = 0.000", b"gzip ; q = 0.000, *", False), ("any but this", b"*;q=1, gzip;q=0", False), ("nothing of all", b"*;q=0", False), ("q=0.001", b"gzip;q=0.001", True), ("others", b"br, zstd", False), ("empty", b"", False), ("a name that begins so", b"gzipped", False)]:
        a = get(b"/long.txt", b"Accept-Encoding: " + v); check("Accept-Encoding: " + n, ("content-encoding" in a[1]) == want and (gzip.decompress(a[2]) if want else a[2]) == text, a[1])
    for path in (b"/short.txt", b"/p.png", b"/nope"): a = get(path, Z); check(f"not packed: {path.decode()}", "content-encoding" not in a[1] and "vary" not in a[1] and "content-length" in a[1], a[1])
    a = raw(b"GET /long.txt HTTP/1.0\r\nAccept-Encoding: gzip\r\n\r\n"); check("not packed for HTTP/1.0", a.endswith(text) and b"gzip" not in a, a[:300])
    tag = get(b"/long.txt")[1]["etag"].encode(); a = get(b"/long.txt", Z); check("the tag of what is packed is weak", a[1]["etag"].encode() == b"W/" + tag and "accept-ranges" not in a[1], a[1])
    for t in (tag, b"W/" + tag): a = get(b"/long.txt", Z, b"If-None-Match: " + t); check("304 for what the client has packed or not", a[0] == 304 and a[1]["vary"] == "Accept-Encoding" and "content-encoding" not in a[1], a)
    check("the tag of an answer too", (get(b"/small", Z)[1]["etag"], get(b"/small")[1]["etag"]) == ('W/"1"', '"1"'))
    a = get(b"/small", Z, b'If-None-Match: W/"1"'); check("304 for an answer of the program", a[0] == 304 and "content-encoding" not in a[1], a)
    a = get(b"/long.txt", Z, b"Range: bytes=5-9"); check("a range is not packed", a[0] == 206 and a[2] == text[5:10] and "content-encoding" not in a[1], a)
    a = get(b"/numbers/100", Z); check("a short piece", gzip.decompress(a[2]) == b"".join(b"%d\n" % i for i in range(100)), a)
    def busy(): return {int(t): sum(map(int, open(f"/proc/{p.pid}/task/{t}/stat").read().rsplit(")", 1)[1].split()[11:13])) for t in os.listdir(f"/proc/{p.pid}/task")}
    def packs(path):
        with connect(30) as s:
            r = Reader(s)
            for _ in range(8): s.sendall(b"GET " + path + b" HTTP/1.1\r\n" + Z + b"\r\n" + H + b"\r\n"); r.answer()
    for path in (b"/long.txt", b"/large", b"/numbers/50000", b"/small"):
        x = busy()
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            for _ in range(60 if path == b"/small" else 1): list(pool.map(packs, [path] * 4))
        used = sorted((v - x.get(t, 0) for t, v in busy().items()), reverse=True); check(f"four other threads pack {path.decode()}", sum(v > 1 for v in used) >= 4, used)
    # Events
    class Listener:
        def __init__(self, *headers):
            self.s = connect(5); self.s.sendall(b"GET /events HTTP/1.1\r\n" + b"".join(h + b"\r\n" for h in headers) + H + b"\r\n"); self.r = Reader(self.s); self.status = self.r.line(); self.h = {}
            while l := self.r.line(): k, v = l.split(b": ", 1); self.h[k.lower()] = v
        def next(self):
            while True:
                d = self.r.take(int(self.r.line(), 16)); assert self.r.take(2) == b"\r\n"
                if d != b":\n\n": return d
    def say(text): return Reader(s_).answer() if (s_ := connect()).sendall(b"POST /say HTTP/1.1\r\n" + H + b"Content-Length: %d\r\n\r\n" % len(text) + text) is None else None
    l = [Listener() for _ in range(5)]; check("a browser listens", all(x.status.startswith(b"HTTP/1.1 200") and x.h[b"content-type"] == b"text/event-stream" for x in l), l[0].h)
    time.sleep(.1); t = time.time(); say("一つ".encode()); got = [x.next() for x in l]; t = time.time() - t; check("all hear it at once", got == ["id: 1\ndata: 一つ\n\n".encode()] * 5 and t < .3, (got, t))
    say(b"a\nid: 9\r\nb\rc"); a = l[0].next(); check("a line is no field", a == b"id: 2\ndata: a\ndata: id: 9\ndata: b\ndata: c\n\n", a); l[1].next()
    for i in range(20): say(b"%d" % i)
    a = [l[0].next() for _ in range(20)]; check("in their order", a == [b"id: %d\ndata: %d\n\n" % (i + 3, i) for i in range(20)], a)
    x = Listener(b"Last-Event-ID: 20"); a = [x.next(), x.next()]; check("who comes again hears what it has missed", a == [b"id: 21\ndata: 18\n\n", b"id: 22\ndata: 19\n\n"], a); x.s.close()
    time.sleep(3); say(b"late"); a = l[0].next(); check("after a pause", a == b"id: 23\ndata: late\n\n", a)
    n = fds(p); [x.s.close() for x in l]; time.sleep(.3); check("those who have gone are noticed at once", fds(p) <= n - 5, (n, fds(p)))
    # Dates of files, from 1970 on, with the ends of days, months and leap years among them.
    n = random.Random(2); l = [0, 59, 3599, 86399, 951782399, 951782400, 951868799, 951868800, 1709251199, 1709251200, 1735689599, 1735689600] + [n.randrange(1 << 30) for _ in range(300)]; wrong = []
    with connect() as s:
        r = Reader(s)
        for i in l:
            os.utime(root + "/short.txt", (i, i)); s.sendall(b"HEAD /short.txt HTTP/1.1\r\n" + H + b"\r\n"); a = r.answer(True)[1].get("last-modified")
            if a != email.utils.formatdate(i, usegmt=True): wrong.append((i, a))
    os.utime(root + "/short.txt", (1e9, 1e9)); check("dates are right", not wrong, wrong)
    # More ask without a pause than there are threads, and nobody has to wait until another is done. They all ask while the server stands still, so that only the order counts, and not the time.
    l = [connect() for _ in range(8)]; get(b"/sub/"); os.kill(p.pid, signal.SIGSTOP); os.waitpid(p.pid, os.WUNTRACED)
    for i, s in enumerate(l): s.sendall((b"POST /say HTTP/1.1\r\n" + H + b"Content-Length: 1\r\n\r\n%d" % i) * 10)
    os.kill(p.pid, signal.SIGCONT)
    for s in l: r = Reader(s); [r.answer() for _ in range(10)]; s.close()
    x = Listener(b"Last-Event-ID: 23"); a = [int(x.next().split(b"data: ")[1]) for _ in range(80)]; x.s.close()
    first = min([i for i, c in enumerate(a) if c == x][9] for x in range(8)); late = [c for c in range(8) if a[:first].count(c) < 3]
    # On a busy computer a thread can stand still with the client that it has just then. So three may be late, one for each other thread.
    # In a release a client stays with its thread, and there are two with each, so it may be six. That these two take turns is looked at in crowd.py.
    check("clients that ask without a pause take turns", len(late) <= (6 if os.environ.get("BOOST") else 3), (late, a))
    # Time
    def silent(data, low, high, want):
        with connect() as s: s.sendall(data); t = time.time(); a = rest(s); t = time.time() - t; return low < t < high and a.count(b"HTTP/1.1 ") == want.count(b"HTTP/1.1 ") and a.startswith(want[:12]), (t, a)
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        l = [(n, pool.submit(silent, *a)) for n, a in [("says nothing", (b"", 1.5, 3, b"")), ("stops in the head", (b"GET / HT", 1.5, 3, b"HTTP/1.1 408")), ("stops in the body", (P + b"Content-Length: 9\r\n\r\nabc", 1.5, 3, b"HTTP/1.1 408")), ("stops in a chunk", (C + b"9\r\nabc", 1.5, 3, b"HTTP/1.1 408")), ("says nothing after an answer", (b"GET /sub/ HTTP/1.1\r\n" + H + b"\r\n", 4.5, 6.5, b"HTTP/1.1 200")), ("stops in the second head", (b"GET /sub/ HTTP/1.1\r\n" + H + b"\r\nGET", 1.5, 3, b"HTTP/1.1 200 HTTP/1.1 "))]]
        for n, f in l: ok, got = f.result(); check("a client that " + n, ok, got)
    # Many idle clients: 40 may stay, of 60 places.
    l = []
    for i in range(55): s = connect(); s.sendall(b"GET /sub/ HTTP/1.1\r\n" + H + b"\r\n"); l.append((s, Reader(s))); l[-1][1].answer()
    time.sleep(.2); closed = 0
    for s, _ in l:
        s.setblocking(False)
        try: closed += s.recv(9) == b""
        except BlockingIOError: pass
    t = time.time(); a = get(b"/sub/"); check("only 40 may be idle, and others get in", closed == 15 and a[2] == b"below" and time.time() - t < .5, (closed, time.time() - t)); [s.close() for s, _ in l]
    # Whoever asks without a pause does not keep the others waiting.
    q = b"GET /numbers/20 HTTP/1.1\r\n" + H + b"\r\n"; stop = [False]
    def greedy():
        with connect(20) as s:
            def drain():
                try:
                    while s.recv(1 << 20): pass
                except OSError: pass
            f = pool.submit(drain); n = 0
            while not stop[0]: s.sendall(q * 500); n += 500
            s.shutdown(socket.SHUT_WR); f.result(); return n
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        t0 = time.time(); g = pool.submit(greedy); time.sleep(.5); times = []
        for _ in range(20): t = time.time(); get(b"/sub/"); times.append(time.time() - t)
        time.sleep(.5); stop[0] = True; n = g.result(); check("a greedy client does not stop the others", max(times) < .5, times); print(f"{n / (time.time() - t0):.0f} requests a second over one connection")
    # Real clients
    c = http.client.HTTPConnection(*ADDRESS, timeout=10); got = []; port = None
    for path, body in [("/a.txt", b), ("/numbers/2000", b"".join(b"%d\n" % i for i in range(2000))), ("/big.bin", big)]: c.request("GET", path); got.append(c.getresponse().read() == body); port = port or c.sock.getsockname(); got.append(port == c.sock.getsockname())
    c.request("POST", "/upload", body=iter([b"ab", b"cde"]), encode_chunked=True, headers={"Transfer-Encoding": "chunked"}); got.append(c.getresponse().read() == summed(b"abcde")); check("http.client, over one connection", all(got), got); c.close()
    if shutil.which("curl"):
        u = f"http://127.0.0.1:{PORT}"; open(d + "/up", "wb").write(big); open(d + "/part", "wb").write(big[:1000000])
        r = subprocess.run(["curl", "-sS", "-v", u + "/a.txt", u + "/numbers/3", "-T", d + "/up", "-X", "POST", u + "/upload"], capture_output=True, timeout=20); r = subprocess.run(["curl", "-sSv", u + "/a.txt", u + "/numbers/3"], capture_output=True, timeout=20)
        check("curl, over one connection", r.stdout == b + b"0\n1\n2\n" and r.stderr.count(b"Connected to") <= 1 and b"-use" in r.stderr.lower().replace(b"reusing", b"-use"), r)
        r = subprocess.run(["curl", "-sS", "--compressed", u + "/long.txt", u + "/numbers/5000"], capture_output=True, timeout=20); check("curl unpacks it", r.stdout == text + numbers, len(r.stdout))
        for more in ([], ["-H", "Transfer-Encoding: chunked"], ["-H", "Expect: 100-continue"]): r = subprocess.run(["curl", "-sS", "--data-binary", "@" + d + "/up", *more, u + "/upload"], capture_output=True, timeout=20); check(f"curl sends 3 MB {more}", r.stdout == summed(big), r)
        r = subprocess.run(["curl", "-sS", "-C", "-", "-o", d + "/part", u + "/big.bin"], capture_output=True, timeout=20); check("curl goes on with half a file", open(d + "/part", "rb").read() == big, r)
    # Clients that vanish anywhere
    def vanish(i):
        r = random.Random(i); s = connect(); data = r.choice([mixed, P + b"Content-Length: 99999\r\n\r\nabc", b"GET /big.bin HTTP/1.1\r\n" + H + b"\r\n", b"GET /numbers/100000 HTTP/1.1\r\n" + H + b"\r\n", b"GET /long.txt HTTP/1.1\r\nAccept-Encoding: gzip\r\n" + H + b"\r\n"]); s.sendall(data[:r.choice([5, 60, len(data)])])
        if r.random() < .5: s.recv(r.choice([1, 5000]))
        if r.random() < .5: s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        s.close()
    with concurrent.futures.ThreadPoolExecutor(20) as pool: list(pool.map(vanish, range(1000)))
    for _ in range(200):
        if fds(p) == idle: break
        time.sleep(.05)
    check("nothing is left of 1000 clients that vanish", fds(p) == idle and p.poll() is None, (fds(p), idle)); check("and it still serves", get(b"/a.txt")[2] == b)
    # The count of idle clients is right again: 40 can stay once more.
    l = []
    for i in range(40): s = connect(); s.sendall(b"GET /sub/ HTTP/1.1\r\n" + H + b"\r\n"); l.append(s); Reader(s).answer()
    time.sleep(.2); ok = []
    for s in l: s.sendall(b"GET /sub/ HTTP/1.1\r\n" + H + b"\r\n"); ok.append(Reader(s).answer()[2] == b"below"); s.close()
    check("none of the idle ones was forgotten", all(ok), ok)
finally: p.kill(); p.wait(); shutil.rmtree(d)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
