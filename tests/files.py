"""Tests the file server of examples/files.py. Usage: files.py ELF [many]
With `many`, the server is expected to serve others while a client does not read."""
import build, hashlib, os, random, socket, subprocess, sys, tempfile, time
ADDRESS = ("127.0.0.1", int(os.environ.get("PORT", 18080)))
elf = os.path.abspath(sys.argv[1])
if socket.socket().connect_ex(ADDRESS) == 0: sys.exit(f"port {ADDRESS[1]} is in use")
failed = []
def check(name, passed, got=""):
    if not passed: failed.append(name); print("FAIL", name, repr(got)[:200])
def read(s):
    data = bytearray()
    while part := s.recv(1 << 16): data += part
    return bytes(data)
def raw(request, timeout=15):
    with socket.create_connection(ADDRESS, timeout) as s:
        s.sendall(request); return read(s)
def get(path): return raw(b"GET " + path + b" HTTP/1.1\r\nHost: x\r\n\r\n")
def ok(path, body, type):
    head, _, got = get(path).partition(b"\r\n\r\n")
    lines = head.split(b"\r\n")
    check(path, lines[0] == b"HTTP/1.1 200 OK" and got == body and b"Content-Length: %d" % len(body) in lines
          and any(l.startswith(b"Content-Type: " + type) for l in lines), head + b" ... %d" % len(got))
def status(path, code):
    got = get(path); check((path[:60], code), got.startswith(b"HTTP/1.1 %d " % code), got)
def descriptors(p): return sorted(os.listdir(f"/proc/{p.pid}/fd"))

with tempfile.TemporaryDirectory() as top:
    root = f"{top}/www"; os.makedirs(f"{root}/sub/.hidden"); os.makedirs(f"{top}/www-other")
    big = random.Random(1).randbytes(5_000_003)
    files = {"index.html": b"<h1>hi</h1>", "a.txt": "こんにちは\n".encode(), "empty.txt": b"", "sub/x.css": b"a{}", "big.bin": big,
             "s.js": b"1", "d.json": b"{}", "i.png": b"\x89PNG", "j.jpg": b"j", "v.svg": b"<svg/>", "noext": b"n", "a.b.txt": b"dots", "txt": b"t",
             "piece": b"p" * 65536, "piece1": b"q" * 65537, "a..b": b"inner dots",
             ".secret": b"SECRET", "sub/.hidden/x": b"SECRET", "../outside.txt": b"SECRET", "../www-other/x": b"SECRET", "locked": b"SECRET"}
    for n, b in files.items(): open(f"{root}/{n}", "wb").write(b)
    os.chmod(f"{root}/locked", 0)
    os.symlink("a.txt", f"{root}/inner"); os.symlink("../outside.txt", f"{root}/outer"); os.symlink("/etc/passwd", f"{root}/passwd")
    os.symlink("loop", f"{root}/loop"); os.mkfifo(f"{root}/pipe")
    p = subprocess.Popen([elf], cwd=root)
    try:
        build.listens(ADDRESS[1], p); time.sleep(0.05); before = descriptors(p)
        ok(b"/", b"<h1>hi</h1>", b"text/html"); ok(b"/index.html", b"<h1>hi</h1>", b"text/html")
        for n, t in [("a.txt", b"text/plain"), ("empty.txt", b"text/plain"), ("sub/x.css", b"text/css"), ("big.bin", b"application/octet"),
                     ("s.js", b"text/javascript"), ("d.json", b"application/json"), ("i.png", b"image/png"), ("j.jpg", b"image/jpeg"),
                     ("v.svg", b"image/svg"), ("noext", b"application/octet"), ("a.b.txt", b"text/plain"), ("txt", b"application/octet"),
                     ("piece", b"application/octet"), ("piece1", b"application/octet"), ("a..b", b"application/octet")]:
            ok(b"/" + n.encode(), files[n], t)
        ok(b"/a.txt?x=../y", files["a.txt"], b"text/plain"); ok(b"/inner", files["a.txt"], b"application/octet")
        for n in [b"/nope", b"/sub", b"/sub/", b"/a.txt/x", b"/locked", b"/pipe", b"/loop", b"/outer", b"/passwd", b"/.secret", b"/sub/.hidden/x",
                  b"/../outside.txt", b"/sub/../../outside.txt", b"/../www-other/x", b"//etc/passwd", b"/%2e%2e/outside.txt", b"/%2esecret",
                  b"/./.secret", b"/a.txt\0", b"/" + b"a" * 300, b"/" + b"a/" * 1500, b"/?"]:
            status(n, 404)
        check("POST", raw(b"POST /a.txt HTTP/1.1\r\n\r\n").startswith(b"HTTP/1.1 405 "))
        # The name must end inside the request, and nothing of an older one may be used.
        get(b"/a.txt"); check("cut request", raw(b"GET /a").startswith(b"HTTP/1.1 408 " if len(sys.argv) > 2 else b"HTTP/1.1 404 "))
        check("full buffer", raw(b"GET /" + b"b" * 4091).startswith(b"HTTP/1.1 431 " if len(sys.argv) > 2 else b"HTTP/1.1 404 "))
        # Clients that leave in the middle, also of a big file
        for _ in range(20):
            s = socket.create_connection(ADDRESS); s.sendall(b"GET /big.bin HTTP/1.1\r\n\r\n"); s.recv(10); s.close()
        ok(b"/a.txt", files["a.txt"], b"text/plain")
        end = time.time() + 5  # it may not have noticed yet that they are gone
        while time.time() < end and descriptors(p) != before: time.sleep(0.05)
        check("descriptors", descriptors(p) == before, descriptors(p)); check("alive", p.poll() is None)
        # A client that does not read is dropped. Each send waits 2 s, and the first ones may still send a part.
        s = socket.socket(); s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096); s.connect(ADDRESS)
        s.sendall(b"GET /big.bin HTTP/1.1\r\n\r\n"); began = time.time(); ok(b"/a.txt", files["a.txt"], b"text/plain")
        took = time.time() - began; many = len(sys.argv) > 2
        check("client that does not read", took < 1 if many else 1.5 < took < 9, took)
        while many and time.time() - began < 9 and descriptors(p) != before: time.sleep(0.1)
        if not many: s.close()
        check("descriptors at the end", descriptors(p) == before)
    finally:
        p.kill(); p.wait(); os.chmod(f"{root}/locked", 0o600)
print("pass" if not failed else f"{len(failed)} failed"); sys.exit(bool(failed))
