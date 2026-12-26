import concurrent.futures, os, re, socket, socketserver, subprocess, sys, tempfile, threading, time
exe, step = os.path.abspath(sys.argv[1]), int(sys.argv[2])
hits = {}; lock = threading.Lock()
def back(port):
    class B(socketserver.BaseRequestHandler):
        def handle(self):
            s, got = self.request, b""
            while b"\r\n\r\n" not in got:
                p = s.recv(65536)
                if not p: return
                got += p
            path = got.split(b" ")[1].decode()
            with lock: hits[path] = hits.get(path, 0) + 1
            body = b"x" * 300000 if path == "/big" else b"%d %s %d" % (port, path.encode(), hits[path])
            if b"uthorization" in got: body = b"TOKEN PASSED ON"
            try: s.sendall(b"HTTP/1.1 200 OK\r\nX-Back: 1\r\n\r\n" + body)
            except OSError: pass
    class T(socketserver.ThreadingTCPServer): allow_reuse_address = daemon_threads = True
    t = T(("127.0.0.1", port), B); threading.Thread(target=t.serve_forever, daemon=True).start(); return t
TOK = {"staff": "tok-ann", "admin": "tok-bob", "partner": "tok-cyd"}
ids = []; heads = []
def raw(data):
    with socket.create_connection(("127.0.0.1", 18080), 20) as s:
        s.sendall(data); got = bytearray()
        try:
            while p := s.recv(1 << 16): got += p
        except ConnectionResetError: pass
    head, _, body = bytes(got).partition(b"\r\n\r\n"); m = re.findall(rb"\r\nX-Request: (\d+)(?=\r\n|$)", head)
    with lock: heads.append(head)
    if b"X-Back" in head: kind = "back"; good = not m
    else:
        kind = "own"; good = len(m) == (1 if step == 3 else 0); ids.extend(map(int, m))
    if not good: problems.append((data[:60], head))
    return int(head.split()[1]) if head else 0, body, head
problems = []; bad = 0
def ask(path, who=None):
    return raw(f"GET {path} HTTP/1.1\r\nHost: h\r\n{'Authorization: Bearer ' + TOK[who] + chr(13) + chr(10) if who else ''}\r\n".encode())
def check(n, ok, got=""):
    global bad; bad += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:400])
FILES = {"manuals": ("docs/manuals", "pub"), "drivers": ("docs/drivers", "pub"), "press": ("docs/press", "pub"), "catalog": ("shop/catalog", "pub"), "pictures": ("shop/pictures", "pub"),
 "orders": ("shop/orders", "staff"), "invoices": ("shop/invoices", "staff"), "handbook": ("staff/handbook", "staff"), "forms": ("staff/forms", "staff"), "minutes": ("staff/minutes", "staff"),
 "admin/audit": ("admin/audit", "admin"), "admin/backups": ("admin/backups", "admin"), "admin/keys": ("admin/keys", "admin"), "admin/rota": ("admin/rota", "staff"), "salaries": ("staff/salaries", "admin"),
 "partner/prices": ("partner/prices", "partner"), "partner/contracts": ("partner/contracts", "partner"), "partner/samples": ("partner/samples", "partner")}
if step >= 2: FILES["partner/invoices"] = ("partner/invoices", "partner")
MAY = {"pub": {None, "staff", "admin", "partner"}, "staff": {"staff", "admin"}, "admin": {"admin"}, "partner": {"partner", "admin"}, "any": {"staff", "admin", "partner"}}
PAGES = {"/counts/docs": "staff", "/counts/shop": "staff", "/counts/staff": "staff", "/counts/admin": "admin", "/counts/partner": "partner", "/counts/lost": "staff", "/counts/all": "staff", "/me": "any",
 "/staff": "staff", "/admin": "admin", "/partner": "partner", "/health": "pub", "/version": "pub", "/contact": "pub", "/tickets/a": "staff", "/stock/a": "partner", "/admin/machines/a": "admin", "/news/a": "any", "/api/a": "pub", "/search/a": "pub", "/weather/a": "pub"}
if socket.socket().connect_ex(("127.0.0.1", 18080)) == 0: sys.exit("port in use")
with tempfile.TemporaryDirectory() as d:
    for area, (folder, _) in FILES.items(): os.makedirs(f"{d}/{folder}"); open(f"{d}/{folder}/f.txt", "w").write("file of " + area)
    big = {"docs/manuals": 5_000_001, "partner/prices": 20_000_001, "staff/forms": 20_000_001}
    if step >= 2: big["partner/invoices"] = 20_000_001
    for f, n in big.items(): open(f"{d}/{f}/big", "wb").truncate(n)
    b1, b2 = back(18081), back(18082)
    p = subprocess.Popen([exe], cwd=d); time.sleep(.4); fds = lambda: len(os.listdir(f"/proc/{p.pid}/fd")); idle = fds()
    try:
        r = ask("/health"); check("first number is 1", step < 3 or ids == [1], ids)
        wrong = []
        for area, (folder, need) in FILES.items():
            for who in (None, "staff", "admin", "partner"):
                s, b, h = ask(f"/{area}/f.txt", who); want = (200, b"file of " + area.encode()) if who in MAY[need] else (401, b"who are you?\n")
                if (s, b) != want: wrong.append((area, who, s, b))
        check("files: who may", not wrong, wrong); wrong = []
        for path, need in PAGES.items():
            for who in (None, "staff", "admin", "partner"):
                s, b, h = ask(path, who)
                if s != (200 if who in MAY[need] else 401): wrong.append((path, who, s, b))
        check("pages: who may", not wrong, wrong)
        c = ask("/counts/partner", "partner")[1].decode()
        check("counted", ("2 partner/invoices/f.txt" if step >= 2 else "2 partner/samples/f.txt") in c and f"{8 if step >= 2 else 6} (total)" in c, c)
        c = ask("/counts/staff", "staff")[1].decode(); check("counted, staff", f"{7 if True else 0} (total)" in c, c)
        time.sleep(2.1)
        for area, n in [("drivers", 20), ("partner/samples", 10), ("admin/backups", 5)] + ([("partner/invoices", 5)] if step >= 2 else []):
            who = {"drivers": None, "admin/backups": "admin"}.get(area, "partner")
            got = [ask(f"/{area}/f.txt", who)[0] for _ in range(n + 3)]; check(f"limit of {area}", got == [200] * n + [429] * 3, got)
        time.sleep(2.1)
        if step >= 2:
            check("invoices, not there", ask("/partner/invoices/no", "partner")[:2] == (404, b"not found\n")); check("  counted as lost", b"1 no\n" in ask("/counts/lost", "staff")[1], ask("/counts/lost", "staff"))
            check("invoices too big", ask("/partner/invoices/big", "partner")[0] == 403)
            check("no way out", ask("/partner/invoices/../prices/f.txt", "partner")[0] == 404)
        check("sizes", [ask("/manuals/big")[0], ask("/partner/prices/big", "partner")[0], len(ask("/forms/big", "staff")[1])] == [403, 403, 20_000_001])
        h = ask("/manuals/f.txt")[2]; h = re.sub(rb"\r\nX-Request: \d+", b"", h)
        check("the rest of a head", h == b"HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 15\r\nConnection: close", h)
        h = ask("/manual")[2]; h = re.sub(rb"\r\nX-Request: \d+", b"", h)
        check("redirect", h == b"HTTP/1.1 302 Found\r\nLocation: /manuals/index.txt\r\nContent-Length: 0\r\nConnection: close", h)
        a = [ask("/search/k")[1] for _ in range(3)]; time.sleep(2.2); check("kept for 2 s", a == [b"18082 /k 1"] * 3 and ask("/search/k")[1] == b"18082 /k 2", a)
        check("big from behind", len(ask("/search/big")[1]) == 300000); check("news not kept", ask("/news/z", "staff")[1] != ask("/news/z", "staff")[1])
        check("404, 405, 431", [ask("/x")[0], raw(b"PUT / HTTP/1.1\r\n\r\n")[0], raw(b"GET /" + b"a" * 4091)[0]] == [404, 405, 431]); t = time.time(); check("408", raw(b"GET")[0] == 408 and time.time() - t < 2.6)
        b1.shutdown(); b1.server_close(); check("502", ask("/api/a")[0] == 502)
        with concurrent.futures.ThreadPoolExecutor(20) as pool: check("200 at once", all(r[0] == 200 for r in pool.map(lambda i: ask("/catalog/f.txt"), range(200))))
        check("headers", not problems, problems[:3])
        if step == 3: n = len(heads); check("numbers: each once, and none beyond the connections", len(set(ids)) == len(ids) and max(ids) == n, (len(ids), max(ids), n)); check("in order", ids[:100] == sorted(ids[:100]))
        time.sleep(.3); check("nothing left open", fds() == idle and p.poll() is None, (fds(), idle))
    finally: p.kill(); p.wait()
print("pass" if not bad else f"{bad} failed"); sys.exit(bad > 0)
