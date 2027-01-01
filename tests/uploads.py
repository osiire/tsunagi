#!/usr/bin/env python3
"""uploads.py PORT [tls]: forms with files, into memory and into a directory, and files that are given out from there. PORT must be free."""
import build, hashlib, json, os, random, re, socket, ssl, subprocess, sys, tempfile, threading, time
from urllib.parse import quote
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
HEAD = "module\npublic import Tsunagi public import Tsunagi.Data public import TsunagiHttp.Https public import TsunagiHttp\npublic section\nopen Tsunagi\n"
PROGRAM = """abbrev Where := Option Place
tsu cell shelf : Where := none
tsu function remember (path : place) -> ok writes shelf := ok (some path)
tsu function theShelf -> ok (directory : place) | none_ reads shelf := match shelf with | some p => ok p | none => none_
tsu function route (request : http.Request) -> memory | disk | drop | give (name : text, answer : http.Answer) | other :=
  let f (n : String) := ((request.fields.getD []).lookup n).getD ""
  match request.path with
  | "/memory" => memory
  | "/disk" => disk
  | "/drop" => drop
  | "/get" => give (f "id") (if f "how" == "shown" then .shown (f "name") (f "type") else if f "how" == "packs" then { http.Answer.download (f "name") "text/csv" with packs := true } else .download (f "name") (f "type"))
  | _ => other
tsu function told (form : http.Form) -> ok (answer : http.Answer) := ok (json.Value.answer (.object [("fields", .list (form.fields.map fun (k, v) => .list [k, v])),
  ("files", .list (form.files.map fun f => .object [("field", f.field), ("name", f.name), ("type", f.type), ("size", f.size), ("stored", f.stored), ("sum", hex.text (sha256.hash f.body))])),
  ("first", .option ((form.field "a").map .text)), ("named", .option ((form.file "f").map fun u => .text u.name))]))
tsu function wrong (status : nat) -> ok (answer : http.Answer) := ok (.text "wrong" status)
tsu function csv -> ok (answer : http.Answer) := ok { http.Answer.download "表.csv" "text/csv; charset=utf-8" with body := "a,b\\n".toUTF8 }
tsu function over_ (status : nat) -> ok (text : text) := ok s!"over {status}\\n"
namespace app
tsu part answerTo (conn : http.owing, request : http.Request) -> ok (conn : http.owing, answer : http.Answer) | file (conn : http.owing, path : place, answer : http.Answer) | over
  theShelf
    | none_ => wrong status=500; return ok
  route
    | other => csv; return ok
    | memory =>
      http.takeForm most=300000 seconds=2
        | over => over_; print; return over
      told
      return ok
    | disk =>
      http.storeForm most=30000000 seconds=2
        | over => over_; print; return over
        | failed => wrong status=507; return ok
      told
      return ok
    | drop =>
      http.storeForm most=300000 seconds=2
        | over => return over
        | failed => wrong status=507; return ok
      http.dropForm
      told
      return ok
    | give =>
      http.stored
        | bad => wrong status=400; return ok
      return file
tsu part client (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=5
      | over => return done
    answerTo
      | over => return done
      | file =>
        http.replyPlace seconds=5
          | over => return done
          | next => continue
          | missing => wrong status=404
    http.reply seconds=5
      | over => return done
end app
tsu use app as safeApp with http as https, connection as served
"""  + ("""tsu part guest (conn : connection, seat : door.seat) -> done
  app.client
  door.leave
  return done
""" if not TLS else """tsu part guest (conn : connection, seat : door.seat, identity : identity) -> done
  tlsServer.agree seconds=5
    | failed => door.leave; return done
  safeApp.client
  door.leave
  return done
""") + """tsu main (outside : outside)
  placeOf text="shelf"
    | bad => exit status=8
  remember
  net.listenOn port=%d
    | failed => exit status=1
""" % PORT + ("""  repeat
    door.next most=50
      | over | failed => exit status=1
    guest.spawn
""" if not TLS else """  loadFile name=".cert" data=certificate
    | missing | err => close it=socket; exit status=4
  loadFile name=".key" data=key
    | missing | err => close it=socket; exit status=4
  identityIn
    | bad => close it=socket; exit status=4
  repeat
    door.next most=50
      | over | failed => exit status=1
    guest.spawn
""")
def connect():
    s = socket.create_connection(("127.0.0.1", PORT)); s.settimeout(10); s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    return trust.wrap_socket(s, server_hostname="127.0.0.1") if TLS else s
def answer(s, head=False):
    """Status, headers, body, and whether the connection stays."""
    b = b""
    while b"\r\n\r\n" not in b:
        x = s.recv(65536)
        if not x: return 0, {}, b, False
        b += x
    h, b = b.split(b"\r\n\r\n", 1); l = h.decode("latin-1").split("\r\n"); h = {k.lower(): v for k, v in (x.split(": ", 1) for x in l[1:])}; n = 0 if head else int(h.get("content-length", 0))
    while len(b) < n:
        x = s.recv(65536)
        if not x: break
        b += x
    return int(l[0].split()[1]), h, b, h.get("connection") != "close"
def part(name, data, filename=None, type=None, raw=None):
    d = raw or f'form-data; name="{name}"' + (f'; filename="{filename}"' if filename is not None else "")
    return (f"Content-Disposition: {d}\r\n" + (f"Content-Type: {type}\r\n" if type else "") + "\r\n").encode() + data
def join(parts, b="xXx", end=b"\r\n"): return b"".join(b"--" + b.encode() + b"\r\n" + p + b"\r\n" for p in parts) + b"--" + b.encode() + b"--" + end
def ask(path, body, type="multipart/form-data; boundary=xXx", s=None, how=None, length=None):
    c = s or connect(); h = f"POST {path} HTTP/1.1\r\nHost: a\r\nContent-Type: {type}\r\n".encode()
    try:
        if how == "chunks":
            c.sendall(h + b"Transfer-Encoding: chunked\r\n\r\n"); i = 0
            while i < len(body): n = random.choice((1, 2, 3, 5, 100, 5000)); p = body[i:i + n]; i += n; c.sendall(b"%x\r\n" % len(p) + p + b"\r\n")
            c.sendall(b"0\r\n\r\n")
        elif how == "bytes":
            c.sendall(h + b"Content-Length: %d\r\n\r\n" % len(body))
            for x in body: c.sendall(bytes([x]))
        else: c.sendall(h + b"Content-Length: %d\r\n\r\n" % (length or len(body)) + body)
        a = answer(c)
    except (ConnectionError, ssl.SSLError) as e: a = (-1, {}, repr(e).encode(), False)
    if not s: c.close()
    return a
def get(id, head=False, **more):
    c = connect(); extra = more.pop("headers", ""); c.sendall(f"{'HEAD' if head else 'GET'} /get?id={quote(id)}&{'&'.join(f'{k}={quote(v)}' for k, v in more.items())} HTTP/1.1\r\nHost: a\r\n{extra}\r\n".encode()); a = answer(c, head); c.close(); return a
def there(): return sorted(os.listdir(d + "/shelf"))
def clear(): [os.remove(f"{d}/shelf/{n}") for n in there()]
def empty(what): 
    for _ in range(100):
        if not there(): break
        time.sleep(.02)
    check("  nothing is left: " + what, there() == [], there()); clear()
sha = lambda b: hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as d:
    os.mkdir(d + "/shelf"); os.umask(0o022)
    if TLS: subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=a", "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", d + "/.key", "-out", d + "/.cert"], check=True, capture_output=True); os.chmod(d + "/.key", 0o600); trust = ssl.create_default_context(cafile=d + "/.cert")
    ok, out = build.build(d, "app", PROGRAM, HEAD); check("it is built", ok, [l for l in out.splitlines() if "error" in l] or out[-900:])
    if not ok: sys.exit(1)
    p = subprocess.Popen([d + "/app"], cwd=d, stderr=open(d + "/err", "w"))
    try:
        for _ in range(200):
            if socket.socket().connect_ex(("127.0.0.1", PORT)) == 0: break
            time.sleep(.02)
        ask("/memory", join([])); time.sleep(.2); opened = len(os.listdir(f"/proc/{p.pid}/fd"))
        # The same through both ways, and however the pieces fall.
        nasty = b"\r\n--xX\r\n--xXy\r\n-\r\r\n--\r\n\r\n--xXx"[:-9] + b"\r\n--xX" + bytes(range(256)) + b"\r"; big = os.urandom(200000)
        def same(what, body, fields, files, type="multipart/form-data; boundary=xXx", ways=("memory", "disk"), hows=(None, "chunks")):
            for w in ways:
                for how in hows:
                    s, h, b, stays = ask("/" + w, body, type, how=how); j = json.loads(b) if s == 200 else {}
                    got = [(f["field"], f["name"], f["type"]) for f in j.get("files", [])]; full = [f[3] for f in files]
                    if w == "memory": good = [f["sum"] for f in j.get("files", [])] == [sha(x) for x in full]
                    else: good = all(re.fullmatch("[0-9a-f]{32}", f["stored"]) for f in j.get("files", [])) and [open(f"{d}/shelf/{f['stored']}", "rb").read() for f in j.get("files", [])] == full and len(there()) == len(full) and all(os.stat(f"{d}/shelf/{n}").st_mode & 0o777 == 0o600 for n in there())
                    check(f"{what}, {w} {how or ''}", s == 200 and stays and j["fields"] == [list(f) for f in fields] and got == [f[:3] for f in files] and good and [f["size"] for f in j["files"]] == [len(x) for x in full], (s, b[:600], there())); clear()
        T = "application/octet-stream"
        same("fields and files", join([part("a", "é 1".encode()), part("f", nasty, "山田.bin", "image/png"), part("a", b""), part("g", b"", "e.txt", "text/plain"), part("f", b"two", "b")]), [("a", "é 1"), ("a", "")], [("f", "山田.bin", "image/png", nasty), ("g", "e.txt", "text/plain", b""), ("f", "b", T, b"two")], hows=(None, "chunks", "bytes"))
        same("a large one", join([part("f", big, "x")]), [], [("f", "x", T, big)]); more = os.urandom(20000000); same("a larger one", join([part("f", more, "x")]), [], [("f", "x", T, more)], ways=("disk",), hows=(None,))
        same("no file was chosen", join([part("a", b"1"), part("f", b"", "", T)]), [("a", "1")], []); same("nothing in it", join([]), [], []); same("a plain form", b"a=1&b=%C3%A9+", [("a", "1"), ("b", "é ")], [], type="application/x-www-form-urlencoded; charset=UTF-8")
        same("something before and behind", b"hello\r\n" + join([part("a", b"1")], end=b"\r\nbye\r\n"), [("a", "1")], []); same("a boundary in quotation marks", join([part("a", b"1")], "a b;c"), [("a", "1")], [], type='Multipart/Form-Data; charset=x; Boundary="a b;c"'); same("blanks behind the boundary", join([part("a", b"1")]).replace(b"--xXx\r\n", b"--xXx \t\r\n"), [("a", "1")], []); same("the end of the line is missing", join([part("a", b"1")], end=b""), [("a", "1")], [])
        for sent, name in [("C:\\dir\\a.txt", "a.txt"), ("../../etc/passwd", "passwd"), ("..", "file"), ("a/", "file"), ("%22q%22.txt", '"q".txt'), ('a\\"b;c', 'a"b;c'), ("a%0D%0AX: y", "aX: y"), ("a\u202egpj.exe", "agpj.exe"), ("x" * 500, "x" * 200), ("a%41", "a%41"), (" ", "file"), ("a=b; name=c", "a=b; name=c")]: same(f"the name {sent[:20]!r}", join([part("f", b"1", sent)]), [], [("f", name, T, b"1")], ways=("memory",), hows=(None,))
        same("a name that ends in \\", join([part("f", b"1", "a\\b\\")]), [], [("f", "file", T, b"1")], ways=("memory",), hows=(None,)); same("a name without quotation marks", join([part("", b"1", raw="form-data; name=f; filename=a.txt")]), [], [("f", "a.txt", T, b"1")], hows=(None,))
        s = connect(); r = [ask(w, join([part("a", b"1")]), s=s)[0] for w in ("/memory", "/disk") * 3]; check("many over one connection", r == [200] * 6, r); s.close()

        # What makes no sense, or is too much.
        def no(what, body, status, ways=("memory", "disk"), **how):
            for w in ways: a = ask("/" + w, body, **how); check(f"{status} for {what}, {w}", a[0] == status and not a[3], a); empty(what)
        f = part("f", b"x" * 100000, "x")
        for what, b in [("half a form", join([f, f])[:-150]), ("no end", join([f, f])[:-7]), ("nothing", b""), ("another boundary", join([f], "yYy")), ("a part without a name", join([f, part("", b"", raw="form-data")])), ("a part that is no field", join([f, part("", b"", raw='attachment; name="a"')])), ("a part without a head", join([f, b"\r\nx"])), ("a header that is none", join([f, b"x\r\n\r\n"])), ("a field that is no text", join([f, part("a", b"\xff")])), ("a name that is no text", join([f, b'Content-Disposition: form-data; name="\xff"\r\n\r\n'])), ("a long head", join([f, b"A: " + b"x" * 20000 + b"\r\n" + part("a", b"")])), ("lines without CR", join([f, part("a", b"")]).replace(b"\r\n", b"\n")), ("something behind the boundary", join([f, f]).replace(b"--xXx\r\n", b"--xXxy\r\n"))]: no(what, b, 400)
        no("too many parts", join([f] + [part("a", b"")] * 1001), 413); no("as many as there may be", b"", 415, type="text/plain"); no("no boundary", b"", 415, type="multipart/form-data"); no("a long boundary", b"", 415, type="multipart/form-data; boundary=" + "x" * 71)
        check("1000 parts are fine", ask("/disk", join([part("a", b"")] * 1000))[0] == 200); no("fields that are long together", join([f] + [part("a", b"x" * 300000)] * 4), 413, ways=("disk",)); no("too much", join([part("f", b"x" * 300001, "x")]), 413, ways=("memory",)); no("too much for the disk", join([f]), 413, ways=("disk",), length=30000001)
        big_ = join([part("f", b"x" * 30000001, "x")])
        def flood():
            c = connect()
            try:
                c.sendall(b"POST /disk HTTP/1.1\r\nHost: a\r\nContent-Type: multipart/form-data; boundary=xXx\r\nTransfer-Encoding: chunked\r\n\r\n" + b"%x\r\n" % len(big_)); c.sendall(big_ + b"\r\n0\r\n\r\n")
            except (ConnectionError, ssl.SSLError): pass
            try: r = answer(c)[0]
            except (ConnectionError, ssl.SSLError): r = "cut off"
            c.close(); return r
        r = flood(); check("too much in chunks", r in (413, "cut off"), r); empty("too much in chunks"); check("  and it was told why", open(d + "/err").read().endswith("over 413\n"), open(d + "/err").read()[-50:])
        for what, how, cut in (("the client goes", "close", 50000), ("the client goes between two files", "close", 100060), ("the client is slow", "wait", 50000)):
            c = connect(); c.sendall(b"POST /disk HTTP/1.1\r\nHost: a\r\nContent-Type: multipart/form-data; boundary=xXx\r\nContent-Length: 300000\r\n\r\n" + join([f, f])[:-cut]); time.sleep(.3); n = len(there()); t = time.time()
            if how == "close": c.close()
            else: a = answer(c); check("408 for a slow client", a[0] == 408 and time.time() - t < 3, a); c.close()
            check("  the files were there", n == (2 if cut == 50000 else 1), n); empty(what)
        s = ask("/drop", join([f, f])); check("a form that is not wanted", s[0] == 200 and len(json.loads(s[2])["files"]) == 2, s); empty("dropped")
        os.chmod(d + "/shelf", 0o500); a = ask("/disk", join([f])); os.chmod(d + "/shelf", 0o700); check("a directory that takes nothing: the program answers", os.getuid() == 0 or a[0] == 507, a)

        # Out again.
        id = json.loads(ask("/disk", join([part("f", more[:3000000], "x")]))[2])["files"][0]["stored"]; data = more[:3000000]; old = time.time() - 100; os.utime(f"{d}/shelf/{id}", (old, old))
        a = get(id, name='山 "田".pdf', type="application/pdf"); h = a[1]; check("a download", a[0] == 200 and a[2] == data and a[3] and h["content-type"] == "application/pdf" and h["content-disposition"] == "attachment; filename=\"_ ___.pdf\"; filename*=UTF-8''" + quote('山 "田".pdf', safe="") and h["x-content-type-options"] == "nosniff" and h["cache-control"] == "private, no-cache", h)
        a = get(id, name="a", type="x", headers="Range: bytes=2999990-\r\n"); check("the rest of one that was broken off", a[0] == 206 and a[2] == data[-10:] and a[1]["content-range"] == "bytes 2999990-2999999/3000000", a[:2]); tag = a[1]["etag"]
        a = get(id, name="a", type="x", headers=f"If-None-Match: {tag}\r\n"); check("304", a[0] == 304 and a[2] == b"", a); a = get(id, head=True, name="a", type="x"); check("HEAD", a[0] == 200 and a[1]["content-length"] == "3000000", a)
        a = get(id, name="a\r\nX-Evil: 1", type="x\r\nX-Evil: 1"); check("no header can be added", a[0] == 200 and "x-evil" not in a[1], a[1])
        for t, shown in [("image/png", "image/png"), ("IMAGE/JPEG; a=b", "image/jpeg"), ("application/pdf", "application/pdf"), ("text/plain", "text/plain; charset=utf-8"), ("text/html", None), ("image/svg+xml", None), ("application/xhtml+xml", None), ("", None), ("image/png, text/html", None)]: a = get(id, name="n", how="shown", type=t); check(f"{t or 'nothing'} is {'shown' if shown else 'saved'}", a[1]["content-disposition"].startswith("inline;" if shown else "attachment;") and a[1].get("content-type", "") == (shown or t) and a[1]["x-content-type-options"] == "nosniff", a[1])
        open(d + "/shelf/t", "w").write("a,b\n" * 9999); a = get("t", name="n", how="packs", headers="Accept-Encoding: gzip\r\n"); check("text can go out packed", a[1].get("content-encoding") == "gzip", a[1])
        os.mkdir(d + "/shelf/dir"); os.mkfifo(d + "/shelf/pipe"); os.symlink(d + "/app", d + "/shelf/link"); open(d + "/secret", "w").write("s")
        for n, want in (("nothing", 404), ("dir", 404), ("pipe", 404), ("link", 404), ("../secret", 400), ("..", 400), ("", 400), ("a\0b", 400)): a = get(n, name="n", type="x"); check(f"{want} for {n!r}", a[0] == want, a)
        c = connect(); c.sendall(b"GET /csv HTTP/1.1\r\nHost: a\r\n\r\n"); a = answer(c); check("something that was just made", a[2] == b"a,b\n" and a[1]["content-disposition"] == "attachment; filename=\"_.csv\"; filename*=UTF-8''%E8%A1%A8.csv", a); c.close()
        # Many at once, each with files of its own.
        [os.remove(f"{d}/shelf/{n}") for n in ("t", "pipe", "link", id)]; os.rmdir(d + "/shelf/dir"); l = [None] * 20
        def one(i): x = os.urandom(300000 + i); j = json.loads(ask("/disk", join([part("f", x, "x"), part("f", x[::-1], "y")]))[2]); l[i] = [open(f"{d}/shelf/{f['stored']}", "rb").read() for f in j["files"]] == [x, x[::-1]]
        ts = [threading.Thread(target=one, args=(i,)) for i in range(20)]; [t.start() for t in ts]; [t.join() for t in ts]; check("many at once", all(l) and len(there()) == 40, l)
        peak = int(re.search(r"VmHWM:\s+(\d+)", open(f"/proc/{p.pid}/status").read())[1]); time.sleep(.3); check("large ones are not in memory", peak < 150000, peak); check("nothing is left open", len(os.listdir(f"/proc/{p.pid}/fd")) <= opened, os.listdir(f"/proc/{p.pid}/fd")); check("it still runs", p.poll() is None)
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
