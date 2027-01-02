"""Tests programs/Memo/Main.lean like a browser would use it, and with what a browser would not send.
usage: MADE=DIRECTORY python3 -B tests/memo.py PORT [tls] [postgres] (see all.sh)
With `postgres` it is programs/Memo/Postgres.lean: `tests/postgres/memo.py` makes the server for it."""
import datetime, html, http.client, os, random, re, shutil, signal, socket, ssl, subprocess, sys, tempfile, threading, time
from urllib.parse import quote, urlencode
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv[2:]; TABLE = "postgres" in sys.argv[2:]; SCHEME = "https" if TLS else "http"
d = tempfile.mkdtemp()
bad = 0
def check(name, good, got=""):
    global bad
    bad += not good
    print("ok" if good else "FAIL", name, "" if good else repr(got)[:600], flush=True)
shutil.copy(os.environ["MADE"] + ("/memopostgres" if TABLE else "/memo"), d + "/memo")  # with this port
work = d + "/work"; os.mkdir(work)
if TLS:
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=memo", "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", d + "/key", "-out", d + "/cert"], check=True, capture_output=True)
    trust = ssl.create_default_context(cafile=d + "/cert")
def files(where):
    if TLS: shutil.copy(d + "/cert", where + "/.certificate.pem"); shutil.copy(d + "/key", where + "/.key.pem")
def connect():
    s = socket.create_connection(("127.0.0.1", PORT), timeout=30)
    return trust.wrap_socket(s, server_hostname="127.0.0.1", suppress_ragged_eofs=False) if TLS else s
def sql(text, where="postgres"):
    r = subprocess.run(["docker", "exec", "-i", os.environ["SERVER"], "psql", "-U", "postgres", "-d", where, "-qAt", "-v", "ON_ERROR_STOP=1"], input=text, capture_output=True, text=True)
    if r.returncode: raise RuntimeError(r.stderr)
    return r.stdout
databases = {}
def database(where):
    """Each directory has a database of its own."""
    if where not in databases: databases[where] = f"memo{os.environ['PREFIX']}{len(databases)}"; sql(f"create database {databases[where]}")
    return databases[where]
def env(where): return {**os.environ, "PGDATABASE": database(where)} if TABLE else None
def saved(where):
    """All that is kept: a line for each, first its number, and the text at the end."""
    if TABLE: return sql("select id, text from memo order by id", database(where)).replace("|", "\t")
    return open(where + "/.memos").read().split("\n", 1)[1]
def put(where, times, texts_):
    """Memos that are there before the program starts."""
    if not TABLE:
        with open(where + "/.memos", "w") as f: f.write(f"memos 1 {len(times) + 1}\n"); f.writelines(f"{i + 1}\t{t}\t{t}\t1\t-\t{x}\n" for i, (t, x) in enumerate(zip(times, texts_)))
        return
    start(where); stop(); sql("copy memo (made, changed, rev, trash, text, key) from stdin;\n" + "".join(f"{t}\t{t}\t1\tf\t{x}\t{x.lower()}\n" for t, x in zip(times, texts_)) + "\\.\n", database(where))
server = None
def start(where=None, wait=True):
    global server
    files(where or work)
    server = subprocess.Popen([d + "/memo"], cwd=where or work, env=env(where or work), stdout=subprocess.PIPE)
    if wait: server.stdout.readline()
def stop(sig=signal.SIGKILL): server.send_signal(sig); server.wait()
def ask(method, path, body=None, host=None, **headers):
    c = http.client.HTTPSConnection("127.0.0.1", PORT, timeout=10, context=trust) if TLS else http.client.HTTPConnection("127.0.0.1", PORT, timeout=10)
    h = {"Host": host or f"127.0.0.1:{PORT}", **{k.replace("_", "-"): v for k, v in headers.items()}}
    if isinstance(body, dict): body = urlencode(body).encode()
    c.request(method, path, body, h); a = c.getresponse(); data = a.read().decode(); c.close()
    return a.status, data, a.headers
def get(path): return ask("GET", path)
def post(path, **f): return ask("POST", path, f, Origin=f"{SCHEME}://127.0.0.1:{PORT}")
def texts(page): return [html.unescape(re.sub("<[^>]*>", "", t)) for t in re.findall(r'<div class="text">(.*?)</div><footer>', page, re.S)]
def ids(page): return [int(i) for i in re.findall(r'/edit\?id=(\d+)"', page)]
def raw(data, end=False):
    s = connect(); s.sendall(data)
    if end and TLS:
        try: s.unwrap()
        except ssl.SSLEOFError: return b""  # it closes at once
        return b"not closed"
    if end: s.shutdown(socket.SHUT_WR)
    out = b""
    try:
        while p := s.recv(65536): out += p
    except ConnectionResetError: pass
    s.close(); return out
def search(q): return texts(get("/?q=" + quote(q))[1])
try:
    start()
    s, page, h = get("/")
    check("the first page", s == 200 and "There are no memos" in page and h["Content-Type"] == "text/html; charset=utf-8", page)
    check("the style", get("/style.css")[0] == 200)
    s, _, h = post("/add", text="牛乳を買う #買い物\r\n2行目\\n\ttab  ")
    check("a new memo", s == 303 and h["Location"] == "/", (s, h.items()))
    check("shown as written", texts(get("/")[1]) == ["牛乳を買う #買い物\n2行目\\n\ttab"], get("/")[1])
    now = datetime.datetime.now(datetime.timezone.utc)
    check("with the time", any((now - datetime.timedelta(minutes=m)).strftime("%Y-%m-%d %H:%M") in get("/")[1] for m in (0, 1)))
    evil = """<script>alert(1)</script> "' onmouseover=x &lt; </div> #a"><b> https://example.com/a?b=1&c=<i>。"""
    post("/add", text=evil)
    page = get("/")[1]
    check("no tags of others", "<script" not in page and "<b>" not in page and "<i>" not in page and texts(page)[0] == evil, page)
    check("links", 'href="https://example.com/a?b=1&amp;c="' in page, page)
    page = get("/edit?id=2")[1]
    check("the same in the form", html.unescape(re.search(r"<textarea[^>]*>\n(.*?)</textarea>", page, re.S)[1]) == evil, page)
    check("tag link", '<a class="tag" href="/?q=%23%E8%B2%B7%E3%81%84%E7%89%A9">#買い物</a>' in get("/")[1])
    check("search", search("買い物") and len(search("牛乳 2行目")) == 1 and search("牛乳 ない") == [])
    post("/add", text="ＡＢＣ Hello　World")
    check("search wide and small letters", len(search("abc hello")) == 1 and len(search("ｈＥＬＬＯ　world")) == 1)
    check("the search box is safe", '"><script>' not in get("/?q=" + quote('"><script>'))[1])
    # changes
    s, _, h = post("/save", id=1, rev=1, text="卵"); check("change", s == 303 and texts(get("/")[1]).count("卵") == 1)
    s, page, _ = post("/save", id=1, rev=1, text="古い画面から")
    check("a change from an old page", s == 409 and "古い画面から" in page and texts(page) == ["卵"] and 'name="rev" value="2"' in page and texts(get("/")[1]).count("卵") == 1, page)
    s, _, h = post("/trash", id=1); check("to the trash", s == 303 and h["Location"] == "/?gone=1" and "卵" not in texts(get("/")[1]) and 'action="/restore"' in get("/?gone=1")[1])
    check("in the trash", texts(get("/trash")[1]) == ["卵"] and get("/edit?id=1")[0] == 404)
    post("/restore", id=1); check("back", "卵" in texts(get("/")[1]))
    post("/purge", id=1); check("only the trash can be purged", "卵" in texts(get("/")[1]))
    post("/trash", id=1); post("/purge", id=1); check("gone for ever", texts(get("/trash")[1]) == [] and post("/restore", id=1)[0] == 404)
    s, _, h = post("/add", text="  \n "); check("nothing written", s == 303 and len(ids(get("/")[1])) == 2)
    # others
    n = len(ids(get("/")[1]))
    check("another site", ask("POST", "/add", {"text": "x"}, Origin="http://evil.example")[0] == 403 and ask("POST", "/add", {"text": "x"}, Origin="null")[0] == 403 and ask("POST", "/add", {"text": "x"}, Sec_Fetch_Site="cross-site")[0] == 403)
    if TLS: check("the same site, but without TLS", ask("POST", "/add", {"text": "x"}, Origin=f"http://127.0.0.1:{PORT}")[0] == 403)
    check("another name for this computer", ask("GET", "/", host="evil.example")[0] == 403 and ask("POST", "/add", {"text": "x"}, host=f"evil.example:{PORT}")[0] == 403)
    check("nothing changed", len(ids(get("/")[1])) == n)
    check("a change needs POST", get("/trash?id=2")[0] == 200 and get("/purge?id=2")[0] == 404 and len(ids(get("/")[1])) == n)
    H = f"Host: 127.0.0.1:{PORT}\r\nConnection: close\r\n".encode()
    P = b"POST /add HTTP/1.1\r\n" + H
    for name, data, status in [
        ("broken chunks", P + b"Transfer-Encoding: chunked\r\n\r\n5\r\ntext=x\r\n0\r\n\r\n", b"400"),
        ("two lengths", P + b"Content-Length: 6\r\nContent-Length: 7\r\n\r\ntext=xy", b"400"),
        ("more than the length", P + b"Content-Length: 3\r\n\r\ntext=x", b"400"),
        ("an odd length", P + b"Content-Length: -1\r\n\r\n", b"400"),
        ("a huge length", P + b"Content-Length: 99999999999\r\n\r\n", b"413"),
        ("no UTF-8", P + b"Content-Length: 8\r\n\r\ntext=%ff", b"400"),
        ("half a %", P + b"Content-Length: 7\r\n\r\ntext=%f", b"400"),
        ("no host", b"GET / HTTP/1.1\r\n\r\n", b"400"),
        ("no host in HTTP/1.0", b"GET / HTTP/1.0\r\n\r\n", b"403"),
        ("two hosts", b"GET / HTTP/1.1\r\n" + H + b"Host: x\r\n\r\n", b"400"),
        ("noise", b"\x00\xff\xfe\r\n\r\n", b"400"),
        ("id too large", b"GET /edit?id=" + b"9" * 3000 + b" HTTP/1.1\r\n" + H + b"\r\n", b"404")]:
        got = raw(data); check("refuses: " + name, got[9:12] == status, got[:200])
    check("a body that ends early", raw(P + b"Content-Length: 10\r\n\r\ntext=", True) == b"")
    got = raw(P + b"Transfer-Encoding: chunked\r\n\r\n5\r\ntext=\r\n6\r\nchunks\r\n0\r\n\r\n"); check("a memo in chunks", got[9:12] == b"303" and texts(get("/")[1])[0] == "chunks", got)
    c = http.client.HTTPSConnection("127.0.0.1", PORT, timeout=10, context=trust) if TLS else http.client.HTTPConnection("127.0.0.1", PORT, timeout=10)
    ports, seen = set(), []
    for path in ("/", "/style.css", "/nothing", "/trash", "/"): c.request("GET", path, headers={"Host": f"127.0.0.1:{PORT}"}); a = c.getresponse(); a.read(); seen.append(a.status); ports.add(c.sock.getsockname())
    c.close(); check("a browser stays connected", seen == [200, 200, 404, 200, 200] and len(ports) == 1, (seen, ports))
    s = connect(); s.sendall(P + b"Content-Length: 11\r\nExpect: x\r\n\r\n"); time.sleep(.2)
    t = time.time(); get("/"); check("others need not wait for a slow body", time.time() - t < .2)
    for c in b"text=slowly": s.sendall(bytes([c])); time.sleep(.01)
    check("a slow body", s.recv(99).startswith(b"HTTP/1.1 303") and texts(get("/")[1])[0] == "slowly"); s.close()
    # large ones
    big = "あ<" * 80000
    s, _, _ = post("/add", text=big); check("a large memo", s == 303 and texts(get("/")[1])[0] == big, s)
    flat = "x" * 990000
    s, _, _ = post("/add", text=flat); check("the largest memo", s == 303 and texts(get("/")[1])[0] == flat, s)
    for kind, text in [("tags", "#a " * 100000), ("addresses", "http://a/ " * 30000), ("one long tag", "#" + "あ" * 80000)]:
        t = time.time(); post("/add", text=text.strip()); same = texts(get("/")[1])[0] == text.strip(); t = time.time() - t
        check(f"a large memo of {kind}", same and t < 6, (same, t)); i = ids(get("/")[1])[0]; post("/trash", id=i); post("/purge", id=i)
    check("too large", post("/add", text="y" * 1000001)[0] == 413)
    for i in ids(get("/")[1])[:2]: post("/trash", id=i); post("/purge", id=i)
    # again
    before = get("/")[1]; stop(); start(); check("the same after a new start", get("/")[1] == before)
    other = subprocess.run([d + "/memo"], cwd=work, env=env(work), capture_output=True, timeout=10)
    check("a second one says why it cannot start", other.returncode == 1 and " error memo.cannotStart " in other.stdout.decode() and "in use" in other.stdout.decode() and not other.stderr, other)
    # many at once, and the end comes at any moment: what was confirmed is there
    for turn in range(4):
        said, lock = [], threading.Lock()
        def write(k):
            for i in range(1000):
                t = f"t{turn}-{k}-{i}-e"
                try:
                    if post("/add", text=t)[0] == 303:
                        with lock: said.append(t)
                except (OSError, http.client.HTTPException): return
        ts = [threading.Thread(target=write, args=(k,)) for k in range(4)]
        for t in ts: t.start()
        time.sleep(.4 + random.random() / 3); stop()
        for t in ts: t.join()
        start(); file = saved(work); numbers = [l.split("\t")[0] for l in file.split("\n")[:-1] if "\t" in l]
        check(f"killed after {len(said)} memos: none is lost", said and all(t + "\n" in file for t in said) and len(set(numbers)) == len(numbers))
    page = get("/?q=-e")[1]; total = int(re.search(r"(\d+) found", page)[1])
    seen, skip = [], 0
    while got := ids(get(f"/?q=-e&skip={skip}")[1]): seen += got; skip += 50
    check("pages show each memo once", len(seen) == len(set(seen)) == total, (len(seen), total))
    # it cannot save
    before = saved(work)
    if TABLE: sql("alter table memo add constraint closed check (false) not valid", database(work))
    os.chmod(work, 0o500)
    s, page, _ = post("/add", text="大事な文章<"); os.chmod(work, 0o700); same = saved(work) == before
    if TABLE: sql("alter table memo drop constraint closed", database(work))
    check("if it cannot save, it says so and gives the text back", s == 500 and "大事な文章&lt;</textarea>" in page and search("大事な文章") == [] and same, (s, page))
    check("and goes on", post("/add", text="つぎ")[0] == 303 and search("つぎ") == ["つぎ"])
    stop()
    # a damaged file
    if TABLE:
        w = tempfile.mkdtemp(dir=d); sql("create table memo (x int); insert into memo values (1)", database(w))
        p = subprocess.run([d + "/memo"], cwd=w, env=env(w), capture_output=True, timeout=10); check("does not take the table of another", p.returncode == 1 and "42703" in p.stdout.decode() and sql("select x from memo", database(w)) == "1\n", p.stderr)
    good = b"" if TABLE else open(work + "/.memos", "rb").read()
    for name, data in [] if TABLE else [("cut off", good[:-5]), ("empty", b""), ("another file", b"hello\n"), ("no text", good + b"\xff\n")]:
        w = tempfile.mkdtemp(dir=d); open(w + "/.memos", "wb").write(data)
        p = subprocess.run([d + "/memo"], cwd=w, capture_output=True, timeout=10)
        check(f"does not write over a file that is {name}", p.returncode == 1 and "not a file of this program" in p.stdout.decode() and open(w + "/.memos", "rb").read() == data, p)
    # the same as a model in Python, with any characters
    w = tempfile.mkdtemp(dir=d); start(w); rnd = random.Random(5); model = {}; trash = {}; revs = {}; nxt = 1
    alphabet = "ab #\\nt\n\t<&\"'%+=;あ漢😀\u3000Ａ/:h"
    for i in range(250):
        text = "".join(rnd.choice(alphabet) for _ in range(rnd.randrange(1, 30))); clean = text.rstrip(" \t\n")
        what = rnd.randrange(6)
        if what < 3 or not model:
            post("/add", text=text)
            if clean: model[nxt] = clean; revs[nxt] = 1; nxt += 1
        elif what == 3:
            k = rnd.choice(list(model)); post("/save", id=k, rev=revs[k], text=text)
            if not clean: trash[k] = model.pop(k); revs[k] += 1
            elif clean != model[k]: model[k] = clean; revs[k] += 1
        elif what == 4: k = rnd.choice(list(model)); post("/trash", id=k); trash[k] = model.pop(k); revs[k] += 1
        elif trash: k = rnd.choice(list(trash)); post("/restore", id=k); model[k] = trash.pop(k); revs[k] += 1
        if i % 100 == 99: stop(); start(w)
    got, skip = [], 0
    while p := texts(get(f"/?skip={skip}")[1]): got += p; skip += 50
    check(f"{len(model)} memos like the model", sorted(got) == sorted(model.values()) and sorted(sum((texts(get(f"/trash?skip={i}")[1]) for i in range(0, len(trash) + 50, 50)), [])) == sorted(trash.values()))
    fold = lambda s: "".join(chr(ord(c) - 0xFEE0) if "！" <= c <= "～" else " " if c == "\u3000" else c for c in s).lower()
    wrong = []
    for q in ["a", "A", "あ", "ab", "< &", "\\n", "漢 a", "😀", "#", "%", "a b", "ａ"]:
        want = [t for t in model.values() if all(x in fold(t) for x in fold(q).split())]
        page = get("/?q=" + quote(q))[1]; n = int(re.search(r"(\d+) found", page)[1])
        if n != len(want): wrong.append((q, n, len(want)))
    check("searches like the model", not wrong, wrong)
    stop()
    if TLS:  # a new certificate, without a new start
        w = tempfile.mkdtemp(dir=d); start(w); old = open(d + "/cert").read(); mine = connect()
        def make(n): subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=" + n, "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", f"{d}/{n}.key", "-out", f"{d}/{n}.pem"], check=True, capture_output=True)
        def now(): return ssl.get_server_certificate(("127.0.0.1", PORT))
        def said(): return [server.stdout.readline().decode() for _ in range(1)][0]
        make("next"); check("the version of OpenSSL is said", "OpenSSL" in said()); check("the first certificate", now() == old)
        shutil.copy(d + "/next.pem", w + "/.certificate.pem"); line = said(); check("a new certificate with the old key: all stays", " tlsFiles.notRenewed " in line and now() == old, line)
        shutil.copy(d + "/next.key", w + "/.key.pem"); line = said(); check("with its key it is taken", " tlsFiles.renewed " in line and now() == open(d + "/next.pem").read(), line)
        try: mine.sendall(b"GET / HTTP/1.1\r\nHost: 127.0.0.1:%d\r\n\r\n" % PORT); answer = mine.recv(99)
        except OSError as e: answer = repr(e).encode()
        check("who was there before has the time that everybody has", b" 200 " in answer or answer == b"", answer)
        os.remove(w + "/.key.pem"); time.sleep(11); check("without files it goes on", now() == open(d + "/next.pem").read()); stop()
    # dates
    w = tempfile.mkdtemp(dir=d); moments = [0, 951782399, 951782400, 951868800, 1709164800, 1709251199, 1767193199, 1767193200, 4107542400] + [random.randrange(1 << 32) for _ in range(38)]
    put(w, moments, ["m"] * len(moments))
    start(w); got = re.findall("<time>(.*?)</time>", get("/")[1])
    want = [(datetime.datetime(1970, 1, 1) + datetime.timedelta(seconds=t)).strftime("%Y-%m-%d %H:%M") for t in sorted(moments, reverse=True)]
    check("dates like Python", got == want, list(zip(got, want))); stop()
    # speed with many
    w = tempfile.mkdtemp(dir=d); words = ["会議", "買い物", "idea", "本", "server", "東京", "明日"]
    many = [" ".join(random.choices(words, k=60)) for _ in range(10000)]; put(w, range(1, 10001), many)
    t = time.time(); start(w); get("/"); up = time.time() - t
    def ms(f, n=15):
        l = []
        for _ in range(n): t = time.time(); f(); l.append((time.time() - t) * 1000)
        return sorted(l)[n // 2]
    a, b, c = ms(lambda: get("/")), ms(lambda: get("/?q=" + quote("東京 server xyz"))), ms(lambda: post("/add", text="new"))
    print(f"10000 memos, {sum(len(x.encode()) for x in many) / 1e6:.1f} MB: start {up * 1000:.0f} ms, page {a:.0f} ms, search {b:.0f} ms, write {c:.0f} ms")
    check("fast enough", max(a, b, c) < 500)
    rss = int(re.search(r"VmRSS:\s*(\d+)", open(f"/proc/{server.pid}/status").read())[1]) // 1024; print("memory", rss, "MB")
finally:
    if server and server.poll() is None: stop()
    subprocess.run(["rm", "-r", d])
print("pass" if not bad else "FAIL")
sys.exit(bool(bad))
