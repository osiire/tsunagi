"""Tests programs/Calendar/Main.lean: what one browser writes, the others hear, and nobody writes over what they have not seen.
usage: MADE=DIRECTORY python3 -B tests/calendars.py PORT talk|keep [tls] [postgres] (see all.sh)
`talk` is about what is said, `keep` about what is kept, and about many at once. They can run at the same time, with ports of their own; `keep` takes PORT + 1 too.
With `postgres` it is programs/Calendar/Postgres.lean: `tests/postgres/calendars.py` makes the server for it."""
import collections, hashlib, http.client, json, os, random, re, shutil, signal, socket, ssl, subprocess, sys, tempfile, threading, time
from urllib.parse import quote, urlencode
PORT = int(sys.argv[1]); KEEP = sys.argv[2] == "keep"; TLS = "tls" in sys.argv[2:]; TABLE = "postgres" in sys.argv[2:]; HOST = f"127.0.0.1:{PORT}"
ELF = os.environ["MADE"] + ("/calendarpostgres" if TABLE else "/calendar")
d = tempfile.mkdtemp(); bad = 0; server = None; LOG = d + "/log"; keys = set(); answers = collections.Counter(); listened = 0; lock_ = threading.Lock()
def check(name, good, got=""):
    global bad
    bad += not good; print("ok" if good else "FAIL", name, "" if good else repr(got)[:600], flush=True)
if TLS:
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=calendar", "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", d + "/key", "-out", d + "/cert"], check=True, capture_output=True)
    trust = ssl.create_default_context(cafile=d + "/cert")
def folder():
    w = tempfile.mkdtemp(dir=d)
    if TLS: shutil.copy(d + "/cert", w + "/.certificate.pem"); shutil.copy(d + "/key", w + "/.key.pem")
    return w
work = folder()
def start(where=None):
    global server
    with open(LOG, "ab") as o: before = o.tell(); server = subprocess.Popen([ELF, HOST], cwd=where or work, stdout=o)
    while b"://" not in (out := open(LOG, "rb").read()[before:]):
        if server.poll() is not None: raise RuntimeError(out)
        time.sleep(.01)
    for _ in range(100):
        if socket.socket().connect_ex(("127.0.0.1", PORT)) == 0: return out.decode()
        time.sleep(.02)
def stop(sig=signal.SIGKILL): server.send_signal(sig); return server.wait(10)
def client(timeout=15): return http.client.HTTPSConnection("127.0.0.1", PORT, timeout=timeout, context=trust) if TLS else http.client.HTTPConnection("127.0.0.1", PORT, timeout=timeout)
def ask(method, path, fields=None, c=None, **headers):
    own = c is None; c = c or client()
    c.request(method, path, urlencode(fields).encode() if isinstance(fields, dict) else fields, {k.replace("_", "-"): v for k, v in headers.items()}); a = c.getresponse(); b = a.read()
    if own: c.close()
    with lock_: answers[a.status] += 1
    return a.status, (json.loads(b) if a.headers["Content-Type"] == "application/json" else b.decode()), a.headers
def new(name="家族"): k = ask("POST", "/new", {"name": name})[1]["key"]; keys.add(k); return k
def sign(key): return hashlib.sha256(key.encode()).hexdigest()[:8]
def logged(): return open(LOG, encoding="utf-8").read()
def says(*words):
    """Whether a line has all of these. It is written by another thread, so it may come after the answer."""
    end = time.time() + 5
    while not (good := any(all(w in l for w in words) for l in logged().splitlines())) and time.time() < end: time.sleep(.02)
    return good
def event(id, rev=0, **more): return {"id": id, "rev": rev, "title": "歯医者", "start": "2026-12-28T10:00", "stop": "2026-12-28T11:00", "repeats": "", "till": "", "color": 1, "note": "", "author": "あき", **more}
def put(key, e, c=None): return ask("POST", f"/c/{key}/put", e, c)[:2]
def remove(key, id, rev): return ask("POST", f"/c/{key}/remove", {"id": id, "rev": rev, "author": "Ken"})[:2]
class Listener:
    """A browser that listens: what an EventSource would hand over."""
    def __init__(self, key, name="", seen=None):
        global listened
        with lock_: listened += 1
        self.c = client(); self.c.request("GET", f"/c/{key}/events?name={quote(name)}", headers={"Last-Event-ID": str(seen)} if seen is not None else {}); self.a = self.c.getresponse(); self.status = self.a.status; self.id = seen
    def next(self, *kinds):
        """The next event, of these kinds if there are any."""
        while True:
            f = {}
            while (l := self.a.readline().decode()) != "\n":
                if not l: raise EOFError
                k, v = l.rstrip("\n").split(":", 1); f[k] = v.strip()
            if "id" in f: self.id = int(f["id"])
            if "data" in f and (not kinds or f["event"] in kinds): return f["event"], json.loads(f["data"])
    def close(self): self.a.close(); self.c.close()
def whole(key): l = Listener(key); _, x = l.next("all"); l.close(); return {e["id"]: e for e in x["events"]}
def held():
    """The connections that the program still has. `harden` keeps us from looking into /proc."""
    return len([l for l in subprocess.run(["ss", "-Htn", f"sport = :{PORT}"], capture_output=True, text=True).stdout.splitlines() if l.startswith(("ESTAB", "CLOSE-WAIT"))])
try:
    # With `debug`, `postgres` logs what is saved, which is just what must not be in this log.
    if not KEEP: open(work + "/.log.conf", "w").write("format = json\nlevel = debug\nlevel postgres = info\n")
    said = start(); check("says where it is", f"{'https' if TLS else 'http'}://{HOST}/" in said, said)
    if not KEEP:
        # pages
        for p, t in (("/", "text/html"), ("/app.js", "text/javascript"), ("/style.css", "text/css"), ("/c/abc", "text/html")):
            s, b, h = ask("GET", p); again = ask("GET", p, If_None_Match=h["ETag"])
            check("page " + p, s == 200 and h["Content-Type"].startswith(t) and "script-src 'self'" in h["Content-Security-Policy"] and again[0] == 304, (s, h.items()))
        key = new(); check("a key that nobody can guess", re.fullmatch("[0-9a-f]{32}", key) and new() != key, key)
        # one writes, the others hear
        a, b = Listener(key, "あき"), Listener(key, "Ken"); first = a.next("all")[1]; b.next("all")
        check("a new calendar is empty", first == {"name": "家族", "events": []}, first)
        while (p := a.next("people")[1]) != ["あき", "Ken"]: pass
        check("who is here", True); evil = "</script>\"'\\\u2028 <b>\tx"; note = "一行目\r\n二行目 \"\\\n\nid: 9\ndata: x"
        t = time.time(); s, x = put(key, event("eventone1", title=evil, note=note)); kind, y = b.next("put"); t = time.time() - t
        check("the other one hears it", s == 200 and kind == "put" and y == x["event"] and t < 1, (s, x, y, t)); print(f"heard after {t * 1000:.1f} ms")
        check("as it was written", y["title"] == evil.replace("\t", " ") and y["note"] == note.replace("\r\n", "\n") and y["author"] == "あき" and y["rev"] == 2, y)
        check("again, since the answer got lost: it is there once", put(key, event("eventone1", title=evil, note=note)) == (200, x) and len(whole(key)) == 1)
        # two at the same event
        s, x = put(key, event("eventone1", rev=2, title="Ken's")); check("change", s == 200 and x["event"]["rev"] == 3, x)
        s, y = put(key, event("eventone1", rev=2, title="あきの")); check("from an old page: nothing is written over", s == 409 and y == x and whole(key)["eventone1"]["title"] == "Ken's", (s, y))
        check("to take away what has changed", remove(key, "eventone1", 2) == (409, x)); check("a new one with an old name", put(key, event("eventone1", title="z"))[0] == 409)
        check("to take away", remove(key, "eventone1", 3)[0] == 200 and whole(key) == {}); check("twice", remove(key, "eventone1", 3)[0] == 200)
        check("a change to what is gone", put(key, event("eventone1", rev=3)) == (409, {"event": None}))
        got = [b.next("put", "remove") for _ in range(2)]; check("the others hear that too", [g[0] for g in got] == ["put", "remove"] and got[1][1] == {"rev": 4, "id": "eventone1", "author": "Ken"}, got)
        check("another name", ask("POST", f"/c/{key}/name", {"name": "山田 家", "author": "x"})[0] == 200 and b.next("name")[1]["name"] == "山田 家")
        # who was cut off
        seen = b.id; b.close(); put(key, event("eventtwo2")); put(key, event("eventthree3")); c = Listener(key, seen=seen); got = [c.next("put", "all") for _ in range(2)]
        check("who comes again hears what was missed", [g[1].get("id") for g in got] == ["eventtwo2", "eventthree3"], got); c.close()
        for i in (0, 99999, seen - 4 if TABLE else 99998): c = Listener(key, seen=i); check(f"who says {i} hears what is new, or everything", c.next("all", "name", "put")[0] in ("all", "name", "put")); c.close()
        other = new("other"); put(other, event("eventfour4")); put(key, event("eventfive5")); check("another calendar hears nothing of it", [a.next("put")[1]["id"] for _ in range(5)][-1] == "eventfive5" and list(whole(other)) == ["eventfour4"])
        c = Listener(key, "Eve"); c.next("people"); t = time.time(); end = t + 9; a.close()
        while (p := c.next("people")[1]) != ["Eve"] and time.time() < end: pass
        t = time.time() - t; check("who has gone is seen to be gone at once", p == ["Eve"] and t < .5, (p, t)); c.close()
        # what makes no sense
        for name, more in [("no title", {"title": " "}), ("a long title", {"title": "x" * 201}), ("a long note", {"note": "x" * 4001}), ("30 February", {"start": "2026-02-30", "stop": "2026-03-01"}), ("29 February 2100", {"start": "2100-02-29", "stop": "2100-03-01"}), ("24:00", {"stop": "2026-12-28T24:00"}), ("the end before the start", {"stop": "2026-12-28T09:59"}), ("a day and a time", {"stop": "2026-12-29"}),
            ("another repeat", {"repeats": "hourly"}), ("the last day first", {"repeats": "daily", "till": "2026-12-27"}), ("a last day alone", {"till": "2026-12-30"}), ("color 8", {"color": 8}), ("no color", {"color": ""}), ("an odd id", {"id": "a/b/c/d/e/f"}), ("a short id", {"id": "a"}), ("rev", {"rev": "-1"}), ("a long name", {"author": "x" * 41})]:
            s = put(key, {**event("eventbad0"), **more})[0]; check("refuses: " + name, s == 400, s)
        check("no UTF-8", put(key, b"id=%ff")[0] == 400 and put(key, b"\xff")[0] == 400); check("too much", put(key, b"x" * 70000)[0] == 413)
        check("nothing of it is there", "eventbad0" not in whole(key))
        check("29 February 2028", put(other, event("eventleap1", start="2028-02-29", stop="2028-02-29", title="う" * 200, note="漢" * 4000))[0] == 200)
        # who does not know the key
        wrong = "0" * 32; check("without the key: nothing", [ask("GET", f"/c/{k}/{p}")[0] for k in (wrong, "x", "%27") for p in ("events", "calendar.ics")] == [404] * 6 and put(wrong, event("eventone1"))[0] == 404 and remove(wrong, "eventone1", 1)[0] == 404)
        check("another site", ask("POST", "/new", {"name": "x"}, Origin="http://evil.example")[0] == 403 and ask("POST", "/new", {"name": "x"}, Origin="null")[0] == 403 and ask("POST", "/new", {"name": "x"}, Origin=f"http://{HOST}")[0] == 200)
        check("another computer of the same domain", ask("POST", "/new", {"name": "x"}, Sec_Fetch_Site="same-site", Origin=f"http://{HOST}")[0] == 403)
        check("a change needs POST", ask("GET", f"/c/{key}/put")[0] == 404 and ask("GET", "/new")[0] == 404 and ask("POST", "/new", {"name": ""})[0] == 400)
        # iCalendar
        k = new("a,b;c"); put(k, event("eventday1", title="旅行, 遠い;所\\" + "長" * 60, start="2026-12-30", stop="2026-12-31", note="x\ny")); put(k, event("eventweek1", repeats="weekly", till="2027-01-31"))
        s, b, h = ask("GET", f"/c/{k}/calendar.ics"); long = b.replace("\r\n ", "")
        check("iCalendar", s == 200 and h["Content-Type"].startswith("text/calendar") and all(len(l.encode()) <= 75 for l in b.split("\r\n")) and "\n" not in b.replace("\r\n", "") and "SUMMARY:旅行\\, 遠い\\;所\\\\" + "長" * 60 + "\r\n" in long and "DTEND;VALUE=DATE:20270101\r\n" in long and "DESCRIPTION:x\\ny\r\n" in long and "DTSTART:20261228T100000\r\n" in long and "RRULE:FREQ=WEEKLY;UNTIL=20270131T235959\r\n" in long, b)
        check("wrong words", subprocess.run([ELF, "here"], cwd=work, capture_output=True, timeout=10).returncode == 2)
        # the log
        for data, status in ((b"nonsense\r\n\r\n", 400), (b"GET /c/" + key.encode() + b" HTTP/1.1\r\nHost: x\r\nA: " + b"b" * 70000 + b"\r\n\r\n", 431)):
            c = client(); c.connect(); c.sock.sendall(data); check(f"refused by http: {status}", c.sock.recv(99).startswith(b"HTTP/1.1 %d " % status)); c.close()
        time.sleep(.3); check("Ctrl-C ends it", stop(signal.SIGINT) == 0); text = logged(); l = [json.loads(x) for x in text.splitlines()]
        of = lambda name, **more: [x for x in l if x["name"] == name and all(x[k] == v for k, v in more.items())]
        said = collections.Counter(x["status"] for x in of("httpLog.answered") if x["what"] != "events" or x["status"] != 200)
        check("each request is in the log once, with what the client got", said == answers, (said, answers))
        check("and what was no request", sorted(x["status"] for x in of("httpLog.refused")) == [400, 431] and all(re.fullmatch(r"127\.0\.0\.1:\d+", x["client"]) for x in of("httpLog.refused")), of("httpLog.refused"))
        check("each who listened too, and who went", len([x for x in of("httpLog.answered", what="events", status=200) if x["milliseconds"] < 60000 and x["bytes"] > 100 and not x["whole"]]) == listened and len(of("httpLog.asked")) == len(of("httpLog.answered")) + len(of("httpLog.gone")), (len(of("httpLog.asked")), len(of("httpLog.answered")), len(of("httpLog.gone")), listened))
        check("no path is in the log, and no key", not [x for x in l if "path" in x] and key not in text and k not in text)
        check("by its sign, one finds what belongs to a calendar", of("httpLog.answered", what="put", calendar=sign(key), status=409, method="POST") and of("httpLog.answered", what="calendar.ics", calendar=sign(k), status=200) and not of("httpLog.answered", what="new", calendar=sign(key)), l[5:8])
        check("where it is and that it was stopped", of("calendar.started", at_=("https" if TLS else "http") + f"://{HOST}/") and of("calendar.stops") and all(re.fullmatch(r"127\.0\.0\.1:\d+", x["client"]) for x in of("httpLog.answered")) and all(0 <= x["milliseconds"] < 20000 for x in of("httpLog.answered")))
        check("nothing went wrong", not [x for x in l if x["level"] == "error"], [x for x in l if x["level"] == "error"][:3])
    else:
        key = new()
        for id in ("eventtwo2", "eventthree3", "eventfive5"): put(key, event(id))
        # many at once at the same few events, each as a browser does it. All listeners must end with the same, and it must be what is kept
        k = new("race"); listeners = [Listener(k) for _ in range(5)]; done = []; lock = threading.Lock(); wrong = []
        def write(n):
            c = client(); r = random.Random(n); mine = {}
            for i in range(60):
                id = f"race0000{r.randrange(4)}"; e = event(id, mine.get(id, 0), title=f"{n}-{i}"); s, x = put(k, e, c); now = x["event"]
                if s == 200:
                    with lock: done.append((now["rev"], id, f"{n}-{i}"))
                    if now["title"] != f"{n}-{i}" or now["rev"] <= e["rev"]: wrong.append((e, now))
                elif s != 409: wrong.append((s, x))
                mine[id] = now["rev"] if now else 0
        ts = [threading.Thread(target=write, args=(n,)) for n in range(8)]; t = time.time()
        for x in ts: x.start()
        for x in ts: x.join()
        t = time.time() - t; done.sort(); revs = [r for r, _, _ in done]; print(f"{len(done)} changes and {480 - len(done)} conflicts in {t:.2f} s")
        check("every change has a number of its own, and none is missing", not wrong and len(done) >= 60 and revs == list(range(2, len(done) + 2)), (wrong[:3], revs[:9]))
        want = {i: (r, t) for r, i, t in done}; ends = []
        for l in listeners:
            have, order = {}, []
            while l.id != revs[-1] or not order:
                kind, x = l.next("all", "put")
                for e in x["events"] if kind == "all" else [x]: have[e["id"]] = (e["rev"], e["title"])
                order.append(l.id)
            ends.append(have == want and order == sorted(order)); l.close()
        check("all who listen end with the same, in order", all(ends), ends); check("which is what is kept", {i: (e["rev"], e["title"]) for i, e in whole(k).items()} == want)
        # the end comes at any moment
        for turn in range(4):
            k = new("kill")
            said, lock = [], threading.Lock()
            def fill(n):
                c = client()
                try:
                    for i in range(100000):
                        id = f"kill{turn}x{n}x{i:05}"
                        if put(k, event(id), c)[0] == 200:
                            with lock: said.append(id)
                except (OSError, http.client.HTTPException, ValueError, TypeError): pass
            l = Listener(k); l.next("all"); heard = []
            def hear():
                try:
                    while True: heard.append(l.next("put")[1]["id"])
                except (OSError, EOFError, ValueError, AttributeError, http.client.HTTPException): pass
            ts = [threading.Thread(target=fill, args=(n,)) for n in range(4)] + [threading.Thread(target=hear)]
            for x in ts: x.start()
            time.sleep(.3 + random.random() / 3); stop()
            for x in ts: x.join()
            start(); now = whole(k); check(f"killed after {len(said)} events: none is lost, and nobody has heard of one that is not there", said and set(said) <= set(now) and set(heard) <= set(now), (len(said), len(heard), len(now)))
        before = whole(key); stop(signal.SIGTERM); start(); check("the same after a new start", whole(key) == before and len(before) == 3, before)
        # who stays through a new start
        l = Listener(key); l.next("all"); seen = l.id; stop(); start(); l = Listener(key, seen=seen); e = event("eventsix6"); put(key, e); check("who was up to date hears only what is new", l.next("all", "put")[1].get("id") == "eventsix6"); l.close()
        # many who listen
        k = new("many"); ls = [Listener(k) for _ in range(300)]
        for l in ls: l.next("all")
        t = time.time(); put(k, event("eventmany1")); ok = all(l.next("put")[1]["id"] == "eventmany1" for l in ls); t = time.time() - t; print(f"300 who listen: all have heard it after {t * 1000:.0f} ms"); check("300 who listen", ok and t < 3, t)
        for l in ls: l.close()
        end = time.time() + 2
        while held() and time.time() < end: time.sleep(.2)
        check("all that was open is closed", held() == 0, held())
        if not TABLE:
            r = subprocess.run([ELF, f"127.0.0.1:{PORT + 1}"], cwd=work, capture_output=True, timeout=10); check("a second one in the same directory", r.returncode == 1 and b"another one runs" in r.stdout, r.stdout)
            # the file is written anew while all goes on
            k = new("large"); n = "漢" * 4000; c = client(); rev = 0; sizes = []; slow = 0
            for i in range(400):
                t = time.time(); s, x = put(k, event("eventlarge" + str(i % 3), rev=0 if i < 3 else revs[i % 3], note=n, title=str(i)), c); slow = max(slow, time.time() - t)
                if i < 3: revs = revs if i else [0, 0, 0]
                revs[i % 3] = x["event"]["rev"]; sizes.append(os.path.getsize(work + "/.calendars"))
            for i in range(400, 800):  # Another thread makes the new file, and is asked for it after three seconds.
                time.sleep(.012); put(k, event(f"eventsmall{i}"), c); s, x = put(k, event("eventlarge" + str(i % 3), rev=revs[i % 3], note=n, title=str(i)), c); revs[i % 3] = x["event"]["rev"]; sizes.append(os.path.getsize(work + "/.calendars"))
            check("the file is written anew", any(b < a for a, b in zip(sizes, sizes[1:])), (max(sizes), sizes[-1])); print(f"the longest wait was {slow * 1000:.0f} ms")
            before = whole(k), whole(key); stop(); start(); check("and nothing is lost by that", (whole(k), whole(key)) == before and len(before[0]) == 403 and before[0]["eventlarge0"]["title"] == "798", (len(before[0]), len(whole(k))))
            # it cannot save
            os.chmod(work + "/.calendars", 0o400); s, x = put(key, event("eventseven")); os.chmod(work + "/.calendars", 0o600); check("if it cannot save, it says so", s == 503 and "could not be saved" in x and "eventseven" not in whole(key), (s, x)); check("and the log says why", says(" error desk.notSaved ", "why="), logged()[-500:]); check("and goes on", put(key, event("eventseven"))[0] == 200)
            stop(); good = open(work + "/.calendars", "rb").read()
            for name, data in (("half a record", good + good[27:60]), ("noise", good + os.urandom(50))):
                w = folder(); open(w + "/.calendars", "wb").write(data); start(w); have = whole(key); put(key, event("eventafter")); stop(); start(w)
                check(f"{name} at the end", len(have) == 5 and "eventafter" in whole(key) and open(w + "/.calendars.cut", "rb").read() == data[len(good):], have); check("and the log says so", says(" warn  desk.cutOff ", f"bytes={len(data) - len(good)}")); stop()
            for name, data in (("empty", b""), ("another file", b"hello\n")):
                w = folder(); open(w + "/.calendars", "wb").write(data); r = subprocess.run([ELF, HOST], cwd=w, capture_output=True, timeout=10); check(f"does not write over a file that is {name}", r.returncode == 1 and open(w + "/.calendars", "rb").read() == data and b" error calendar.cannotStart " in r.stdout, r.stdout)
    # Whoever has an address can change the calendar. So this is about all lines of all that was done above.
    text = logged(); check(f"no address, no name and nothing that somebody wrote is in the log, in {text.count(chr(10))} lines", len(keys) > 3 and not [x for x in [*keys, "家族", "歯医者", "あき", "Ken", "evil.example", "race0", "eventone", "/c/"] if x in text], [x for x in keys if x in text][:3])
finally:
    if server and server.poll() is None: stop()
    shutil.rmtree(d)
print("pass" if not bad else "FAIL"); sys.exit(bool(bad))
