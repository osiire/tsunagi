#!/usr/bin/env python3
"""calendars.py PORT: programs/Calendar/Postgres.lean with a real PostgreSQL in Docker, which must have `postgres:18` already. All that
`tests/calendars.py` asks, and what only a database can do to it. Not part of `tests/all.sh`. PORT and the next eight must be free: 7 and 8 are two programs with the same tables, and the program must be built."""
import concurrent.futures, http.client, json, os, socket, subprocess, sys, tempfile, threading, time
from urllib.parse import urlencode
ROOT = os.path.dirname(os.path.abspath(__file__)) + "/../.."; MADE = os.environ.get("MADE", ROOT + "/programs/.lake/build/" + ("boost" if os.environ.get("BOOST") else "bin")); PORT = int(sys.argv[1]); NAME = f"tsunagi-calendars-{os.getpid()}"; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def docker(*l): return subprocess.run(["docker", *l], capture_output=True, text=True)
def sql(text, where="postgres"): return docker("exec", NAME, "psql", "-U", "postgres", "-d", where, "-Atc", text).stdout.strip()
def env(where): return {**os.environ, "MADE": MADE, "CALENDAR_DATABASE_PLACE": f"127.0.0.1:{PORT}", "CALENDAR_DATABASE_USER": "postgres", "CALENDAR_DATABASE_NAME": where, "CALENDAR_DATABASE_PASSWORD": "secret"}
def wait():
    for _ in range(300):
        if docker("exec", NAME, "pg_isready", "-q", "-h", "127.0.0.1").returncode == 0: return True
        time.sleep(.1)
def ask(path, body, port=PORT + 7): c = http.client.HTTPConnection("127.0.0.1", port, timeout=40); c.request("POST", path, urlencode(body).encode()); a = c.getresponse(); b = a.read().decode(); c.close(); return a.status, b
def event(id, rev=0): return {"id": id, "rev": rev, "title": id, "start": "2026-12-28", "stop": "2026-12-28", "repeats": "", "till": "", "color": 1, "note": "", "author": "x"}
def hear(key, into, port=PORT + 7):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=60); c.request("GET", f"/c/{key}/events"); a = c.getresponse(); kind = ""
    try:
        while l := a.readline().decode():
            if l.startswith("event: "): kind = l[7:-1]
            elif l.startswith("data: ") and kind in ("all", "put"): x = json.loads(l[6:]); into.append([e["id"] for e in x["events"]] if kind == "all" else [x["id"]])
    except (OSError, ValueError): pass
def says(file, words, seconds=10):
    end = time.time() + seconds
    while words not in open(file).read():
        if time.time() > end: return False
        time.sleep(.02)
    return True
slow = [0]
def between():
    """A way to the database on which the end of a transaction can be made to take longer. Gives its port."""
    l = socket.create_server(("127.0.0.1", 0))
    def carry(a, b, back):
        try:
            while x := a.recv(65536):
                if back and slow[0] and b"COMMIT\0" in x: time.sleep(slow[0])
                b.sendall(x)
        except OSError: pass
        for s in (a, b):
            try: s.shutdown(socket.SHUT_RDWR)
            except OSError: pass
    def run():
        while True:
            a, _ = l.accept()
            try: b = socket.create_connection(("127.0.0.1", PORT))
            except OSError: a.close(); continue
            for s in (a, b): s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            for t in ((a, b, False), (b, a, True)): threading.Thread(target=carry, args=t, daemon=True).start()
    threading.Thread(target=run, daemon=True).start(); return l.getsockname()[1]
program = second = None
with tempfile.TemporaryDirectory() as d:
    try:
        r = docker("run", "-d", "--pull", "never", "--cpuset-cpus", ",".join(map(str, sorted(os.sched_getaffinity(0)))), "--name", NAME, "-e", "POSTGRES_PASSWORD=secret", "-p", f"127.0.0.1:{PORT}:5432", "postgres:18")
        if r.returncode: print("FAIL no server:", r.stderr); sys.exit(1)
        check("the server", wait())
        for n in ("a", "b", "c", "own", "alien"): sql("create database " + n)
        same = [subprocess.Popen([sys.executable, "-B", ROOT + "/tests/calendars.py", str(PORT + 1 + 2 * i), *more, "postgres"], env=env(n), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) for i, (n, more) in enumerate([("a", ["talk"]), ("b", ["keep"]), ("c", ["talk", "tls"])])]
        sql("create table calendar (x int)", "alien"); r = subprocess.run([MADE + "/calendarpostgres", f"127.0.0.1:{PORT + 7}"], cwd=d, env=env("alien"), capture_output=True, timeout=20); check("does not take the table of another", r.returncode == 1 and b"42703" in r.stdout, r.stdout)
        program = subprocess.Popen([MADE + "/calendarpostgres", f"127.0.0.1:{PORT + 7}"], cwd=d, env=env("own"), stdout=open(d + "/log1", "wb")); check("it starts", says(d + "/log1", "http://"))
        # Another one with the same tables: what goes through the one must be seen in the other.
        os.mkdir(d + "/second"); open(d + "/second/.calendar.conf", "w").write(f"address = 127.0.0.1:{PORT + 8}\ndatabase.place = 127.0.0.1:{between()}\ndatabase.user = postgres\ndatabase.name = own\ndatabase.password = secret\n")
        # This one has all of it from its file.
        second = subprocess.Popen([MADE + "/calendarpostgres"], cwd=d + "/second", stdout=open(d + "/log2", "wb")); check("a second one starts", says(d + "/log2", "http://")); time.sleep(.5)
        def there(l, id, seconds=5):
            end = time.time() + seconds
            while time.time() < end:
                if any(id in x for x in l[:]): return True
                time.sleep(.001)
            return False
        key = json.loads(ask("/new", {"name": "shared"})[1])["key"]; one = []; two = []; [threading.Thread(target=hear, args=(key, l, p), daemon=True).start() for l, p in ((one, PORT + 7), (two, PORT + 8))]; time.sleep(.3); took = []
        for i in range(40):
            id, port, other = f"fromthe{i:02}", *((PORT + 7, two) if i % 2 else (PORT + 8, one)); t = time.time(); s = ask(f"/c/{key}/put", event(id), port)[0]; ok = s == 200 and there(other, id); took.append(time.time() - t if ok else 99)
        took.sort(); check(f"what one saves, the other shows: {took[20] * 1000:.0f} ms, at most {took[-1] * 1000:.0f}", took[-1] < .5, took)
        # Somebody begins to look in the other one just while it changes: what is read then may be old already when it comes.
        slow[0] = .1
        def looks(k):
            key = json.loads(ask("/new", {"name": "race"})[1])["key"]; l = []; t = threading.Timer(.002 * (k % 10), hear, args=(key, l, PORT + 8)); t.daemon = True; t.start(); ids = [f"race{k:03}x{i:02}" for i in range(12)]
            for i in ids:
                if ask(f"/c/{key}/put", event(i))[0] != 200: return "not saved"
            end = time.time() + 3
            while {i for x in l[:] for i in x} != set(ids) and time.time() < end: time.sleep(.01)
            return len(set(ids) - {i for x in l for i in x}) or None
        with concurrent.futures.ThreadPoolExecutor(8) as pool_: bad = [x for x in pool_.map(looks, range(120)) if x]
        check("whoever begins to look while it changes misses nothing", not bad, bad); slow[0] = 0
        # Different calendars at the same time, over the pool.
        keys = [json.loads(ask("/new", {"name": str(i)})[1])["key"] for i in range(8)]; most = 0; stop = time.time() + 3; heard = []; far = []; [threading.Thread(target=hear, args=(keys[0], l, p), daemon=True).start() for l, p in ((heard, PORT + 7), (far, PORT + 8))]
        said = {}
        def write(n, until):
            i = 0
            while time.time() < until: i += 1; id = f"w{n}x{i:05}x{int(until)}"; said[(n, id)] = ask(f"/c/{keys[n]}/put", event(id))
        def run(seconds): ts = [threading.Thread(target=write, args=(n, time.time() + seconds)) for n in range(8)]; [t.start() for t in ts]; return ts
        ts = run(2)
        while any(t.is_alive() for t in ts): most = max(most, int(sql("select count(*) from pg_stat_activity where datname = 'own'") or 0))
        check(f"{len(said)} changes in 2 s, with {most} connections", 1 < most <= 22 and all(s == 200 for s, _ in said.values()))
        # The connections are thrown out again and again. What is said must be true, and whoever asks again gets what they want.
        said.clear(); ts = run(6); kills = 0
        while any(t.is_alive() for t in ts): time.sleep(.1); kills += 1; sql("select pg_terminate_backend(pid) from pg_stat_activity where datname = 'own'")
        kept = set(sql("select id from calendar_event", "own").split("\n")); yes = [i for (_, i), (s, _) in said.items() if s == 200]; maybe = [(n, i) for (n, i), (s, p) in said.items() if s == 503 and "nobody knows" in p]; no = [(n, i) for (n, i), (s, p) in said.items() if s == 503 and "nobody knows" not in p]
        check(f"thrown out {kills} times: {len(yes)} saved, {len(no)} not, {len(maybe)} unknown", len(yes) > 50 and maybe and len(yes) + len(no) + len(maybe) == len(said), list(said.values())[:5])
        check("what is saved is there, what is not is not", set(yes) <= kept and not {i for _, i in no} & kept)
        check("to ask again is right for all", all(ask(f"/c/{keys[n]}/put", event(i))[0] == 200 for n, i in maybe + no) and int(sql("select count(*) from calendar_event", "own")) >= len(said))
        want = set(sql(f"select id from calendar_event where calendar = '{keys[0]}'", "own").split("\n")); end = time.time() + 5
        while {i for l in heard for i in l} != want and time.time() < end: time.sleep(.05)
        check("who listened has heard of all, and of nothing else", {i for l in heard for i in l} == want, len(want))
        end = time.time() + 5
        while (not far or set(far[-1]) != want and {i for l in far for i in l} != want) and time.time() < end: time.sleep(.05)
        check("and who listened at the other one", {i for l in far for i in l} == want, (len(want), len({i for l in far for i in l})))
        # The database stops, and comes back. The other tests must be over by then.
        for p, n in zip(same, ("talk", "keep", "talk over https")): out = p.communicate()[0]; print("---", n); print("\n".join(l for l in out.splitlines() if not l.startswith("ok "))); check("the same as with the file: " + n, p.returncode == 0)
        docker("stop", "-t", "3", NAME); s, p = ask(f"/c/{keys[0]}/put", event("whileaway")); check("it is away", s == 503, (s, p)); docker("start", NAME); wait(); check("it is there again", ask(f"/c/{keys[0]}/put", event("whileaway"))[0] == 200)
        check("the other one hears again", there(far, "whileaway", 15)); check("they go on to the end", program.poll() is None and second.poll() is None)
        logs = open(d + "/log1").read() + open(d + "/log2").read()
        check("the log says what went wrong, and when it was over", all(f" {x} " in logs for x in ("deskTable.notSaved", "deskTable.unknown", "deskTable.deaf")) and logs.rindex(" deskTable.hears ") > logs.rindex(" deskTable.deaf "), logs[-600:])
        check("and has no address in it", not [k for k in [key, *keys] if k in logs] and "/c/" not in logs and "whileaway" not in logs)
    finally:
        for p in (program, second):
            if p: p.kill(); p.wait()
        docker("rm", "-f", "-v", NAME)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
