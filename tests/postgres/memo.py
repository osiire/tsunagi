#!/usr/bin/env python3
"""memo.py PORT: programs/Memo/Postgres.lean with a real PostgreSQL in Docker, which must have `postgres:18` already. First all that
`tests/memo.py` asks of the other memo program, then what only a database can do to it. Not part of `tests/all.sh`. PORT and the next four must be free."""
import concurrent.futures, html, http.client, os, re, shutil, subprocess, sys, tempfile, threading, time
from urllib.parse import urlencode, quote
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/.."); import build
PORT = int(sys.argv[1]); NAMES = [f"tsunagi-memo-{os.getpid()}-{i}" for i in (0, 1)]; failed = 0; PASSWORD = "secret"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def docker(*l): return subprocess.run(["docker", *l], capture_output=True, text=True)
def sql(text): return docker("exec", NAMES[1], "psql", "-U", "postgres", "-Atc", text).stdout.strip()
def make(d, port):
    """The program with another port."""
    p = f"{d}/p{port}"; os.makedirs(p)
    for f in ("Shared", "Memo"): shutil.copytree(f"{build.ROOT}/programs/{f}", f"{p}/{f}")
    s = open(p + "/Memo/Pages.lean").read(); open(p + "/Memo/Pages.lean", "w").write(s.replace("18088", str(port))); shutil.copy(build.ROOT + "/lean-toolchain", p)
    open(p + "/lakefile.toml", "w").write('name = "t"\n' + "".join(f'[[require]]\nname = "tsunagi-{n}"\npath = "{build.ROOT}/{n}"\n' for n in ("http", "postgres")) + '[[lean_lib]]\nname = "shared"\nroots = ["Shared.Texts", "Memo.Pages", "Memo.File", "Memo.App"]\n[[lean_exe]]\nname = "memopostgres"\nroot = "Memo.Postgres"\n')
    r = subprocess.run(["nice", "-n", "19", "lake", "build", "Memo.Postgres:boost" if build.BOOST else "memopostgres"], cwd=p, env=build.ENV, capture_output=True, text=True)
    return p + ("/.lake/build/boost" if build.BOOST else "/.lake/build/bin"), r.returncode == 0, r.stdout + r.stderr
def wait(name):
    for _ in range(300):
        if docker("exec", name, "pg_isready", "-q", "-h", "127.0.0.1").returncode == 0: return True
        time.sleep(.1)
def there(name): return docker("port", name, "5432").stdout.split("\n")[0]
def env(name): return {**os.environ, "DATABASE": there(name), "PGUSER": "postgres", "PGDATABASE": "postgres", "PGPASSWORD": PASSWORD}
def ask(method, path, body=None, port=None):
    c = http.client.HTTPConnection("127.0.0.1", port or PORT + 1, timeout=40); c.request(method, path, urlencode(body).encode() if body else None, {"Origin": f"http://127.0.0.1:{port or PORT + 1}"}); a = c.getresponse(); data = a.read().decode(); c.close(); return a.status, data
def add(text): return ask("POST", "/add", {"text": text})
def texts(page): return [html.unescape(re.sub("<[^>]*>", "", t)) for t in re.findall(r'<div class="text">(.*?)</div><footer>', page, re.S)]
with tempfile.TemporaryDirectory() as d, concurrent.futures.ThreadPoolExecutor(70) as pool:
    servers = []; both = [pool.submit(make, d, PORT + i) for i in (0, 1, 4)]
    try:
        # The port is fixed, so that it is the same after a new start.
        for i, n in enumerate(NAMES):
            r = docker("run", "-d", "--pull", "never", "--cpuset-cpus", ",".join(map(str, sorted(os.sched_getaffinity(0)))), "--name", n, "-e", "POSTGRES_PASSWORD=" + PASSWORD, "-p", f"127.0.0.1:{PORT + 2 + i}:5432", "postgres:18")
            if r.returncode: print("FAIL no server:", r.stderr); sys.exit(1)
        both = [f.result() for f in both]
        for _, ok, out in both: check("the program", ok, out[-3000:])
        if failed: sys.exit(1)
        for n in NAMES: check("the server", wait(n))
        # Also as HTTPS. Each has databases of its own.
        same = [pool.submit(subprocess.run, [sys.executable, "-B", build.ROOT + "/tests/memo.py", str(port), "postgres", *more], env={**env(NAMES[0]), "SERVER": NAMES[0], "MADE": made, "PREFIX": prefix}, capture_output=True, text=True) for port, made, prefix, more in [(PORT, both[0][0], "a", []), (PORT + 4, both[2][0], "b", ["tls"])]]

        def start(): servers.append(subprocess.Popen([both[1][0] + "/memopostgres"], cwd=d, env=env(NAMES[1]), stdout=subprocess.PIPE)); return servers[-1].stdout.readline()
        check("it starts", b" memo.started " in start())
        # Many at once: all are answered, with no more than 10 connections.
        most = [0]; busy = [True]
        def count():
            while busy[0]: most[0] = max(most[0], int(sql("select count(*) from pg_stat_activity where backend_type = 'client backend' and pid <> pg_backend_pid()"))); time.sleep(.05)
        t = pool.submit(count); l = list(pool.map(lambda i: add(f"m{i}") if i % 2 else ask("GET", "/?q=m"), range(400))); busy[0] = False; t.result()
        check("400 requests from 70 clients", {x[0] for x in l} == {303, 200} and sql("select count(*) from memo") == "200", {x[0] for x in l}); check(f"with {most[0]} connections", 1 < most[0] <= 10)
        # Two windows save the same memo at the same moment: one of them must hear about the other.
        wrong = []
        for i in range(30):
            r = 1 + i; l = list(pool.map(lambda k: ask("POST", "/save", {"id": 1, "rev": r, "text": f"{i}-{k}"})[0], range(6)))
            if sorted(l) != [303] + [409] * 5: wrong.append(l)
        check("of six that save at once, one does", not wrong and sql("select rev from memo where id = 1") == "31", wrong)
        sql("truncate memo restart identity")
        # The connections are thrown out again and again. What is said must be true.
        said = {}; stop = time.time() + 8; kills = 0
        def writer(k):
            i = 0
            while time.time() < stop: i += 1; t = f"w{k}-{i}-e"; said[t] = add(t)
        l = [pool.submit(writer, k) for k in range(8)]
        while time.time() < stop: time.sleep(.15); kills += 1; sql("select pg_terminate_backend(pid) from pg_stat_activity where backend_type = 'client backend' and pid <> pg_backend_pid()")
        [x.result() for x in l]; kept = sql("select text from memo").split("\n")
        yes = [t for t, (s, _) in said.items() if s == 303]; no = [t for t, (s, p) in said.items() if s == 500 and "could not be saved" in p]; maybe = [t for t, (s, p) in said.items() if s == 500 and "Nobody knows" in p]
        check(f"thrown out {kills} times: {len(yes)} saved, {len(no)} not, {len(maybe)} unknown", len(yes) > 100 and len(yes) + len(no) + len(maybe) == len(said) and no, [x for x in said.values() if x[0] not in (303, 500)][:3])
        check("what is saved is there, once", len(set(kept)) == len(kept) and set(yes) <= set(kept)); check("what is not saved is not there", not set(no) & set(kept)); check("if it does not know, it gives the text back", all(f"\n{t}</textarea>" in said[t][1] for t in no + maybe))
        check("then all is well", add("after")[0] == 303 and texts(ask("GET", "/")[1])[0] == "after")
        # No memory is lost with the connections.
        n = len(os.listdir(f"/proc/{servers[-1].pid}/fd")); check("nothing stays open", n <= (24 if build.BOOST else 21), n)  # five are for the other threads: an epoll for each, and the bell. In a release eight are for the four: an epoll and a bell for each
        # The database stops, and comes back.
        docker("stop", "-t", "5", NAMES[1]); s, page = add("while it is away"); check("it is away: writing", s == 500 and "could not be saved" in page and "while it is away</textarea>" in page, (s, page[-600:]))
        s, page = ask("GET", "/"); check("it is away: reading", s == 503 and "does not answer" in page, (s, page[-600:])); check("the rest goes on", ask("GET", "/style.css")[0] == 200)
        docker("start", NAMES[1]); wait(NAMES[1])
        check("it is there again", add("again")[0] == 303 and texts(ask("GET", "/")[1])[:2] == ["again", "after"])
        # A page of the largest memos.
        big = "x" * 990000
        for k in range(50): add(big)
        t = time.time(); s, page = ask("GET", "/"); check(f"a page of 50 MB ({time.time() - t:.1f} s)", s == 200 and page.count(big) == 50, s)
        # Two programs may run on the same memos.
        for f, n in zip(same, ("", ", over https")): r = f.result(); print("--- tests/memo.py"); print("\n".join(l for l in r.stdout.splitlines() if not l.startswith("ok ")) + r.stderr[-2000:]); check("the same as with the file" + n, r.returncode == 0)
        p = subprocess.Popen([both[0][0] + "/memopostgres"], cwd=d, env=env(NAMES[1]), stdout=subprocess.PIPE); servers.append(p); p.stdout.readline()
        l = list(pool.map(lambda k: ask("POST", "/save", {"id": 1, "rev": 1, "text": f"two-{k}"}, PORT + k % 2)[0], range(8))); check("two programs, one memo", sorted(l) == [303] + [409] * 7, l)
    finally:
        for p in servers: p.kill(); p.wait()
        docker("rm", "-f", "-v", *NAMES)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
