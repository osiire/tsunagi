#!/usr/bin/env python3
"""staff.py PORT: programs/Staff/Main.lean with a real PostgreSQL in Docker, which must have `postgres:18` already, and the Entra ID of `tests/entra.py`: who is in the table gets in, and nobody else. Not part of `tests/all.sh`. PORT and the next two must be free."""
import http.client, os, socket, subprocess, sys, tempfile, time
from urllib.parse import parse_qsl, urlsplit
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/.."); import build; from entra import *
PORT = int(sys.argv[1]); NAME = f"tsunagi-staff-{os.getpid()}"; failed = 0
TENANT, CLIENT = "8a1f5c1e-0d3b-4c5e-9f57-2b1f0c9d7e11", "11111111-2222-3333-4444-555555555555"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1200], flush=True)
def docker(*l): return subprocess.run(["docker", *l], capture_output=True, text=True)
def sql(text): r = docker("exec", NAME, "psql", "-U", "postgres", "-Atc", text); assert r.returncode == 0, r.stderr; return r.stdout.strip()
def ask(path, cookies={}, method="GET", **headers):
    c = http.client.HTTPConnection("127.0.0.1", PORT, timeout=20); h = {"Accept": "text/html", "Cookie": "; ".join(f"{k}={v}" for k, v in cookies.items()), **{k.replace("_", "-"): v for k, v in headers.items()}}
    c.request(method, path, headers=h); a = c.getresponse(); a.text = a.read().decode(); c.close(); a.place = a.headers["Location"]
    a.set = {l.split("=", 1)[0]: l.split(";")[0].split("=", 1)[1] for l in a.headers.get_all("Set-Cookie", [])}; return a
with tempfile.TemporaryDirectory() as d:
    server = None
    try:
        r = docker("run", "-d", "--rm", "--pull", "never", "--cpuset-cpus", ",".join(map(str, sorted(os.sched_getaffinity(0)))), "--name", NAME, "-e", "POSTGRES_PASSWORD=secret", "-p", f"127.0.0.1:{PORT + 1}:5432", "postgres:18")
        if r.returncode: print("FAIL no server:", r.stderr); sys.exit(1)
        r = subprocess.run(["nice", "-n", "19", "lake", "build", "Staff.Main:boost" if build.BOOST else "staff"], cwd=build.ROOT + "/programs", env=build.ENV, capture_output=True, text=True); check("the program", r.returncode == 0, r.stdout[-3000:])
        for _ in range(300):
            if docker("exec", NAME, "pg_isready", "-q", "-h", "127.0.0.1").returncode == 0: break
            time.sleep(.1)
        sql("create table staff (oid uuid primary key, name text not null)")
        certificate(d, "good", "IP:127.0.0.1"); entra = Entra(d, PORT + 2, TENANT, CLIENT)
        open(d + "/.staff.conf", "w").write(f"address = 127.0.0.1:{PORT}\nlogin.tenant = {TENANT}\nlogin.client = {CLIENT}\nlogin.secret = s\nlogin.home = https://app.example.com\nlogin.key = {'k' * 32}\nlogin.authority = 127.0.0.1\nlogin.port = {PORT + 2}\nlogin.trust = {d}/good.pem\ndatabase.place = 127.0.0.1:{PORT + 1}\ndatabase.user = postgres\ndatabase.name = postgres\ndatabase.password = secret\n"); os.chmod(d + "/.staff.conf", 0o600)
        server = subprocess.Popen([build.ROOT + "/programs/.lake/build/" + ("boost" if build.BOOST else "bin") + "/staff"], cwd=d, stdout=open(d + "/log", "w"))
        for _ in range(200):
            if socket.socket().connect_ex(("127.0.0.1", PORT)) == 0: break
            time.sleep(.02)
        a = ask("/"); q = dict(parse_qsl(urlsplit(a.place).query)); entra.nonce = q["nonce"]; check("who is not logged in goes to Entra ID", a.status == 303 and "/authorize?" in a.place)
        r = ask(f"/login/back?code=c&state={q['state']}", a.set); s = {"__Host-session": r.set.get("__Host-session", "")}; check("logged in", r.status == 303 and r.place == "/", (r.status, open(d + "/log").read()))
        r = ask("/", s); check("who is not in the table stays out, and sees the object ID", r.status == 403 and OID in r.text, r.text)
        sql(f"insert into staff values ('{OID}', 'Ann <b>&')"); r = ask("/", s); check("in the table, and in at once", r.status == 200 and "Hello, Ann &lt;b&gt;&amp;." in r.text, (r.status, r.text))
        sql("delete from staff"); check("out of it, and out at once", ask("/", s).status == 403)
        sql(f"insert into staff values ('{OID}', 'Ann'), (gen_random_uuid(), 'Bob')"); r = ask("/", s); check("in again, under the own name", r.status == 200 and "Ann" in r.text and "Bob" not in r.text)
        check("another site cannot log out", ask("/leave", s, "POST", Sec_Fetch_Site="cross-site").status == 403 and ask("/leave", s, "POST", Origin="https://evil.example").status == 403); r = ask("/leave", s, "POST", Sec_Fetch_Site="same-origin"); check("log out", r.status == 303 and r.set == {"__Host-session": ""})
        sql("alter table staff rename to gone"); r = ask("/", s); check("without the table nobody gets in", r.status == 503, r.status)
        sql("alter table gone rename to staff"); check("with it again", ask("/", s).status == 200)
        docker("stop", "-t", "2", NAME); r = ask("/", s); check("without the database nobody gets in", r.status == 503, r.status)
        log = open(d + "/log").read(); check("the log says so", all(f"staff.{w} " in log for w in ("arrived", "stranger", "noTable")), log)
    finally:
        if server: server.kill(); server.wait()
        docker("rm", "-f", NAME)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
