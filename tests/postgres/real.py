#!/usr/bin/env python3
"""real.py [IMAGE]: the same with the real PostgreSQL, in Docker, which must have the image already (`postgres:18` if nothing is said).
Not part of `tests/all.sh`. The server can only be reached from this computer, and is gone afterwards."""
import concurrent.futures, os, random, subprocess, sys, tempfile, threading, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/.."); import build
IMAGE = sys.argv[1] if len(sys.argv) > 1 else "postgres:18"; NAME = f"tsunagi-postgres-{os.getpid()}"; PASSWORD = "pen cil,=x"; failed = 0
HEAD = "module\npublic import Tsunagi public import TsunagiPostgres public import TsunagiPostgres.Tls\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500])
def docker(*l, **k): return subprocess.run(["docker", *l], capture_output=True, text=True, **k)
def sql(text): return docker("exec", NAME, "psql", "-U", "postgres", "-Atc", text).stdout.strip()
def wait():
    for _ in range(300):
        # Only the lasting server listens on TCP, not the one that sets all up.
        if docker("exec", NAME, "pg_isready", "-q", "-h", "127.0.0.1").returncode == 0: return True
        time.sleep(.1)
    return False
q = lambda sql, *v: "\t".join(["q", sql, *v])
with tempfile.TemporaryDirectory() as d:
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        os.mkdir(d + "/socket"); os.chmod(d + "/socket", 0o777); os.chmod(d, 0o755)
        ask_ = pool.submit(build.build, d, "ask", open(os.path.dirname(os.path.abspath(__file__)) + "/Ask.lean").read(), HEAD)
        ledger_ = pool.submit(build.build, d, "ledger", open(build.ROOT + "/programs/Ledger.lean").read(), "")
        r = docker("run", "-d", "--rm", "--pull", "never", "--name", NAME, "-e", "POSTGRES_PASSWORD=" + PASSWORD, "-p", "127.0.0.1::5432", "-v", d + "/socket:/var/run/postgresql", IMAGE)
        if r.returncode != 0: print("FAIL no server:", r.stderr); sys.exit(1)
    try:
        for n, (ok, out) in [("the program", ask_.result()), ("the ledger", ledger_.result())]:
            check(n, ok, out)
        if failed: sys.exit(1)
        check("the server", wait()); there = docker("port", NAME, "5432").stdout.split("\n")[0]; print("    " + sql("select version()"))
        def ask(*steps, database=None, password=PASSWORD, seconds=10):
            r = subprocess.run([d + "/ask", *steps], env={"SECONDS": str(seconds), "PASSWORD": password, "DATABASE": database or there}, capture_output=True, text=True, timeout=60); return r.stdout + r.stderr, r.returncode
        check("with a password", ask(q("select 5")) == ("rows 5 [SELECT 1]\n", 0), ask(q("select 5")))
        out, code = ask(password="wrong"); check("with a wrong one", code == 3 and "28P01" in out, out)
        out, code = ask(q("select 5"), database=d + "/socket/.s.PGSQL.5432", password=""); check("over the socket, without one", (out, code) == ("rows 5 [SELECT 1]\n", 0), out)
        # Values there and back. The server says whether they are what we meant.
        rnd = random.Random(1); texts = ["", "'", "$1", "\\", "ü日本🙂", "a\nb|;", "'; drop table t --", "NULL"] + ["".join(chr(rnd.choice([rnd.randrange(32, 127), rnd.randrange(0x400, 0x2000)])) for _ in range(rnd.randrange(1, 60))) for _ in range(20)]
        steps = [q("select md5($1::text)", "s" + t) for t in texts] + [q("select $1::text = 'NULL' or $1::text is null, $1", "0")]
        import hashlib; want = "".join(f"rows {hashlib.md5(t.encode()).hexdigest()} [SELECT 1]\n" for t in texts) + "rows NULL|NULL [SELECT 1]\n".replace("NULL|", "t|")
        out, _ = ask(*steps); check("texts", out == want, out)
        datas = [b"", b"\0", bytes(range(256)), rnd.randbytes(5000)]
        out, _ = ask(*[q("select md5($1::bytea), length($1)", "x" + b.hex()) for b in datas]); check("bytes", out == "".join(f"rows {hashlib.md5(b).hexdigest()}|{len(b)} [SELECT 1]\n" for b in datas), out)
        out, _ = ask(q("select $1::bigint, $2::bigint, $3::numeric, $4::bool, $5::bool, $6::timestamptz = '2026-12-26 00:00+00'", "n9223372036854775807", "i-9223372036854775808", "n" + "9" * 40, "bt", "bf", "s2026-12-26T09:00:00+09"))
        check("numbers", out == f"rows 9223372036854775807|-9223372036854775808|{'9' * 40}|t|f|t [SELECT 1]\n", out)
        out, _ = ask("begin", q("create table t (a int primary key, b int unique deferrable initially deferred)"), q("insert into t values ($1, 1)", "n1"), "commit",
                     "begin", q("insert into t values (1, 5)"), "begin", q("insert into t values (2, 1)"), "commit", "begin", q("insert into t values (3, 3)"), "rollback", q("select a from t"))
        l = out.splitlines(); check("transactions", l[3] == "kept" and "23505" in l[5] and l[6] == "undone" and "refused 23505" in l[9] and l[12] == "rolled back" and l[13] == "rows 1 [SELECT 1]", out)
        out, _ = ask(q("selec"), q("select 1; select 2"), q(""), q("select 1/0"), q("select generate_series(1, 200000)"), q("select repeat('x', 9000000)"), q("do $$ begin raise notice 'hello'; end $$"), q("select 7"))
        l = out.splitlines(); check("other questions", "42601" in l[0] and "42601" in l[1] and l[2] == "rows  []" and "22012" in l[3] and l[4].startswith("rows 200000 rows") and "9000000 bytes" in l[5] and l[6] == "rows  [DO]" and l[7] == "rows 7 [SELECT 1]", out[:800])
        for n, s, words in [("begun by hand", q("begin"), "begun or ended"), ("COPY", q("copy (select 1) to stdout"), "COPY"), ("too long", q("select repeat('x', 20000000)"), "longer than")]:
            out, code = ask(s, q("select 7")); check(n, code == 5 and words in out and "rows 7" not in out, out)
        out, code = ask("begin", q("commit")); check("ended by hand", code == 5 and "begun or ended" in out, out)
        out, code = ask(q("select pg_sleep(5)"), seconds=1); check("too slow", code == 5 and "in time" in out, out)
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            f = pool.submit(ask, q("select 'me', pg_sleep(20)"), seconds=30); time.sleep(.5)
            sql("select pg_terminate_backend(pid) from pg_stat_activity where query like '%me%' and pid <> pg_backend_pid()"); out, code = f.result(); check("thrown out", code == 5 and "57P01" in out, out)

        # Over TLS, to the address that Docker gives the server: for us that is another computer.
        there_ = docker("inspect", "-f", "{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}", NAME).stdout.strip()
        def certificate(name, by=None, says=f"IP:{there_},IP:127.0.0.1"):
            subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", f"/CN={name}", "-days", "9", "-addext", f"subjectAltName={says}", *(["-CA", f"{d}/{by}.pem", "-CAkey", f"{d}/{by}.key", "-addext", "basicConstraints=critical,CA:FALSE"] if by else []), "-keyout", f"{d}/{name}.key", "-out", f"{d}/{name}.pem"], check=True, capture_output=True)
        certificate("ca"); certificate("leaf", "ca"); certificate("other"); certificate("name", "ca", "DNS:db.example.com")
        def show(name):
            for a in ("pem", "key"): docker("cp", f"{d}/{name}.{a}", f"{NAME}:/tmp/server.{a}")
            docker("exec", NAME, "sh", "-c", "cd /tmp && cp server.pem server.key /var/lib/postgresql/ && cd /var/lib/postgresql && chown postgres server.pem server.key && chmod 600 server.key")
            for x in ("ssl_cert_file = '/var/lib/postgresql/server.pem'", "ssl_key_file = '/var/lib/postgresql/server.key'", "ssl = on"): sql("alter system set " + x)
            sql("select pg_reload_conf()"); time.sleep(.3)
        def safe(*steps, ca="ca", database=f"{there_}:5432", password=PASSWORD):
            r = subprocess.run([d + "/ask", *steps], env={"SECONDS": "10", "PASSWORD": password, "DATABASE": database, "TRUST": open(f"{d}/{ca}.pem").read(), "DNS_SERVER": "127.0.0.1:1"}, capture_output=True, text=True, timeout=60); return r.stdout + r.stderr, r.returncode
        out, code = safe(q("select 5")); check("TLS: it does none yet", code == 4 and "does not do TLS" in out, out)
        out, code = ask(q("select 5"), database=f"{there_}:5432"); check("the same address without TLS is refused by us", code == 4 and "needs TLS" in out, out)
        show("leaf"); out, code = safe(q("select version, ssl from pg_stat_ssl where pid = pg_backend_pid()"), "begin", q("create table s (a int)"), q("insert into s values (1), (2)"), "commit", q("select count(*) from s"), q("select repeat('x', 9000000)"), q("select generate_series(1, 200000)"))
        check("TLS", code == 0 and out.startswith("rows TLSv1.3|t [SELECT 1]\nbegun\n") and "kept\nrows 2 [SELECT 1]\nrows 9000000 bytes" in out and "200000 rows" in out, out[:600])
        out, code = safe(password="wrong"); check("TLS: a wrong password", code == 3 and "28P01" in out, out)
        out, code = safe(ca="other"); check("TLS: somebody whom we do not trust", code == 4 and "nobody that we trust" in out, out)
        docker("exec", NAME, "sh", "-c", "sed -i 's/^host all all all/hostssl all all all/' $PGDATA/pg_hba.conf"); sql("select pg_reload_conf()"); time.sleep(.3)
        out, code = ask(q("select 5")); check("without TLS, where the server wants it", code == 3 and "28000" in out, out); check("with it", safe(q("select 5")) == ("rows 5 [SELECT 1]\n", 0))
        show("name"); out, code = safe(); check("TLS: a certificate for another name", code == 4 and "another name" in out, out); show("leaf")
        r = subprocess.run([d + "/ledger", "list"], env={"DATABASE": f"{there_}:5432", "PGUSER": "postgres", "PGDATABASE": "postgres", "PGPASSWORD": PASSWORD, "PGSSLROOTCERT": d + "/ca.pem"}, capture_output=True, text=True, timeout=60); check("TLS: the ledger", (r.returncode, r.stdout + r.stderr) == (0, ""), r)
        docker("exec", NAME, "sh", "-c", "sed -i 's/^hostssl all all all/host all all all/' $PGDATA/pg_hba.conf"); sql("select pg_reload_conf()"); time.sleep(.3)

        # The ledger: many at once, then the server dies again and again. Nothing may get lost, and what is said must be true.
        def ledger(*l): r = subprocess.run([d + "/ledger", *l], env={"DATABASE": there, "PGUSER": "postgres", "PGDATABASE": "postgres", "PGPASSWORD": PASSWORD}, capture_output=True, text=True, timeout=60); return r.returncode, r.stdout + r.stderr
        check("the ledger", [ledger(*l.split()) for l in ["list", "open a 1000", "open b 1000", "open c 1000", "open a 5"]][:4] == [(0, "")] * 4 and ledger("move", "a", "b", "2000") == (1, "there is not so much\n") and ledger("move", "a", "zed", "1")[0] == 1 and ledger("list") == (0, "a 1000\nb 1000\nc 1000\n"), ledger("list"))
        sql("create table moved (id serial, name text, less bigint); create function note() returns trigger language plpgsql as $$ begin if new.amount < old.amount then insert into moved(name, less) values (new.name, old.amount - new.amount); end if; return new; end $$; create trigger note after update on account for each row execute function note()")
        # Keeping takes a moment, so that some are thrown out in the middle of it.
        sql("create function slowly() returns trigger language plpgsql as $$ begin perform pg_sleep(0.03); return null; end $$; create constraint trigger slow after insert on moved deferrable initially deferred for each row execute function slowly()")
        # Each move has an amount of its own, so the table says which ones were kept.
        lock = threading.Lock(); amount = [0]; said = {}; stop = time.time() + 12
        def mover(k):
            r = random.Random(k)
            while time.time() < stop:
                with lock: amount[0] += 1; n = amount[0]
                a, b = r.sample("abc", 2); said[n] = ledger("move", a, b, str(n))
        sql("update account set amount = 100000000; truncate moved")
        threads = [threading.Thread(target=mover, args=(k,)) for k in range(4)]; [t.start() for t in threads]; kills = 0
        while time.time() < stop - 2:
            time.sleep(.7); kills += 1; sql("select pg_terminate_backend(pid) from pg_stat_activity where backend_type = 'client backend' and pid <> pg_backend_pid()")
        [t.join() for t in threads]; kept = {int(x) for x in sql("select less from moved").split()}
        by = {c: sum(v[0] == c for v in said.values()) for c in (0, 1, 2)}
        check(f"{len(said)} moves, {kills} times thrown out: {by[0]} done, {by[1]} not, {by[2]} unknown", by[0] > 50 and by[1] > 0 and by[2] > 0 and all(v[0] in (0, 1, 2) for v in said.values()), sorted({v[1] for v in said.values()}))
        check("what is done is there", all(n in kept for n, v in said.items() if v[0] == 0)); check("what is not done is not there", not any(n in kept for n, v in said.items() if v[0] == 1), [v for n, v in said.items() if v[0] == 1 and n in kept][:5])
        check("nothing is lost", sql("select sum(amount) from account") == "300000000")
    finally:
        # The socket belongs to the user of the server, so only it can remove it.
        docker("exec", NAME, "sh", "-c", "rm -f /var/run/postgresql/.s.PGSQL.*"); docker("rm", "-f", NAME)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
