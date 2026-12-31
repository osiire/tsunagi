#!/usr/bin/env python3
"""real.py [IMAGE]: the same with the real PostgreSQL, in Docker, which must have the image already (`postgres:18` if nothing is said).
Not part of `tests/all.sh`. The server can only be reached from this computer, and is gone afterwards."""
import concurrent.futures, http.client, os, random, signal, socket, subprocess, sys, tempfile, threading, time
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
    with socket.socket() as s: s.bind(("127.0.0.1", 0)); PORT = s.getsockname()[1]
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        os.mkdir(d + "/socket"); os.chmod(d + "/socket", 0o777); os.chmod(d, 0o755)
        ask_ = pool.submit(build.build, d, "ask", open(os.path.dirname(os.path.abspath(__file__)) + "/Ask.lean").read(), HEAD)
        db_ = pool.submit(build.build, d, "db", open(os.path.dirname(os.path.abspath(__file__)) + "/Db.lean").read(), HEAD)
        listen_ = pool.submit(build.build, d, "listen", open(os.path.dirname(os.path.abspath(__file__)) + "/Listen.lean").read(), HEAD)
        line_ = pool.submit(build.build, d, "line", open(os.path.dirname(os.path.abspath(__file__)) + "/Line.lean").read().replace("PORT", str(PORT)), HEAD.replace("public section", "public import TsunagiHttp\npublic section"))
        safe_ = pool.submit(build.build, d, "safe", open(os.path.dirname(os.path.abspath(__file__)) + "/Safe.lean").read(), "module\npublic import Tsunagi public import TsunagiPostgres public import TsunagiPostgres.TlsSettings\n@[expose] public section\nopen Tsunagi\n")
        ledger_ = pool.submit(build.build, d, "ledger", open(build.ROOT + "/programs/Ledger/Main.lean").read(), "")
        r = docker("run", "-d", "--rm", "--pull", "never", "--cpuset-cpus", ",".join(map(str, sorted(os.sched_getaffinity(0)))), "--name", NAME, "-e", "POSTGRES_PASSWORD=" + PASSWORD, "-p", "127.0.0.1::5432", "-v", d + "/socket:/var/run/postgresql", IMAGE)
        if r.returncode != 0: print("FAIL no server:", r.stderr); sys.exit(1)
    try:
        for n, (ok, out) in [("the program", ask_.result()), ("the program with plans", db_.result()), ("the program that listens", listen_.result()), ("the ledger", ledger_.result()), ("the program with settings", safe_.result()), ("the program with a line", line_.result())]:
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
        out, _ = ask(*[q("select md5($1::bytea), length($1::bytea)", "x" + b.hex()) for b in datas]); check("bytes", out == "".join(f"rows {hashlib.md5(b).hexdigest()}|{len(b)} [SELECT 1]\n" for b in datas), out)
        out, _ = ask(q("select $1::bigint, $2::bigint, $3::numeric, $4::bool, $5::bool, $6::timestamptz = '2026-12-26 00:00+00'", "n9223372036854775807", "i-9223372036854775808", "n" + "9" * 40, "bt", "bf", "s2026-12-26T09:00:00+09"))
        check("numbers", out == f"rows 9223372036854775807|-9223372036854775808|{'9' * 40}|t|f|t [SELECT 1]\n", out)
        # Dates and times. The database and the user want other settings, and the server says as numbers what it has understood.
        for x in ("timezone = 'Asia/Kolkata'", "datestyle = 'German, DMY'"): sql("alter database postgres set " + x); sql("alter role postgres set " + x)
        out, _ = ask(q("select current_setting('timezone'), current_setting('datestyle'), '2026-12-27 10:00'::timestamptz = '2026-12-27 10:00+00'")); check("our settings count", out.startswith("rows UTC|ISO") and "|t [" in out, out)
        micros = lambda x: f"(extract(epoch from {x}) * 1000000)::bigint"; YEAR1, YEAR9999 = -62135596800, 253402300799
        # `random` as a number of microseconds; every third without a fraction, and every fifth with one that ends in zeros.
        many = f"with a as (select i, ({YEAR1} + floor(random() * {YEAR9999 - YEAR1}))::bigint * 1000000 + (case when i % 3 = 0 then 0 when i % 5 = 0 then floor(random() * 100) * 10000 else floor(random() * 1000000) end)::bigint as n from generate_series(1, 50000) i), b as (select timestamp '1970-01-01' + floor(n / 86400000000.0)::int * interval '1 day' + mod(mod(n, 86400000000) + 86400000000, 86400000000)::bigint * interval '1 microsecond' as p from a)"
        read = f"select p::date, p::time, p, p at time zone 'UTC', {micros('p::date')}, {micros('p::time')}, {micros('p')}, {micros('p at time zone $$UTC$$')} as agrees from "
        out, _ = ask(q(f"{many} {read} b"), q(f"{read} (values (timestamp '0001-01-01'), ('9999-12-31 23:59:59.999999'), ('2000-02-29'), ('1900-02-28 23:59:59.1'), ('1969-12-31 23:59:59.999999')) b(p)")); check("times are read", out == "50000 of 50000 agree\n5 of 5 agree\n", out)
        for zone in ("Asia/Tokyo", "Asia/Kolkata", "America/St_Johns", "Europe/Amsterdam"):
            out, _ = ask(q(f"set timezone = '{zone}'"), q(f"{many} {read} b where p > '0001-01-02' and p < '9999-12-31'")); n = out.split("\n")[1].split(" "); check(f"and as in {zone}", n[0] == n[2] and int(n[0]) > 49000, out)
        out, _ = ask(q("set timezone = 'Asia/Kolkata'"), q(f"select p::date, p::time, p at time zone 'UTC', p, 0, 0, 0, 0 as agrees from (values (timestamp '2026-12-27 10:00')) b(p)")); check("a timestamp is not taken for a moment", out.endswith("0 of 1 agree\n"), out)
        nanos = [0, -1, 1, 999, 1000, -1000, 1798333200123456789, 951782400 * 10**9, YEAR1 * 10**9, YEAR9999 * 10**9 + 999999999, (YEAR9999 + 1) * 10**9, 380000000000 * 10**9, (YEAR1 - 1) * 10**9, -100000000000 * 10**9] + [rnd.randrange(YEAR1 * 10**9, YEAR9999 * 10**9) for _ in range(300)]
        out, _ = ask(*[q(f"select {micros('$1::date')}, {micros('$2::time')}, {micros('$3::timestamp')}, {micros('$4::timestamptz')}, {micros('$5::timestamptz')}", *(k + str(n) for k in "DTPMZ")) for n in nanos]); DAY = 86400 * 10**6
        want = "".join(f"rows {n // 1000 // DAY * DAY}|{n // 1000 % DAY}|{n // 1000}|{n // 1000}|{n // 1000 - 32400 * 10**6} [SELECT 1]\n" for n in nanos); check("times are written", out == want, [x for x in zip(out.split("\n"), want.split("\n"), nanos) if x[0] != x[1]][:5])
        out, _ = ask(q("create table w (p timestamp, z timestamptz)"), q("insert into w values ($1, $2)", "M1798333200000000000", "P1798333200000000000"), q("select p, z from w")); check("in the wrong column it is at least UTC", "rows 2026-12-27 01:00:00|2026-12-27 01:00:00+00 " in out, out)
        out, _ = ask("begin", q("create table t (a int primary key, b int unique deferrable initially deferred)"), q("insert into t values ($1, 1)", "n1"), "commit",
                     "begin", q("insert into t values (1, 5)"), "begin", q("insert into t values (2, 1)"), "commit", "begin", q("insert into t values (3, 3)"), "rollback", q("select a from t"))
        l = out.splitlines(); check("transactions", l[3] == "kept" and "23505" in l[5] and l[6] == "undone" and "refused 23505" in l[9] and l[12] == "rolled back" and l[13] == "rows 1 [SELECT 1]", out)
        out, _ = ask(q("selec"), q("select 1; select 2"), q(""), q("select 1/0"), q("select generate_series(1, 200000)"), q("select repeat('x', 9000000)"), q("do $$ begin raise notice 'hello'; end $$"), q("select 7"))
        l = out.splitlines(); check("other questions", "42601" in l[0] and "42601" in l[1] and l[2] == "rows  []" and "22012" in l[3] and l[4].startswith("rows 200000 rows") and "9000000 bytes" in l[5] and l[6] == "rows  [DO]" and l[7] == "rows 7 [SELECT 1]", out[:800])
        # Arrays and JSON, there and back. The server says with a text of its own whether it has understood what we meant.
        import json; J = json.dumps
        nasty = texts + ['"', '\\', '\\"', "{", "}", "{1,2}", ",", "null", " ", " a ", "\t", "\\N", "\\x00", None]; nasty = [t for t in nasty if not (t or "").startswith("\\x")]
        def one(l):
            try: return json.loads(l)
            except ValueError: return l
        back = lambda out: [one(l) for l in out.splitlines()]
        steps = [(q("select $1::text[] as texts", "a" + J(nasty)), nasty), (q("select $1::text[] as texts", "a[]"), []), *((q("select $1::text[] as texts", "a" + J([t])), [t]) for t in nasty),
                 (q("select $1::int8[] as ints", "a[1,-2,9223372036854775807]"), [1, -2, 2 ** 63 - 1]), (q("select $1::text[] as grid", "a" + J([nasty, nasty[::-1]])), [nasty, nasty[::-1]]),
                 (q("select $1::bytea[] as bytes", 'a["\\\\x00ff225c","\\\\x"]'), ["00ff225c", ""]), (q("select array['2026-12-27'::date, '2024-02-29'] as days"), ["2026-12-27", "2024-02-29"]), (q("select '[5:6]={1,2}'::int[] as ints"), [1, 2]),
                 (q("select array_agg(i) as ints from generate_series(1, 200000) i"), list(range(1, 200001))), (q("select array[1, null] as ints"), "not that"), (q("select array[array[1]] as ints"), "not that"),
                 (q("select $1::text[] = array['a\"b', null, 'NULL', '\\', ''] as json", "a" + J(['a"b', None, "NULL", "\\", ""])), "not that"), (q("select to_jsonb($1::text[]) as json", "a" + J(nasty)), nasty), (q("select to_jsonb($1::text[]) as json", "a" + J([nasty, nasty])), [nasty, nasty]),
                 (q("select to_json(array_agg(i order by i)) as json from generate_series(1, 9) i where i = any($1)", "a[3,5,77]"), [3, 5]), (q("select to_json(count(*)) as json from generate_series(1, 9) i where i = any($1)", "a[]"), 0)]
        t = time.time(); out, code = ask(*[s for s, _ in steps]); t = time.time() - t; got = back(out); check(f"{len(steps)} arrays ({t:.1f} s)", code == 0 and got == [w for _, w in steps] and t < 5, (code, len(got), [(str(g)[:200], str(w)[:200]) for g, (_, w) in zip(got, steps) if g != w][:4], out[-300:]))
        value = {"a": [1, -2, None, True, {"b": nasty}], "ü<\"\\": "日本🙂", "": {}, "n": 2 ** 70, "l": []}
        for kind in ("json", "jsonb"):
            out, _ = ask(q(f"select $1::{kind} as json", "j" + J(value)), q(f"select array[$1::{kind}, '5'] as jsons", "j" + J(value)), q(f"select $1::{kind}[] as jsons", "a" + J([J(value), "null"])), q(f"select $1::{kind} as json", "j1.5"), q(f"select 'null'::{kind} as maybe"), q(f"select null::{kind} as maybe"), q(f"select null::{kind} as json"), q("select ($1::" + kind + ")->'a'->>0", "j" + J(value)))
            l = out.splitlines(); check(kind, [one(x) for x in l[:4]] == [value, [value, 5], [value, None], 1.5] and l[4:] == ["some null", "none", "not that", "rows 1 [SELECT 1]"], out[:900])
        out, _ = ask(q("select $1::jsonb", 'j"a\\u0000"')); check("a zero in jsonb", out.startswith("refused 22P05"), out)
        # Numbers with a point. The server calculates the same, and shows the bits of what it has got.
        import struct; bits = lambda x: struct.unpack("!Q", struct.pack("!d", x))[0]
        number = lambda k: f"round((random() * 2 - 1)::numeric * 10::numeric ^ (i * {k} % 19), i * {k} % 7)"
        every = "a, b, a + b, a - b, a * b, round(a, 2), a < b, a <= b, a = b as right"
        out, _ = ask(q(f"select {every} from (select {number(3)} a, {number(5)} b from generate_series(1, 20000) i) x"), q(f"select {every} from (values (1.5, 1.50), (0, 0.00), (-1.5, 1.5), (-0.001, 0), (1e30, 1e-30), (0.1, 0.2), (0.125, 1), (-0.125, 1), (0.135, 1), (99999999999999999999.99, 0.01)) x(a, b)"))
        check("a server and we calculate the same", out == "20000 of 20000 right\n10 of 10 right\n", out)
        l = ["0", "12.50", "-0.05", "123456789012345678", "-" + "9" * 50 + "." + "9" * 40, "0." + "0" * 30 + "1"]
        out, _ = ask(*[q("select array[$1::numeric] as decimals", "d" + x) for x in l], q("select array[1.5, 'NaN'] as decimals"), q("select array[1.10::numeric(18,2), 7] as decimals"), q("select $1::numeric(18,2)", "d1.005")); check("numeric", back(out) == [[x] for x in l] + ["not that", ["1.10", "7"], "rows 1.01 [SELECT 1]"], out)
        l = [bits(x) for x in (0.0, -0.0, 0.1, 1e15, 1e16, 1e23, 5e-324, 1.7976931348623157e308, 2.2250738585072014e-308, float("inf"), float("-inf"))] + [rnd.randrange(0x7ff << 52) | rnd.randrange(2) << 63 for _ in range(300)] + [bits(rnd.uniform(-9, 9)) for _ in range(100)]
        out, code = ask(*[q("select encode(float8send($1::float8), 'hex')", f"f{b}") for b in l]); check("floats are written", out == "".join(f"rows {b:016x} [SELECT 1]\n" for b in l), (code, [(x, f"{b:016x}") for x, b in zip(out.splitlines(), l) if f"{b:016x}" not in x][:5]))
        more = l + [rnd.randrange(0x7ff << 52) for _ in range(5000)]; text = lambda b: repr(struct.unpack("!d", struct.pack("!Q", b))[0]).replace("inf", "Infinity")
        out, _ = ask(q("select $1::float8[] as floats", "s{" + ",".join(map(text, more)) + "}"), q("select array[0.1::real, 'NaN'] as floats"), q("select $1::real = 0.1::real, $2::numeric, $3::float8", f"f{bits(0.1)}", f"f{bits(0.1)}", f"f{0x7ff8 << 48}"))
        g = back(out); check("floats are read", g[0] == more and g[1] == [bits(0.1), 0x7ff8 << 48] and g[2:] == ["rows t|0.1|NaN [SELECT 1]"], [out[-300:], [(a, b) for a, b in zip(g[0], more) if a != b][:5]])
        # What the server says beside the message. The sign is counted in signs, not in bytes.
        out, _ = ask(q("create table guest (id int primary key, name text not null)"), q("select 'ü日本', nane from guest"), q("insert into guest values (1, null)")); l = out.splitlines()
        check("where it is wrong, and what might help", "42703" in l[1] and " at 15 hint " in l[1] and "guest.name" in l[1] and "23502" in l[2] and l[2].endswith("[] in guest.name"), out)
        for n, s, words in [("begun by hand", q("begin"), "begun or ended"), ("COPY", q("copy (select 1) to stdout"), "COPY"), ("too long", q("select repeat('x', 20000000)"), "longer than")]:
            out, code = ask(s, q("select 7")); check(n, code == 5 and words in out and "rows 7" not in out, out)
        out, code = ask("begin", q("commit")); check("ended by hand", code == 5 and "begun or ended" in out, out)
        out, code = ask(q("select pg_sleep(5)"), seconds=1); check("too slow", code == 5 and "in time" in out, out)
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            f = pool.submit(ask, q("select 'me', pg_sleep(20)"), seconds=30); time.sleep(.5)
            sql("select pg_terminate_backend(pid) from pg_stat_activity where query like '%me%' and pid <> pg_backend_pid()"); out, code = f.result(); check("thrown out", code == 5 and "57P01" in out, out)

        # LISTEN. `channel` is written in SQL as it is there, so without `"` it is all small.
        class Hears:
            def __init__(self, *channels, rounds=99, seconds=1, **more):
                self.p = subprocess.Popen([d + "/listen", *channels], env={"SECONDS": str(seconds), "ROUNDS": str(rounds), "PASSWORD": PASSWORD, "DATABASE": there, **more}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); self.first = self.p.stdout.readline(); self.all = []; self.t = threading.Thread(target=lambda: self.all.extend((l[:-1], time.time()) for l in self.p.stdout), daemon=True); self.t.start()
            def until(self, text, seconds=5):
                end = time.time() + seconds
                while text not in [l for l, _ in self.all] and time.time() < end: time.sleep(.005)
                return [l for l, _ in self.all if "|" in l]
            def end(self): self.p.kill(); self.p.wait(); self.t.join()
        for more in ({}, {"POOL": "1"}):
            h = Hears("orders", "Orders", 'x"y', "日本", **more); check("it listens", h.first == "listening\n", h.first)
            sql("begin; notify orders, 'never'; rollback"); sql("notify Orders, 'small'; notify \"Orders\", 'large'; notify other, 'no'"); sql("begin; notify \"x\"\"y\", 'ü'; notify orders, 'twice'; notify orders, 'twice'; commit"); sql("select pg_notify('日本', repeat('あ', 2600)); notify orders")
            sql("select count(pg_notify('orders', i::text)) from generate_series(1, 3000) i"); sql("notify orders, 'end'"); got = h.until("orders|end")
            check("it hears all of it, and no more", got == ["orders|small", "Orders|large", 'x"y|ü', "orders|twice", "日本|2600", "orders|"] + [f"orders|{i}" for i in range(1, 3001)] + ["orders|end"], got[:9]); h.end()
        h = Hears("orders"); sql("select pg_terminate_backend(pid) from pg_stat_activity where query like 'LISTEN%' and pid <> pg_backend_pid()"); h.t.join(5); check("thrown out while it listens", h.all and "57P01" in h.all[-1][0], h.all); h.end()
        h = Hears("orders"); docker("pause", NAME); t = time.time(); h.t.join(8); t = time.time() - t; docker("unpause", NAME); check("a server that is silent", h.all and "in time" in h.all[-1][0] and t < 4, (h.all, t)); h.end()

        # Plans in Lean. The pool has one connection, so each must be given back.
        def plan(*steps, **more): r = subprocess.run([d + "/db", *steps], env={"PASSWORD": PASSWORD, "DATABASE": there, **more}, capture_output=True, text=True, timeout=60); return r.stdout + r.stderr
        for more, n in [({}, ""), ({"POOL": "1"}, " of the pool")]:
            sql("drop table if exists purse; create table purse (name text primary key, cents bigint not null check (cents >= 0))")
            out = plan("all", "add ann 100", "add bob 5", "add ann 7", "add ann 8", "move ann bob 30", "move ann bob 80", "move ann zed 1", "all", "ask", "many", "ask selec", "ask ?selec ?selec", "ask zero", "move ann bob 70", "add ann 1", "add ann 1", "peek bob", "all", **more)
            want = ["done [] 0", "done [ann] 0", "done [bob] 0", "done [ann2] 0", "done [ann3] 0", "done [ann, bob] 2", "failed ann has not so much", "done [ann, zed] 1", "done [ann, ann2, ann3, bob] 119", None, "failed the database has more than one row where there should be one",
                    "refused 42601", "done [42601, 42601] 0", "refused ", "failed ann has not so much", "done [ann4] 0", "failed all names are taken", "done [] 1", "done [ann, ann2, ann3, ann4, bob] 120"]
            l = out.splitlines(); check("plans" + n, len(l) == len(want) and all(w is None or w == x for w, x in zip(want, l)), out); check("what they left" + n, sql("select name, cents from purse order by name") == "ann|69\nann2|7\nann3|8\nann4|1\nbob|35", sql("select * from purse"))
        for more in {}, {"POOL": "1"}: out = plan("level first", "level late", "level tried", "ask", **more); check("another isolation level, only as the first question", out == "done [serializable] 0\nrefused 25001\ndone [read committed] 0\ndone [] 0\n", out)
        out = plan("setting statement_timeout", "setting application_name", "setting TimeZone", POOL="1"); check("the settings of the pool", out == "done [50s] 0\ndone [plans] 0\ndone [UTC] 0\n", out)
        out = plan("setting statement_timeout"); check("and none without it", out == "done [0] 0\n", out)
        # Whoever wants a connection waits in a line. With one connection, all are served as they came, and whoever gives up or finds a broken connection holds nobody up.
        def lined(most): return subprocess.Popen([d + "/line"], env={"MOST": str(most), "DATABASE": there, "PGUSER": "postgres", "PGDATABASE": "postgres", "PGPASSWORD": PASSWORD})
        line = lined(1)
        def sleeps(ms, seconds, after=0):
            time.sleep(after); c = http.client.HTTPConnection("127.0.0.1", PORT, timeout=30); c.request("GET", f"/{ms}/{seconds}"); a = c.getresponse().read().decode(); t = time.time(); c.close(); return a, t
        with concurrent.futures.ThreadPoolExecutor(40) as pool:
            time.sleep(.5); sleeps(0, 5)
            l = [f.result() for f in [pool.submit(sleeps, 400 if i == 0 else 20, 20, i * .05) for i in range(30)]]; check("the pool serves them as they came", {a for a, _ in l} == {"rows"} and l == sorted(l, key=lambda x: x[1]), [sorted(x[1] for x in l).index(t) for _, t in l])
            l = [f.result() for f in [pool.submit(sleeps, *x) for x in ((1700, 5), (0, 1, .1), (0, 1, .2), (0, 5, .3), (0, 5, .4))]]; check("whoever gives up holds nobody up", [a for a, _ in l] == ["rows", "none", "none", "rows", "rows"] and l[4][1] - l[0][1] < .3, l)
            sql("select pg_terminate_backend(pid) from pg_stat_activity where backend_type = 'client backend' and pid <> pg_backend_pid()"); time.sleep(.1)
            l = [f.result() for f in [pool.submit(sleeps, 20, 5, i * .01) for i in range(10)]]; check("nor does a connection that broke", {a for a, _ in l} == {"rows"}, l)
            f = [pool.submit(sleeps, 1000, 5)] + [pool.submit(sleeps, 0, 5, .2 + i * .01) for i in range(5)]; time.sleep(.6); sql("select pg_terminate_backend(pid) from pg_stat_activity where query like '%pg_sleep%' and pid <> pg_backend_pid()")
            l = [x.result()[0] for x in f]; check("nor one that breaks while others wait", l[0] in ("lost", "refused") and l[1:] == ["rows"] * 5, l)
            # Two connections come back in the same moment. Both who wait must hear of it, and not only the first.
            line.kill(); line.wait(); line = lined(2); time.sleep(.5)
            f = [pool.submit(sleeps, *x) for x in ((500, 5), (500, 5), (1500, 5, .2), (0, 5, .3))]; time.sleep(.4); os.kill(line.pid, signal.SIGSTOP); os.waitpid(line.pid, os.WUNTRACED); time.sleep(.6); os.kill(line.pid, signal.SIGCONT)
            l = [x.result() for x in f]; check("two connections at once are for two", {a for a, _ in l} == {"rows"} and l[3][1] < l[2][1] - 1, l)
        line.kill(); line.wait()
        # What people write is a value, whatever it is.
        evil = "'); drop table purse; --"; out = plan("add " + evil.replace(" ", "\u00a0") + " 1", "all"); check("nobody can write SQL", evil.replace(" ", "\u00a0") in out and "refused" not in out and sql("select count(*) from purse") == "6", out)
        sql("delete from purse where name like '%drop%'")
        # Two that change the same rows in another order wait for each other, until the server looks for that, by default after a second.
        sql("alter system set deadlock_timeout = '20ms'"); sql("select pg_reload_conf()"); time.sleep(.3)
        sql("update purse set cents = 1000000"); FROM = ["ann", "bob"]
        with concurrent.futures.ThreadPoolExecutor(6) as pool: l = list(pool.map(lambda k: plan(*[f"move {FROM[k % 2]} {FROM[1 - k % 2]} {k + 1}"] * 40, POOL="1"), range(6)))
        words = [x.split(" ")[0] + (x.split(" ")[1] if x.startswith("refused") else "") for o in l for x in o.splitlines()]; moved = {k: sum(x.startswith("done") for x in o.splitlines()) for k, o in enumerate(l)}; ann = 1000000 + sum((1 if k % 2 else -1) * (k + 1) * n for k, n in moved.items())
        check(f"many at once: {words.count('done')} done, {len(words) - words.count('done')} refused", len(words) == 240 and set(words) <= {"done", "refused40P01"} and sql("select cents from purse where name in ('ann', 'bob') order by name") == f"{ann}\n{2000000 - ann}", (set(words), sql("select * from purse")))
        sql("alter system reset deadlock_timeout"); sql("select pg_reload_conf()")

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
            r = subprocess.run([d + "/ask", *steps], env={"SECONDS": "10", "PASSWORD": password, "DATABASE": database, "TRUST": open(f"{d}/{ca}.pem").read()}, capture_output=True, text=True, timeout=60); return r.stdout + r.stderr, r.returncode
        out, code = safe(q("select 5")); check("TLS: it does none yet", code == 4 and "does not do TLS" in out, out)
        out, code = ask(q("select 5"), database=f"{there_}:5432"); check("the same address without TLS is refused by us", code == 4 and "needs TLS" in out, out)
        show("leaf"); out, code = safe(q("select version, ssl from pg_stat_ssl where pid = pg_backend_pid()"), "begin", q("create table s (a int)"), q("insert into s values (1), (2)"), "commit", q("select count(*) from s"), q("select repeat('x', 9000000)"), q("select generate_series(1, 200000)"))
        check("TLS", code == 0 and out.startswith("rows TLSv1.3|t [SELECT 1]\nbegun\n") and "kept\nrows 2 [SELECT 1]\nrows 9000000 bytes" in out and "200000 rows" in out, out[:600])
        out, code = safe(password="wrong"); check("TLS: a wrong password", code == 3 and "28P01" in out, out)
        out, code = safe(ca="other"); check("TLS: somebody whom we do not trust", code == 4 and "nobody that we trust" in out, out)
        docker("exec", NAME, "sh", "-c", "sed -i 's/^host all all all/hostssl all all all/' $PGDATA/pg_hba.conf"); sql("select pg_reload_conf()"); time.sleep(.3)
        out, code = ask(q("select 5")); check("without TLS, where the server wants it", code == 3 and "28000" in out, out); check("with it", safe(q("select 5")) == ("rows 5 [SELECT 1]\n", 0))
        show("name"); out, code = safe(); check("TLS: a certificate for another name", code == 4 and "another name" in out, out); show("leaf")
        os.mkdir(d + "/set"); base = f"database.place = {there_}:5432\ndatabase.trust = {d}/ca.pem\ndatabase.user = postgres\ndatabase.name = postgres\n"
        def told(lines=None, **more):
            """`postgresTlsSettings`, from the file if there are lines for one."""
            if lines is not None: open(d + "/set/.safe.conf", "w").write(lines); more = {"FROM": "file", "SAFE_DATABASE_PASSWORD": PASSWORD}
            r = subprocess.run([d + "/safe"], cwd=d + "/set", env=more, capture_output=True, text=True, timeout=60); return r.returncode, r.stdout + r.stderr
        around = {"DATABASE": f"{there_}:5432", "PGUSER": "postgres", "PGDATABASE": "postgres", "PGPASSWORD": PASSWORD, "PGSSLROOTCERT": d + "/ca.pem"}
        check("TLS: its settings in a file", told(base) == (0, "[true]"), told(base)); check("and in the environment", told(**around) == (0, "[true]"), told(**around))
        for n, got, words in [("nothing to trust", told(base.replace("/ca.pem", "/none.pem")), "no certificates to trust"), ("a file that is none", told(base.replace("/ca.pem", "/set/.safe.conf")), "no certificates to trust"), ("somebody else to trust", told(base.replace("/ca.pem", "/other.pem")), "nobody that we trust"),
                              ("too many connections", told(base + "database.most = 101\n"), "1 to 100 connections"), ("a place without a port", told(base.replace(":5432", "")), "is not a computer and a port"), ("nothing that says whom to trust", told(**{k: v for k, v in around.items() if k != "PGSSLROOTCERT"}), "PGSSLROOTCERT must be set")]: check(f"TLS: settings with {n}", got[0] == 1 and words in got[1], got)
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
