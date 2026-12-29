#!/usr/bin/env python3
"""real.py: `programs/Stock` with the real RabbitMQ and the real PostgreSQL, in Docker, while all three are killed again and again. Each order must count just once. See `../rabbitmq/there.py`. Not part of `tests/all.sh`."""
import collections, concurrent.futures, os, re, signal, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE + "/../rabbitmq", HERE + "/.."]; import build
from there import *
failed = 0; DB = f"tsunagi-both-postgres-{os.getpid()}"; V = "/"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-2500:], flush=True)
def sql(text): r = docker("exec", DB, "psql", "-U", "postgres", "-Atc", text); return (r.stdout + r.stderr).strip()
def answers(): return docker("exec", DB, "pg_isready", "-q", "-h", "127.0.0.1").returncode == 0
with tempfile.TemporaryDirectory() as d:
    certificate(d); os.mkdir(d + "/socket"); os.chmod(d + "/socket", 0o777)
    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        made = pool.submit(build.build, d, "stock", open(build.ROOT + "/programs/Stock/Main.lean").read(), "")
        db = pool.submit(docker, "run", "-d", "--pull", "never", "--cpuset-cpus", CPUS, "--name", DB, "-e", "POSTGRES_PASSWORD=x", "-v", d + "/socket:/var/run/postgresql", "postgres:18"); r = start(d); programs = []
        try:
            check("the servers begin", r.returncode == 0 and db.result().returncode == 0, r.stderr + db.result().stderr); ok, out = made.result(); check("the program", ok and "warning" not in out, out); check("the servers", ready() and until(answers))
            if failed: sys.exit(1)
            relay = Relay(5672)
            def go():
                n = len(programs); programs.append(subprocess.Popen([d + "/stock"], cwd=d, env={"DATABASE": d + "/socket/.s.PGSQL.5432", "PGUSER": "postgres", "PGDATABASE": "postgres", "RABBITMQ_PORT": str(relay.port), "RABBITMQ_USER": "ann", "RABBITMQ_PASSWORD": PASSWORD}, stdout=open(f"{d}/{n}.log", "w"), stderr=subprocess.STDOUT)); return n
            def log(n): return open(f"{d}/{n}.log").read()
            def order(id, body): return api("POST", ("exchanges", V, "orders", "publish"), {"routing_key": "order.accepted", "payload": body, "payload_encoding": "string", "properties": {"delivery_mode": 2, **({"message_id": id} if id else {})}})
            def queued(): return {l.split()[0]: int(l.split()[1]) for l in ctl("list_queues", "name", "messages").strip().split("\n")[1:] if len(l.split()) == 2 and l.split()[1].isdigit()}
            def get(queue):
                l = []
                while x := api("POST", ("queues", V, queue, "get"), {"count": 1000, "ackmode": "ack_requeue_false", "encoding": "auto"}): l += x
                return l
            go(); check("it begins, and makes its tables", until(lambda: "connected to RabbitMQ" in log(0), 15), log(0)); sql("insert into stock values ('pen', 1000000), ('ink', 5)")
            api("PUT", ("queues", V, "seen"), {"durable": True, "arguments": {"x-queue-type": "quorum"}}); api("POST", ("bindings", V, "e", "stock", "q", "seen"), {"routing_key": "#"})
            # One of each kind.
            for id, body in (("a1", '{"item": "pen", "count": 2}'), ("a1", '{"item": "pen", "count": 2}'), ("a2", '{"item": "cup", "count": 1}'), ("a3", "nonsense"), ("", '{"item": "pen", "count": 1}'), ("a4", '{"item": "ink", "count": 6}'), ("a5", '{"item": "ink", "count": 5}'), ("a6", '{"item": "pen", "count": -1}')): order(id, body)
            check("all are gone from the queue", until(lambda: queued().get("stock") == 0 and queued().get("stock.dead") == 5 and queued().get("seen") == 2, 20), (queued(), log(0)))
            check("the stock", sql("select item, count from stock order by item") == "ink|0\npen|999998", sql("select * from stock")); check("what goes on", sorted((m["properties"]["message_id"], m["routing_key"], m["properties"]["content_type"], m["payload"]) for m in get("seen")) == [("a1/stock", "stock.reduced", "application/json", '{"item":"pen","left":999998}'), ("a5/stock", "stock.reduced", "application/json", '{"item":"ink","left":0}')])
            dead = {m["properties"].get("message_id", ""): m["properties"]["headers"]["x-first-death-reason"] for m in get("stock.dead")}; check("the dead ones", dead == {"a2": "rejected", "a3": "rejected", "": "rejected", "a6": "rejected", "a4": "delivery_limit"}, dead); check("only what was done is known, and nothing waits", sql("select id from rabbitmq_in order by id") == "a1\na5" and sql("select count(*) from rabbitmq_out") == "0")
            check("the log", log(0).count("stock.twice ") == 1 and log(0).count("stock.never ") == 4 and log(0).count("stock.later ") == 21, collections.Counter(re.findall(r"stock\.\w+", log(0))))
            # Something is wrong with the database that is no fault of the messages. Then none of them may die.
            sql("alter table stock rename to away"); [order(f"b{i}", '{"item": "pen", "count": 1}') for i in range(20)]; stuck = until(lambda: "stock.stuck" in log(0), 10); time.sleep(3); q = queued(); sql("alter table away rename to stock"); check("a table that is away for a while", stuck and q["stock"] == 20 and q["stock.dead"] == 0 and until(lambda: queued()["stock"] == 0 and queued()["seen"] == 20, 20) and queued()["stock.dead"] == 0, (q, queued()))
            # RabbitMQ does not take what is to be sent, since a queue is full. It must stay in the database until that is over.
            api("PUT", ("queues", V, "full"), {"durable": True, "arguments": {"x-queue-type": "quorum", "x-max-length": 1, "x-overflow": "reject-publish"}}); api("POST", ("bindings", V, "e", "stock", "q", "full"), {"routing_key": "#"}); get("seen"); [order(f"c{i}", '{"item": "pen", "count": 1}') for i in range(40)]
            until(lambda: "stock.trouble" in log(0) and queued()["stock"] == 0, 15); time.sleep(1); n, why = sql("select count(*), min(why) from rabbitmq_out").split("|"); api("DELETE", ("queues", V, "full")); check(f"RabbitMQ refuses {n}, and they wait", int(n) > 10 and "RabbitMQ could not take it" in why, (n, why, log(0)[-500:])); check("and go later", until(lambda: sql("select count(*) from rabbitmq_out") == "0", 20) and until(lambda: queued()["seen"] >= 40, 5) and {m["properties"]["message_id"] for m in get("seen")} == {f"c{i}/stock" for i in range(40)}, queued())
            programs[0].send_signal(signal.SIGTERM); check("it goes when it is told", programs[0].wait(15) == 0, log(0)[-500:])
            # Now 3000 orders, a third of them twice. All three are killed meanwhile.
            N = 3000; ids = [f"o{i}" for i in range(N)]; list(pool.map(lambda i: order(i, '{"item": "pen", "count": 1}'), ids + ids[::3])); before = int(sql("select count from stock where item = 'pen'")); t = time.monotonic(); steps = []
            def step(what): steps.append(f"{what} at {queued().get('stock')}")
            for k in range(4):
                n = go(); until(lambda: "taken out" in log(n) or "before" in log(n), 10); time.sleep(.3)
                if k == 1: step("PostgreSQL"); docker("kill", DB); time.sleep(1); docker("start", DB); until(answers); until(lambda: "taken out" in log(n)[len(log(n)) // 2:], 5); time.sleep(.5)
                if k == 2: step("RabbitMQ"); docker("kill", NAME); docker("start", NAME); until(lambda: port(5672) != ""); relay.to = port(5672); until(lambda: docker("exec", "-u", "rabbitmq", NAME, "rabbitmq-diagnostics", "-q", "check_port_listener", "5672").returncode == 0); time.sleep(1.5)
                if k < 3: step("the program"); programs[n].send_signal(signal.SIGKILL); programs[n].wait()
            check("all are gone", until(lambda: queued().get("stock") == 0 and sql("select count(*) from rabbitmq_out") == "0", 40), (queued(), log(n)[-900:])); print(f"    {time.monotonic() - t:.0f} s; killed: " + ", ".join(steps)); time.sleep(1); after = int(sql("select count from stock where item = 'pen'")); seen = [m["properties"]["message_id"] for m in get("seen")]
            check("each has counted just once", before - after == N, (before, after)); check(f"and each was told of: {len(seen) - N} of them more than once", set(seen) == {i + "/stock" for i in ids}, (len(seen), len(set(seen)))); check("none is dead", queued()["stock.dead"] == 0, queued())
            programs[-1].send_signal(signal.SIGTERM); check("it goes", programs[-1].wait(15) == 0, log(n)[-500:])
        finally:
            for p in programs: p.kill()
            stop(); docker("rm", "-f", "-v", DB); docker("run", "--rm", "--pull", "never", "-v", d + "/socket:/s", "--entrypoint", "sh", "postgres:18", "-c", "rm -rf /s/* /s/.s*")
sys.exit(1 if failed else 0)
