#!/usr/bin/env python3
"""realtake.py [IMAGE]: messages from the real RabbitMQ, and whether none is lost when whoever works on them is killed again and again. See `there.py`. Not part of `tests/all.sh`."""
import concurrent.futures, os, random, re, signal, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + "/.."]; import build
from there import *
failed = 0; HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"; V = "/"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
with tempfile.TemporaryDirectory() as d:
    pem = certificate(d)
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        made = [pool.submit(build.build, d, n.lower(), open(f"{HERE}/{n}.lean").read(), HEAD) for n in ("Take", "Send")]; r = start(d)
        if r.returncode: print("FAIL no server:", r.stderr); sys.exit(1)
        try:
            for m in made: ok, out = m.result(); check("a program", ok, out)
            check("the server", ready(), docker("logs", NAME).stdout)
            if failed: sys.exit(1)
            VERSION = tuple(int(x) for x in ctl("version").strip().split(".")[:2]); print("    RabbitMQ", VERSION); ports = {n: port(n) for n in (5671, 5672)}
            def go(queues, workers=1, tenths=15, drain=5, tls=0): return subprocess.Popen([d + "/take", "127.0.0.1", ports[5671 if tls else 5672], "ann", PASSWORD, queues, str(workers), str(tenths), str(drain)], env={"TRUST": pem, **build.names("127.0.0.1:1")} if tls else {}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            def end(p):
                try: return p.communicate(timeout=60)[0], p.returncode
                except subprocess.TimeoutExpired: p.kill(); return "it hangs", -1
            def take(*l, **k): return end(go(*l, **k))
            def put(key, *l): return [api("POST", ("exchanges", V, "shop", "publish"), {"routing_key": key, "payload": b, "payload_encoding": "string", "properties": {"message_id": i, "delivery_mode": 2}}) for i, b in l]
            def queue(n): return api("GET", ("queues", V, n))
            def left(n, count=1000): return api("POST", ("queues", V, n, "get"), {"count": count, "ackmode": "ack_requeue_false", "encoding": "auto", "truncate": 50})
            def ids(l): return [m["properties"]["message_id"] for m in l]
            # The first time, there is nothing yet.
            check("made", take("mail:20:3:yes:m.#", tenths=1) == ("drained\nclosed\n", 0)); q = queue("mail"); check("as it should be", q["type"] == "quorum" and q["durable"] and q["arguments"] == {"x-queue-type": "quorum", "x-delivery-limit": 3, "x-dead-letter-exchange": "", "x-dead-letter-routing-key": "mail.dead", "x-dead-letter-strategy": "at-least-once", "x-overflow": "reject-publish"}, q); check("and the one for the dead", queue("mail.dead")["arguments"] == {"x-queue-type": "quorum", "x-delivery-limit": -1}, queue("mail.dead"))
            for tls, where in ((0, ""), (1, " over TLS")):
                put("m.x", ("m1", "0 ack"), ("m2", "0 reject"), ("m3", "0 nack"), ("m4", "x" * 300000)); put("other", ("m5", "nobody wants it")); out, code = take("mail:20:3:yes:m.#", tls=tls); got = re.findall(r"^got (\S+) mail shop m\.x (\S+) (\d+) (\d+)", out, re.M)
                check("three verdicts" + where, code == 0 and out.endswith("drained\nclosed\n") and sorted(got) == [("m1", "new", "0", "5"), ("m2", "new", "0", "8"), ("m3", "again", "1", "6"), ("m3", "again", "2", "6"), ("m3", "again", "3", "6"), ("m3", "new", "0", "6"), ("m4", "new", "0", "300000")], out)
                check("nothing is left" + where, until(lambda: left("mail") == [], 5)); dead = []; until(lambda: (dead.extend(left("mail.dead")), len(dead) >= 2)[1], 10); check("the dead ones" + where, sorted((m["properties"]["message_id"], m["properties"]["headers"]["x-death"][0]["reason"]) for m in dead) == [("m2", "rejected"), ("m3", "delivery_limit")], dead)
            out = take("mail:20:4:yes:m.#"); check("made in another way before", out[1] == 3 and out[0].startswith("ended 406 PRECONDITION_FAILED"), out); out = take("nowhere:20:4:no:"); check("one that is not there", out[1] == 3 and out[0].startswith("ended 404 NOT_FOUND"), out)
            check("one of somebody else", take("mail:20:9:no:", tenths=1) == ("drained\nclosed\n", 0))
            # Nobody has more than so many at once, and what nobody has begun goes back.
            put("m.x", *[(f"w{i}", "1500 ack") for i in range(10)]); p = go("mail:4:3:yes:m.#", workers=2, tenths=5); time.sleep(1); held = ctl("list_queues", "name", "messages_ready", "messages_unacknowledged"); out, code = end(p)
            check("no more than four at once", code == 0 and out.count("got ") == out.count("said ") == 2 and out.endswith("drained\nclosed\n"), (held, out)); done = set(re.findall(r"^said (\S+)", out, re.M)); l = []; until(lambda: (l.extend(left("mail")), len(l) >= 8)[1], 10); check("the others are still there", sorted(ids(l)) == sorted({f"w{i}" for i in range(10)} - done), ids(l))
            p = go("gone:20:3:yes:g", tenths=60); time.sleep(1); api("DELETE", ("queues", V, "gone")); out = end(p); check("somebody removes the queue", out[1] == 3 and out[0].startswith("ended 0 no more comes from the queue gone"), out)
            if VERSION >= (4, 3):
                p = go("slow:20:3:yes:s.#:1", tenths=75); time.sleep(1); t0 = time.monotonic(); put("s.x", ("s1", "0 nack")); when = [time.monotonic() for l in p.stdout if l.startswith("got s1")]; p.wait(20); gaps = [b - a for a, b in zip(when, when[1:])]
                check("again after one second, then two, then three", len(gaps) == 3 and all(n - .1 < g < n + 1 for n, g in enumerate(gaps, 1)), gaps)
            else: out = take("slow:20:3:yes:s.#:1", tenths=1); check("no waiting before 4.3, and it says so", out[1] == 3 and "slow: retryAfter needs RabbitMQ 4.3, and this is 4.2" in out[0], out)
            # Whoever works is killed again and again, also by RabbitMQ, while others go on to send. Nothing is lost.
            rnd = random.Random(1); N = 1500; steps = ["\t".join(("many", "shop", "m.y", f"b{k}-", str(N // 30), "50")) for k in range(30)]; said = []; got = kills = 0
            p = subprocess.Popen([d + "/send", "127.0.0.1", ports[5672], "ann", PASSWORD, "shop:topic:yes", "30", *steps], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            for k in range(12):
                t = go("mail:50:3:no:" if k % 2 else "mail:50:3:yes:m.#", workers=20, tenths=100); time.sleep(.15 + rnd.random() / 5)
                if k % 4 == 3: ctl("close_all_connections", "for the test")
                else: t.send_signal(signal.SIGKILL); kills += 1
                out, code = end(t); said += re.findall(r"^said (\S+)$", out, re.M); got += len(re.findall("^got", out, re.M))
            sent = end(p)[0]; out, code = take("mail:50:3:yes:m.#", workers=20, tenths=20); said += re.findall(r"^said (\S+)$", out, re.M); l = left("mail.dead"); all_ = {f"b{k}-{i}" for k in range(30) for i in range(N // 30)}
            check(f"nothing is lost: {len(set(said))} done, {len(said) - len(set(said))} of them twice, {len(set(ids(l)) - set(said))} dead", set(said) | set(ids(l)) == all_ and left("mail") == [] and code == 0, (sent[-300:], out[-300:], len(all_ - set(said) - set(ids(l)))))
        finally: stop()
sys.exit(1 if failed else 0)
