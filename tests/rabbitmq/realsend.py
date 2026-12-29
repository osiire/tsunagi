#!/usr/bin/env python3
"""realsend.py [IMAGE]: messages for the real RabbitMQ, and whether those that it has accepted are there, also after it was killed. See `there.py`. Not part of `tests/all.sh`."""
import concurrent.futures, os, re, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + "/.."]; import build
from there import *
failed = 0; HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"; V = "/"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
with tempfile.TemporaryDirectory() as d:
    pem = certificate(d)
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        made = pool.submit(build.build, d, "send", open(HERE + "/Send.lean").read(), HEAD); r = start(d)
        if r.returncode: print("FAIL no server:", r.stderr); sys.exit(1)
        try:
            ok, out = made.result(); check("the program", ok, out); check("the server", ready(), docker("logs", NAME).stdout)
            if failed: sys.exit(1)
            def go(*steps, seconds=20, exchanges="shop:topic:yes", tls=0): return subprocess.Popen([d + "/send", "127.0.0.1", port(5671 if tls else 5672), "ann", PASSWORD, exchanges, str(seconds), *["\t".join(map(str, x)) for x in steps]], env={"TRUST": pem, **build.names("127.0.0.1:1")} if tls else {}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            def send(*steps, **how):
                p = go(*steps, **how)
                try: return p.communicate(timeout=60)[0], p.returncode
                except subprocess.TimeoutExpired: p.kill(); return "it hangs", -1
            def got():
                """All that is in the queue, and takes it out. RabbitMQ gives 1000 at a time."""
                all_ = []
                while l := api("POST", ("queues", V, "q", "get"), {"count": 1000, "ackmode": "ack_requeue_false", "encoding": "auto", "truncate": 10}): all_ += l
                return all_
            one = ("one", "shop", "a.b", "m1", "hello")
            check("nobody receives it, and that is no mistake", send(one) == ("accepted\nclosed\n", 0)); x = api("GET", ("exchanges", V, "shop")); check("the exchange", x["type"] == "topic" and x["durable"] and not x["auto_delete"], x)
            api("PUT", ("queues", V, "q"), {"durable": True, "arguments": {"x-queue-type": "quorum"}}); check("a queue", type(api("POST", ("bindings", V, "e", "shop", "q", "q"), {"routing_key": "a.#"})) is int)
            for tls, where in ((0, ""), (1, " over TLS")):
                out = send(one, ("full", "shop", "a.c", "m2"), ("one", "shop", "b", "m3", "not for us"), ("one", "", "q", "m4", "ü"), tls=tls); l = got(); check("there" + where, out == ("accepted\n" * 4 + "closed\n", 0) and [(m["exchange"], m["routing_key"], m["payload"], m["properties"]["message_id"], m["properties"]["delivery_mode"]) for m in l] == [("shop", "a.b", "hello", "m1", 2), ("shop", "a.c", "{}", "m2", 2), ("", "q", "ü", "m4", 2)], (out, l))
                p = l[1]["properties"]; check("all that is said beside it" + where, (p["content_type"], p["type"], p["correlation_id"], p["reply_to"], p["timestamp"]) == ("application/json", "order.accepted", "c1", "back", 1798333200) and p["headers"] == {"text": "ü", "yes": True, "less": -5, "list": [1, "a"], "inside": {"x": 1}}, p)
                out = send(("many", "shop", "a", "m", 2000, 200), ("tasks", 50, 20), tls=tls); l = got(); check("each once" + where, out == ("all accepted\ntasks done\nclosed\n", 0) and len(l) == 3000 == len({m["properties"]["message_id"] for m in l}), (out, len(l)))
                out = send(("many", "shop", "a", "large", 1, 16777216), tls=tls); l = got(); check("the largest" + where, out == ("all accepted\nclosed\n", 0) and [m["payload_bytes"] for m in l] == [16777216], out)
            out = send(one, exchanges="shop:fanout:yes", seconds=2); check("another kind", out[1] == 3 and out[0].startswith("ended 406 PRECONDITION_FAILED"), out); out = send(one, exchanges="nowhere:topic:no", seconds=2); check("one that is not there", out[1] == 3 and out[0].startswith("ended 404 NOT_FOUND"), out)
            out = send(one, exchanges="shop:topic:no"); check("one of somebody else", out == ("accepted\nclosed\n", 0), out); got()
            api("PUT", ("exchanges", V, "late"), {"type": "topic", "durable": True}); p = go(("pause", 1500), ("one", "late", "a", "m", "x"), exchanges="late:topic:no"); time.sleep(.7); api("DELETE", ("exchanges", V, "late")); out = p.communicate(timeout=30)[0]; check("gone meanwhile", p.returncode == 3 and sorted(l[:17] for l in out.strip().split("\n")) == ["ended 404 NOT_FOU", "unknown 404 NOT_F"], out)
            ctl("set_vm_memory_high_watermark", "0"); time.sleep(1); p = go(one, one, ("pause", 100), one, seconds=2); time.sleep(5.2); out = p.communicate(timeout=30)[0]; ctl("set_vm_memory_high_watermark", "0.6"); check("too much in it", out.startswith("unknown RabbitMQ has not answered in time\nrefused RabbitMQ takes nothing for now: low on memory\n"), out); time.sleep(1); got()
            # It is killed while we send. What it has accepted must be there when it is started again, and what is unknown may be.
            for n in range(2):
                p = go(("flood", 20), seconds=30); time.sleep(.7 + n / 3); T = [time.monotonic()]; docker("kill", NAME); out = p.communicate(timeout=60)[0]; rounds = out.count("round "); m = re.search(r"left refused=(\S*) unknown=(\S*) ", out); docker("start", NAME); ok = ready(); T.append(time.monotonic())
                until(lambda: type(api("GET", ("queues", V, "q"))) is dict and api("GET", ("queues", V, "q")).get("leader")); ids = {m["properties"]["message_id"] for m in got()}; T.append(time.monotonic()); print("    started again after %.1f s, read in %.1f s" % (T[1] - T[0], T[2] - T[1])); left = set((m[1] + "," + m[2]).split(",")) if m else set(); sent = {f"f{i}" for i in range(20 * (rounds + 1))}; accepted = sent - left
                check(f"killed: nothing accepted is lost ({len(accepted)} accepted, {len(ids - accepted)} more there)", ok and m and rounds > 0 and accepted <= ids <= sent, (out[-300:], len(ids), sorted(accepted - ids)[:5]))
        finally: stop()
sys.exit(1 if failed else 0)
