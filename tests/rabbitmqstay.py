#!/usr/bin/env python3
"""rabbitmqstay.py [tls]: what happens when the connection to RabbitMQ breaks, against a server that is made here. `tests/rabbitmq/realstay.py` does the same with the real one."""
import concurrent.futures, os, socket, struct, subprocess, sys, tempfile, threading, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + "/rabbitmq"); import build, fake
from fake import *
TLS = sys.argv[1:] == ["tls"]; failed = 0
HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def stay(d, row, count=1, size=1, pause=0, seconds=10, tenths=3, queue="", others="", port=None):
    t = time.monotonic()
    try: r = subprocess.run([d + "/stay", "127.0.0.1", str(port or row.port), "ann", "secret", others, queue, *map(str, (count, size, pause, seconds, tenths))], env={"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}, capture_output=True, text=True, timeout=70); out = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired: out = "it hangs", -1
    t = time.monotonic() - t; row.end(); return *out, t, row
def takes(n, *answers, then=lambda s: None):
    def go(s): s.messages = [s.message() for _ in range(n)]; s.put(b"".join(answers)); then(s)
    return go
def ids(s): return [m[2][-len(b"m0"):].decode() for m in s.messages]
def named(id): return struct.pack("!H", 0x80) + short(id)
GONE = "broken " + ("the other side broke off" if TLS else "the server has ended the connection") + "\n"; ENDS = {"closed", "ended"}
E = dict(exchanges=1); Q = dict(exchanges=1, queues=[(True, 1)]); full = takes(1, ack(1), then=Server.rest)
def lines(out): return out.strip().split("\n")
def seen(l):
    """What the task that watches has said, and apart from it the rest, as the two may be in different threads. It sees only the last change, so a `connected` that broke at once may be missing, and is left out."""
    w = [x for x in l if x == "connected" or x.startswith("broken ")]
    return [x for i, x in enumerate(w) if x != "connected" or not w[i + 1:] or w[i + 1] == "connected"], [x for x in l if x not in w]
with tempfile.TemporaryDirectory() as d:
    if TLS: fake.certificate(d)
    ok, out = build.build(d, "stay", open(HERE + "/rabbitmq/Stay.lean").read(), HEAD); check("the program", ok and "warning" not in out, out)
    if not ok: sys.exit(1)
    if not TLS:
        example = open(build.ROOT + "/rabbitmq/README.md").read().split("  ```lean\n")[1].split("  ```")[0]; example = "".join(l[2:] for l in example.splitlines(True)); ok, out = build.check(d, "readme", example, HEAD.replace("public import TsunagiRabbitmq.Tls", "public import Tsunagi.Log")); check("the example in the README", ok and "warning" not in out, out)
    jobs = []
    with concurrent.futures.ThreadPoolExecutor(24) as pool:
        def later(n, ok, row, **how): jobs.append((n, ok, pool.submit(stay, d, row, **how)))
        def plain(*want, code=0, t=(0, 9), more=lambda s: True): return lambda out, c, s, r: seen([x for x in lines(out) if code or x not in ENDS]) == seen([w.strip() for w in want]) and c == code and t[0] <= s <= t[1] and r.wrong is None and more(r.servers if isinstance(r, Row) else [r]) and (code != 0 or set(lines(out)[-2:]) == ENDS)
        later("nothing breaks", plain("connected", "accepted m0", t=(.2, 3)), Row({**E, "after": full}))
        later("broken before the answer: it is sent again, with the same id", plain("connected", GONE, "connected", "accepted m0", t=(.5, 4), more=lambda s: ids(s[0]) == ids(s[1]) == ["m0"]), Row({**E, "after": takes(1)}, {**E, "after": full}))
        later("only those without an answer are sent again", plain("connected", GONE, "connected", "accepted m0,m1,m2", more=lambda s: ids(s[1]) == ["m0", "m2"]), Row({**E, "after": takes(3, ack(2))}, {**E, "after": takes(2, ack(2, True), then=Server.rest)}), size=3)
        later("one was refused before it broke", plain("connected", GONE, "connected", "left refused=m1 unknown= RabbitMQ could not take it", more=lambda s: ids(s[1]) == ["m0"]), Row({**E, "after": takes(2, nack(2))}, {**E, "after": full}), size=2)
        later("not again if RabbitMQ did not like it", lambda out, c, s, r: seen([x for x in lines(out) if x not in ENDS]) == (["broken 406 no", "connected"], ["left refused= unknown=m0 406 no"]) and c == 0 and r.wrong is None and len(r.servers) == 2, Row({**E, "after": takes(1, close_channel(406, b"no"), then=lambda s: s.wants(20, 41, 1))}, E), tenths=20)
        later("RabbitMQ is stopped while it has a message", plain("connected", "broken 320 stop", "connected", "accepted m0"), Row({**E, "after": takes(1, close(320, b"stop"), then=Server.heard)}, {**E, "after": full}))
        later("no answer, and then no connection", lambda out, c, s, r: "left refused= unknown=m0 " in out and c == 0 and 3 <= s <= 9, Row({**E, "after": takes(1)}), seconds=3)
        later("never sent", lambda out, c, s, r: "left refused=m0 unknown= there is no connection to RabbitMQ" in out and "connected" not in out.replace("the server has ended the connection", "") and c == 0 and 2 <= s <= 6, Row(closed=60), seconds=2)
        for code, words in ((403, b"ACCESS_REFUSED"), (530, b"NOT_ALLOWED")): later(f"never right: {code}", plain(f"ended {code} {words.decode()}", code=3, t=(0, 2)), Row(dict(parts=[start(), close(code, words)])))
        later("made in another way before", plain("ended 406 PRECONDITION_FAILED", code=3, t=(0, 2)), Row(dict(parts=[start(), tune(), OPEN, close_channel(406, b"PRECONDITION_FAILED")], after=lambda s: s.wants(20, 41, 1), **E)))
        later("just being stopped", plain("broken 320 stop", "connected", "accepted m0", t=(.5, 4)), Row(dict(parts=[start(), close(320, b"stop")]), {**E, "after": full}))
        # Once all was right. So what is wrong now may be over soon.
        later("wrong only after it was right", plain("connected", GONE, "broken 403 no", "broken 404 no queue", "connected", "accepted m0", t=(2.5, 9)), Row({**E, "after": takes(1)}, dict(parts=[start(), close(403, b"no")]), dict(parts=[start(), tune(), OPEN, close_channel(404, b"no queue")], after=lambda s: s.wants(20, 41, 1), **E), {**E, "after": full}))
        later("it comes later", lambda out, c, s, r: 2 <= out.count("broken ") <= 4 and sorted(lines(out)[-4:-2]) == ["accepted m0", "connected"] and out.count("connected") == 1 and c == 0 and s < 9, Row({**E, "after": full}, closed=2))
        dead = socket.create_server(("127.0.0.1", 0)); gone = dead.getsockname()[1]; dead.close(); row = Row({**E, "after": full})
        later("the next one", lambda out, c, s, r: out.count("broken ") == 1 and "accepted m0" in out and c == 0 and s < 4, row, port=gone, others=str(row.port))
        later("silence", plain("connected", "broken the server has fallen silent", "connected", "accepted m0", t=(4, 12), more=lambda s: ids(s[1]) == ["m0"]), Row({**E, "after": takes(1, then=lambda s: s.read(1 << 20))}, {**E, "after": full}), seconds=15)
        # What was at work when it broke goes back by itself. Nothing is said about it over the next connection.
        slow = deliver(1, b"slow", properties=named(b"w1")); quick = deliver(1, b"x", properties=named(b"w2"))
        def back(s): s.put(quick); assert s.verdict() == ("ack", 1); s.put(deliver(2, b"x", again=True, properties=named(b"w1"))); s.verdicts_()
        later("a message at work", lambda out, c, s, r: sorted(lines(out)) == sorted(["connected", GONE.strip(), "connected", "gone w1", "done w2", "done w1", *ENDS]) and c == 0 and r.wrong is None and r.servers[1].verdicts == [("ack", 1), ("ack", 2), ("cancel", "0"), ("bye", None)], Row({**Q, "after": lambda s: (s.put(slow), time.sleep(.05))}, {**Q, "after": back}), queue="mail", count=0, tenths=25)
        later("the queue is removed, and made again", lambda out, c, s, r: "broken no more comes from the queue mail" in out and out.count("connected") == 2 and "done w2" in out and c == 0 and r.wrong is None and r.servers[0].asked == r.servers[1].asked, Row({**Q, "after": lambda s: (time.sleep(.1), s.put(method(60, 30, short(b"0") + b"\1", 2)), s.wants(10, 50))}, {**Q, "after": lambda s: (s.put(quick), s.verdicts_())}), queue="mail", count=0, tenths=25)
        # `leave` while it waits for the next try. By then there were two or three, since the pauses are by chance.
        later("leave between two tries", lambda out, c, s, r: out.count("broken ") in (2, 3) and set(lines(out)[-2:]) == ENDS and c == 0 and s < 2.9, Row(closed=60), count=0, tenths=20)
        for how, why in ((dict(others="", port=99999), "is not an address"),): later("nonsense in the settings", lambda out, c, s, r: TLS or (c == 3 and out.startswith("ended 0 ") and why in out and s < 2), Row(closed=1), **how)
        # The pauses become longer, but not all are the same.
        times = [[], []]
        def slam(l, t):
            while True:
                try: s, _ = l.accept(); t.append(time.monotonic()); s.close()
                except OSError: return
        class Slam:
            wrong = None
            def __init__(self, t): self.l = socket.create_server(("127.0.0.1", 0)); self.port = self.l.getsockname()[1]; threading.Thread(target=slam, args=(self.l, t), daemon=True).start()
            def end(self): self.l.close()
        for t in times: later("", None, Slam(t), count=0, tenths=160)
        for n, ok, j in jobs:
            r = j.result()
            if ok: check(n, ok(*r), (r[:3], r[3].wrong, [s.verdicts for s in getattr(r[3], "servers", [])]))
        gaps = [[b - a for a, b in zip(t, t[1:])] for t in times]; check("longer and longer pauses", all(4 <= len(g) <= 6 and all(2 ** i * .5 - .05 <= x <= 2 ** i + .5 for i, x in enumerate(g)) for g in gaps) and any(abs(a - b) > .02 for a, b in zip(*gaps)), gaps)
sys.exit(1 if failed else 0)
