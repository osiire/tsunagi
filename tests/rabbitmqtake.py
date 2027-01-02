#!/usr/bin/env python3
"""rabbitmqtake.py [tls]: messages from RabbitMQ, and what is said of them, against a server that is made here. `tests/rabbitmq/realtake.py` does the same with the real one."""
import concurrent.futures, os, random, struct, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + "/rabbitmq"); import build, fake
from fake import *
TLS = sys.argv[1:] == ["tls"]; failed = 0
HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def take(d, workers=1, tenths=3, drain=3, queues="mail:20:20:yes:a.#", **how):
    l = [q.split(":") for q in queues.split(",")]; s = Server(exchanges=1, queues=[(q[3] == "yes", int(q[4] != "")) for q in l], **how); t = time.monotonic()
    try: r = subprocess.run([d + "/take", "127.0.0.1", str(s.port), "ann", "secret", queues, str(workers), str(tenths), str(drain)], env={"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}, capture_output=True, text=True, timeout=50); out = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired: out = "it hangs", -1
    t = time.monotonic() - t; s.end(); return *out, t, s
def gives(*l, then=Server.verdicts_): return lambda s: (s.put(b"".join(l)), then(s))
def named(id): return struct.pack("!H", 0x80) + short(id)
def table(**l): return long(b"".join(short(k.encode()) + v for k, v in l.items()))
def text(b): return b"S" + long(b)
END = "drained\nclosed\n"
with tempfile.TemporaryDirectory() as d:
    if TLS: fake.certificate(d)
    ok, out = build.build(d, "take", open(HERE + "/rabbitmq/Take.lean").read(), HEAD); check("the program", ok and "warning" not in out, out)
    if not ok: sys.exit(1)
    out, code, t, s = take(d, queues="mail:7:9:yes:a.#,old:20:20:no:", after=gives(deliver(1, b"x", properties=named(b"m1"))))
    check("one message", (out, code, s.wrong) == ("got m1 mail shop a.b new 0 1 \nsaid m1\n" + END, 0, None) and s.verdicts == [("ack", 1), ("cancel", "0"), ("cancel", "1"), ("bye", None)], (out, code, s.verdicts, s.wrong))
    if not TLS:
        want = [[b"\0\0" + short(b"mail.dead") + b"\2" + long(short(b"x-queue-type") + text(b"quorum") + short(b"x-delivery-limit") + b"l" + b"\xff" * 8),
            b"\0\0" + short(b"mail") + b"\2" + long(short(b"x-queue-type") + text(b"quorum") + short(b"x-delivery-limit") + b"l" + struct.pack("!q", 9) + short(b"x-dead-letter-exchange") + text(b"") + short(b"x-dead-letter-routing-key") + text(b"mail.dead") + short(b"x-dead-letter-strategy") + text(b"at-least-once") + short(b"x-overflow") + text(b"reject-publish")),
            b"\0\0" + short(b"mail") + short(b"shop") + short(b"a.#") + b"\0" + bytes(4)], [b"\0\0" + short(b"old") + b"\3" + bytes(4)]]
        check("the queues", s.asked == want, s.asked); check("how many at once", s.joins == [(struct.pack("!IHB", 0, 7, 0), b"\0\0" + short(b"mail") + short(b"0") + b"\0" + bytes(4)), (struct.pack("!IHB", 0, 20, 0), b"\0\0" + short(b"old") + short(b"1") + b"\0" + bytes(4))], s.joins)
    out, code, t, s = take(d, queues="mail:20:3:yes::5", parts=[start(about=short(b"version") + text(b"4.3.0-rc.1"))], after=Server.verdicts_); check("a queue with a wait", code == 0 and s.asked[0][1].endswith(short(b"x-delayed-retry-type") + text(b"failed") + short(b"x-delayed-retry-min") + b"l" + struct.pack("!q", 5000) + short(b"x-delayed-retry-max") + b"l" + struct.pack("!q", 60000)), (out, s.wrong))
    for v in (b"4.2.9", b"3.13.7", b"", b"x"): out, code, t, s = take(d, queues="mail:20:3:yes::5", parts=[start(about=short(b"version") + text(v))]); check(f"no such wait with {v}", (out, code) == (f"ended 0 mail: retryAfter needs RabbitMQ 4.3, and this is {v.decode()}\n", 3), out)
    if not TLS:
        example = open(build.ROOT + "/rabbitmq/README.md").read().split("```lean\n")[2].split("```")[0]; ok, out = build.check(d, "readme", example, HEAD + "tsu function sendMail -> ok | later | nonsense := ok\n"); check("the example in the README", ok and "warning" not in out, out)
    wrong = (("mail:0:3:yes:", "mail: atOnce is between 1 and 65535"), ("mail:65536:3:yes:", "mail: atOnce is between 1 and 65535"), ("mail:1:0:yes:", "mail: failures is at least 1"), ("mail:1:1:yes::61", "mail: retryAfter is more than retryMost"), (":1:1:yes:", "a queue needs a name"), ("mail:1:1:yes:,mail:1:1:yes:", "a queue is there twice"), ("mail:1:1:yes:nowhere", "mail: the exchange nowhere is not in Server.exchanges"), ("m" * 256 + ":1:1:no:", "a name or an argument of an exchange or a queue is too long"))
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        for (q, why), (out, code, t, s) in zip(wrong, pool.map(lambda w: take(d, queues=w[0]), wrong)): check("refused before we connect: " + why, (out, code) == (f"failed {why}\n", 4), out)
    jobs = {}
    with concurrent.futures.ThreadPoolExecutor(24) as pool:
        def later(name, want, verdicts=None, code=0, t=(0, 9), **how): jobs[name] = want, verdicts, code, t, pool.submit(take, d, **how)
        bye = [("cancel", "0"), ("bye", None)]
        later("three verdicts, in their order", "".join(f"got m{i} mail shop a.b new 0 {n} \nsaid m{i}\n" for i, n in ((1, 5), (2, 6), (3, 8))) + END, [("ack", 1), ("nack", 2), ("reject", 3)] + bye, after=gives(*[deliver(i, b, properties=named(b"m%d" % i)) for i, b in ((1, b"0 ack"), (2, b"0 nack"), (3, b"0 reject"))]))
        every = struct.pack("!H", 0xfffc) + short(b"text/x") + short(b"gzip") + table(**{"x-delivery-count": b"l" + struct.pack("!q", 4), "n": text(b"v")}) + b"\2\x09" + short(b"c") + short(b"r") + short(b"60000") + short(b"m1") + struct.pack("!Q", 99) + short(b"kind") + short(b"ann") + short(b"app") + short(b"cluster")
        later("all beside the body", "got m1 mail shop a.b again 4 1 text/x|gzip|c|r|kind|99|x-delivery-count=4,n=v\nsaid m1\n" + END, after=gives(deliver(1, b"x", again=True, properties=every)))
        later("nothing beside it", "got  mail shop a.b new 0 0 \nsaid \n" + END, after=gives(deliver(1, b"")))
        later("in pieces, with other words between them", "got m1 mail shop a.b new 0 1000 \nsaid m1\n" + END, after=gives(deliver(1, b"y" * 1000, properties=named(b"m1"), most=7, between=BEAT + method(10, 60, short(b"x")) + method(10, 61))))
        later("byte by byte", "got m1 mail shop a.b new 0 40 \nsaid m1\n" + END, slices=True, after=gives(deliver(1, b"y" * 40, properties=named(b"m1"), most=7)), tenths=10)
        later("from the right queue", "".join(sorted(["got m1 other shop a.b new 0 1 \n", "said m1\n", "got m2 mail shop a.b new 0 1 \n", "said m2\n"])) + END, queues="mail:20:20:yes:a,other:20:20:yes:b", after=gives(deliver(1, b"x", mark=b"1", properties=named(b"m1")), deliver(2, b"x", properties=named(b"m2"))))
        def early(s): s.put(deliver(1, b"x", properties=named(b"m1"))); assert s.verdict() == ("ack", 1); time.sleep(.2)
        later("before all queues are there", "got m1 mail shop a.b new 0 1 \nsaid m1\n" + END, [("ack", 1), ("cancel", "0"), ("cancel", "1"), ("bye", None)], queues="mail:20:20:yes:a,other:20:20:yes:b", early=early, after=Server.verdicts_)
        # Two at work, and three that nobody has taken: these go back at once, and so does one that was still on the way.
        slow = [deliver(i, b"900 ack", properties=named(b"m%d" % i)) for i in range(1, 6)]
        def on_the_way(s):
            s.put(b"".join(slow)); assert s.verdict() == ("cancel", "0"); s.put(deliver(6, b"x", properties=named(b"m6"))); s.verdicts_()
        later("drained", "".join(f"got m{i} mail shop a.b new 0 7 \n" for i in (1, 2)) + "said m1\nsaid m2\n" + END, [("cancel", "0"), ("back", 3), ("back", 4), ("back", 5), ("back", 6), ("ack", 1), ("ack", 2), ("bye", None)], workers=2, after=on_the_way, t=(.8, 3))
        later("not drained in time", "got m1 mail shop a.b new 0 9 \nlate 1\nclosed\n", bye, drain=1, after=gives(deliver(1, b"60000 ack", properties=named(b"m1"))), t=(1.2, 4))
        gone = "the other side broke off" if TLS else "the server has ended the connection"
        later("the connection breaks meanwhile", f"got m1 mail shop a.b new 0 7 \nfailed {gone}\ngone m1\n", code=4, tenths=50, after=gives(deliver(1, b"200 ack", properties=named(b"m1")), then=lambda s: time.sleep(.1)))
        later("the queue is gone", "ended 0 no more comes from the queue mail: it was removed, or a message was worked on for too long\n", code=3, tenths=50, after=gives(method(60, 30, short(b"0") + b"\1", 2), then=Server.rest))
        later("a wrong word", "ended 406 PRECONDITION_FAILED\n", code=3, tenths=50, after=gives(close_channel(406, b"PRECONDITION_FAILED").replace(b"\1\0\1", b"\1\0\2", 1), then=lambda s: (s.wants(20, 41, 2), Server.rest(s))))
        odd = "failed the server does not speak as RabbitMQ does\n"; one = deliver(1, b"abc"); head = method(60, 60, short(b"0") + bytes(9) + short(b"") + short(b""), 2)
        for n, b in (("a piece of nothing", frame(3, b"x", 2)), ("a head of nothing", frame(2, struct.pack("!HHQH", 60, 0, 1, 0), 2)), ("one within another", head + one), ("for nobody", deliver(1, b"x", mark=b"7")), ("longer than it says", deliver(1, b"abc", size=2)), ("endless", deliver(1, b"", size=1 << 40)), ("another class", head + frame(2, struct.pack("!HHQH", 10, 0, 1, 0), 2)), ("beside it is less than it says", head + frame(2, struct.pack("!HHQH", 60, 0, 1, 0x80) + b"\5a", 2)), ("more flags", head + frame(2, struct.pack("!HHQHH", 60, 0, 1, 1, 0), 2)), ("a cut delivery", frame(1, struct.pack("!HH", 60, 60) + b"\x010", 2))):
            later("nonsense: " + n, odd, code=4, tenths=50, after=gives(b, then=lambda s: None))
        for n, (want, verdicts, code, (low, high), j) in jobs.items():
            out, c, t, s = j.result()
            if n == "from the right queue": out = "".join(sorted(out[:-len(END)].splitlines(True))) + out[-len(END):]
            # Who has answered a message may come to say so only when another task has already said that all is answered.
            if n == "drained": l = out.splitlines(True); out = "".join(sorted(x for x in l[:-1] if x != "drained\n")) + "drained\n" * l.count("drained\n") + "".join(l[-1:])
            check(n, (out, c) == (want, code) and low <= t <= high and s.wrong is None and (verdicts is None or (sorted(s.verdicts, key=str) == sorted(verdicts, key=str) if n == "drained" else s.verdicts == verdicts)), (out, c, t, s.wrong, s.verdicts))
        # Many at once: each gets just what it asks for, and just once.
        def chance(seed):
            r = random.Random(seed); n = r.randrange(1, 60); words = [r.choice(["ack", "nack", "reject"]) for _ in range(n)]; b = b"".join(deliver(i + 1, b"%d %s" % (r.randrange(0, 30), w.encode()), properties=named(b"m%d" % i), most=r.randrange(1, 9)) for i, w in enumerate(words))
            out, code, t, s = take(d, workers=r.randrange(1, 9), tenths=20, after=gives(b)); return code == 0 and s.wrong is None and sorted(s.verdicts[:-2], key=lambda v: v[1]) == [(w, i + 1) for i, w in enumerate(words)] or (seed, out[-200:], s.wrong, s.verdicts)
        bad = [x for x in pool.map(chance, range(60)) if x is not True]; check("60 by chance", not bad, bad[:3])
        whole = deliver(1, b"0 nack", properties=every); bad = [(n, x[:3], x[3].wrong) for n, x in zip(range(len(whole)), pool.map(lambda n: take(d, tenths=2, after=gives(whole[:n] + bytes([whole[n] ^ 1]) + whole[n + 1:], then=lambda s: time.sleep(.6))), range(len(whole)))) if x[1] not in (0, 3, 4) or x[2] > 9]; check("each byte wrong", not bad, bad[:3])
        out, code, t, s = take(d, workers=4, tenths=40, after=gives(*[deliver(i, b"x", properties=named(b"m%d" % i)) for i in range(1, 5001)])); check("5000 at once", code == 0 and sorted(v[1] for v in s.verdicts[:-2]) == list(range(1, 5001)), (out[-300:], len(s.verdicts)))
sys.exit(1 if failed else 0)
