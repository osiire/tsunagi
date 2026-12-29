#!/usr/bin/env python3
"""rabbitmqsend.py [tls]: messages for RabbitMQ, and what is said of them, against a server that is made here. `tests/rabbitmq/real.py` does the same with the real one."""
import concurrent.futures, os, random, struct, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + "/rabbitmq"); import build, fake
from fake import *
TLS = sys.argv[1:] == ["tls"]; failed = 0
HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def send(d, *steps, seconds=3, exchanges="shop:topic:yes", **how):
    how.setdefault("exchanges", len([x for x in exchanges.split(",") if x])); s = Server(**how); t = time.monotonic(); steps = ["\t".join(map(str, x)) for x in steps]
    try: r = subprocess.run([d + "/send", "127.0.0.1", str(s.port), "ann", "secret", exchanges, str(seconds), *steps], env={"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}, capture_output=True, text=True, timeout=50); out = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired: out = "it hangs", -1
    t = time.monotonic() - t; s.end(); return *out, t, s
def takes(n, *answers, then=Server.rest):
    """Takes `n` messages, says `answers`, and goes on."""
    def go(s):
        s.messages = getattr(s, "messages", []) + [s.message() for _ in range(n)]; s.put(b"".join(answers)); then(s)
    return go
def each(s):
    """Takes all, and says yes to each, until the goodbye."""
    n = 0; s.messages = []
    while True:
        try: m = s.message()
        except AssertionError as e:
            if e.args and e.args[0][:4] == b"\0\x0a\0\x32": s.put(CLOSE_OK); return
            raise
        n += 1; s.messages.append(m); s.put(ack(n))
ONE = ("one", "shop", "a.b", "m1", "hello"); goes = lambda s: None
with tempfile.TemporaryDirectory() as d:
    if TLS: fake.certificate(d)
    ok, out = build.build(d, "send", open(HERE + "/rabbitmq/Send.lean").read(), HEAD); check("the program", ok and "warning" not in out, out)
    if not ok: sys.exit(1)
    out, code, t, s = send(d, ONE, after=takes(1, ack(1))); check("one message", (out, code, s.wrong) == ("accepted\nclosed\n", 0, None), (out, code, s.wrong))
    check("as it came", s.messages == [("shop", "a.b", struct.pack("!H", 0x1080) + b"\2" + short(b"m1"), b"hello", [17 + 1, 5])] or s.messages[0][:4] == ("shop", "a.b", struct.pack("!H", 0x1080) + b"\2" + short(b"m1"), b"hello"), s.messages)
    out, code, t, s = send(d, ONE, exchanges="shop:topic:yes,old:fanout:no", after=takes(1, ack(1))); check("exchanges", s.made == [b"\0\0" + short(b"shop") + short(b"topic") + b"\2" + bytes(4), b"\0\0" + short(b"old") + short(b"fanout") + b"\3" + bytes(4)], s.made)
    # Bodies in frames, with the smallest ones that there may be.
    sizes = [0, 1, 4088, 4089, 8176, 10000]; out, code, t, s = send(d, *[("many", "shop", "k", f"s{n}-", 1, n) for n in sizes], parts=[start(), tune(size=4096)], after=each)
    check("in frames", out == "all accepted\n" * 6 + "closed\n" and [len(m[3]) for m in s.messages] == sizes and all(m[3] == bytes(i % 251 for i in range(len(m[3]))) for m in s.messages) and [m[4][1:] for m in s.messages] == [[], [1], [4088], [4088, 1], [4088, 4088], [4088, 4088, 1824]], (out, [m[4] for m in s.messages]))
    many = ("many", "shop", "k", "m", 10, 5); jobs = {}
    with concurrent.futures.ThreadPoolExecutor(24) as pool:
        def later(name, want, *steps, code=0, t=(0, 9), wrong=None, **how): jobs[name] = want, code, t, wrong, pool.submit(send, d, *steps, **how)
        later("all with one word", "all accepted\nclosed\n", many, after=takes(10, ack(10, True))); later("with 0, which means all", "all accepted\nclosed\n", many, after=takes(10, ack(0, True)))
        later("in another order", "all accepted\nclosed\n", many, after=takes(10, *[ack(n) for n in range(10, 0, -1)])); later("byte by byte", "all accepted\nclosed\n", many, after=takes(10, ack(7, True), ack(9), ack(8), ack(10)), slices=True)
        later("some not", "left refused=m2,m4 unknown= RabbitMQ could not take it\nclosed\n", many, after=takes(10, ack(2, True), nack(3), ack(4), nack(5), ack(10, True))); later("one not", "refused RabbitMQ could not take it\nclosed\n", ONE, after=takes(1, nack(1)))
        later("the first word counts", "left refused=m0 unknown= RabbitMQ could not take it\nclosed\n", many, after=takes(10, nack(1), ack(1), ack(10, True)))
        gone = "the other side broke off" if TLS else "the server has ended the connection"
        later("the end before all is said", f"left refused= unknown=m3,m4,m5,m6,m7,m8,m9 {gone}\nfailed {gone}\n", many, code=4, after=takes(10, ack(3, True), then=goes)); later("the end before anything is said", f"unknown {gone}\nfailed {gone}\n", ONE, code=4, after=takes(1, then=goes))
        later("no answer", "unknown RabbitMQ has not answered in time\nclosed\n", ONE, t=(2.8, 6), after=takes(1))
        later("an answer that is too late", "unknown RabbitMQ has not answered in time\naccepted\nclosed\n", ONE, ("pause", 500), ONE, seconds=1, after=lambda s: (s.message(), time.sleep(1.2), s.put(ack(1)), takes(1, ack(2))(s)))
        odd = "the server does not speak as RabbitMQ does"
        for n, b in (("for a message that was never sent", ack(2)), ("for none", ack(0)), ("that is cut", method(60, 80, bytes(8), 1))): later("an answer " + n, f"unknown {odd}\nfailed {odd}\n", ONE, code=4, after=takes(1, b))
        blocked = method(10, 60, short(b"low on disk"))
        later("blocked", "refused RabbitMQ takes nothing for now: low on disk\nclosed\n", ("pause", 300), ONE, seconds=1, t=(1.2, 4), after=says(blocked)); later("and not any more", "accepted\nclosed\n", ("pause", 300), ONE, after=says(blocked, 0, says(method(10, 61), 1, takes(1, ack(1)))), t=(.9, 3))
        later("no such exchange here", "refused the exchange other is not in Server.exchanges\naccepted\nclosed\n", ("one", "other", "k", "x", "y"), ONE, after=takes(1, ack(1))); later("straight to a queue", "accepted\nclosed\n", ("one", "", "queue", "x", "y"), exchanges="", after=takes(1, ack(1)))
        later("a key that is too long", "refused the key is longer than 255 bytes\naccepted\nclosed\n", ("one", "shop", "k" * 256, "x", "y"), ONE, after=takes(1, ack(1)))
        later("too large", "left refused=big0 unknown= a message of 16777217 bytes, and no more than 16777216 are allowed\naccepted\nclosed\n", ("many", "shop", "k", "big", 1, 16777217), ONE, after=takes(1, ack(1)))
        later("another kind of exchange", "refused there is no connection to RabbitMQ\n", ONE, code=3, seconds=2, parts=[start(), tune(), OPEN, made() + close_channel(406, b"PRECONDITION_FAILED")], after=lambda s: s.wants(20, 41, 1), wrong=None)
        later("the exchange is gone", "unknown 404 NOT_FOUND\nended 404 NOT_FOUND\n", ONE, code=3, after=takes(1, close_channel(404, b"NOT_FOUND"), then=lambda s: (s.wants(20, 41, 1), Server.rest(s))))
        later("none at all", "all accepted\nclosed\n", ("many", "shop", "k", "m", 0, 5)); later("many tasks", "tasks done\nclosed\n", ("tasks", 50, 20), after=each)
        # The task that sends and the one with the connection speak in any order.
        for n, (want, code, (low, high), wrong, j) in jobs.items():
            out, c, t, s = j.result()
            if n == "another kind of exchange": want = "ended 406 PRECONDITION_FAILED\n" + want
            check(n, (sorted(out.split("\n")), c) == (sorted(want.split("\n")), code) and low <= t <= high and s.wrong == wrong, (out, c, t, s.wrong))
            if n == "many tasks": check("each once", len({m[2] for m in s.messages}) == len(s.messages) == 1000, len(s.messages))
        # Whatever is said, in whatever order, and wherever it ends: each message has the fate that we work out here.
        def chance(seed):
            r = random.Random(seed); n = r.randrange(1, 25); fate = ["unknown"] * n; words = []
            for _ in range(r.randrange(0, 20)):
                tag = r.randrange(1, n + 1); multiple = r.random() < .3; yes = r.random() < .6; words.append((ack if yes else nack)(tag, multiple))
                for i in range(0 if multiple else tag - 1, tag):
                    if fate[i] == "unknown": fate[i] = "accepted" if yes else "refused"
            out, code, t, s = send(d, ("many", "shop", "k", "m", n, 3), after=takes(n, *words, then=goes)); of = lambda f: ",".join(f"m{i}" for i in range(n) if fate[i] == f)
            want = "all accepted\n" if set(fate) == {"accepted"} else f"left refused={of('refused')} unknown={of('unknown')} "; return any((l + "\n").startswith(want) for l in out.split("\n")) and code in (0, 4) or (seed, out, want)
        bad = [x for x in pool.map(chance, range(150)) if x is not True]; check("150 by chance", not bad, bad[:3])
    # RabbitMQ takes nothing for a while in the middle of much: what we have not sent waits, and we hear that it is still there.
    def slowly(s):
        for _ in range(12): time.sleep(1); s.put(BEAT)
        takes(20, ack(20, True))(s)
    # Together, as both take long.
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        a = pool.submit(send, d, ("many", "shop", "k", "m", 20, 2000000), seconds=30, after=slowly); b = pool.submit(send, d, ("many", "shop", "k", "m", 30000, 100), seconds=30, after=takes(30000, ack(30000, True)))
        out, code, t, s = a.result(); check("slow for longer than a heartbeat", (out, code) == ("all accepted\nclosed\n", 0) and s.wrong is None, (out[-300:], t, s.wrong))
        out, code, t, s = b.result(); check("30000 at once", (out, code) == ("all accepted\nclosed\n", 0) and t < 10, (out[-300:], t)); print(f"    {t:.1f} s")
sys.exit(1 if failed else 0)
