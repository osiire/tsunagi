#!/usr/bin/env python3
"""redis.py [tls]: the connection to Redis, what is heard and what is published, against a server that is made here. `tests/redis/real.py` does it with the real one."""
import concurrent.futures, os, re, socket, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE + "/redis", HERE]; import build, fake
from fake import *
TLS = sys.argv[1:] == ["tls"]; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
def hear(d, row, port=None, **how):
    t = time.monotonic()
    try: r = subprocess.run([d + "/hear", *words(port or row.port, **how)], env={"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}, capture_output=True, text=True, timeout=40); out = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired: out = "it hangs", -1
    t = time.monotonic() - t; row.end(); return *out, t, row
def told(l):
    """What was heard, what was sent, and all else. Three tasks say it, so only within each of them is there an order."""
    who = lambda x: 0 if x.startswith(("missed ", "heard ", "no more")) else 1 if x.startswith(("sent ", "refused ")) else 2; return [[x for x in l if who(x) == n] for n in range(3)]
GONE = "broken " + ("the other side broke off" if TLS else "the server has ended the connection"); UP = "connected 8.0.0"
def leave(s): raise Gone
def then(*l):
    def go(s):
        for x in l: x(s) if callable(x) else time.sleep(x) if type(x) in (int, float) else s.put(x)
    return go
with tempfile.TemporaryDirectory() as d:
    if TLS: fake.certificate(d)
    ok, out = build.build(d, "hear", open(HERE + "/redis/Hear.lean").read(), HEAD); check("the program", ok and "warning" not in out, out)
    if not ok: sys.exit(1)
    if not TLS:
        for i, example in enumerate(re.findall(r"^( *)```lean\n(.*?)^ *```", open(build.ROOT + "/redis/README.md").read(), re.M | re.S)): text = "".join(l[len(example[0]):] for l in example[1].splitlines(True)); ok, out = build.check(d, f"readme{i}", text, "" if text.startswith("module") else HEAD.replace("TsunagiRedis.Tls", "Tsunagi.Log")); check(f"example {i + 1} in the README", ok and "warning" not in out, out)
    jobs = []
    with concurrent.futures.ThreadPoolExecutor(16) as pool:
        def later(n, ok, row, **how): jobs.append((n, ok, pool.submit(hear, d, row, **how)))
        def plain(*want, code=0, t=(0, 6), more=lambda s: True, ends=("no more", "closed")): return lambda out, c, s, r: told(out.strip().split("\n")) == told([*want, *(ends if code == 0 else ())]) and c == code and t[0] <= s <= t[1] and r.wrong is None and more(r.servers)
        A = dict(channel="a"); m = [message(b"a", b"x%d" % i) for i in range(9)]
        later("heard", plain(UP, "missed a", "heard a: a x0", "heard a: a x1", more=lambda s: s[0].got == [[b"HELLO", b"3", b"AUTH", b"default", b"secret", b"SETNAME", b"hear"], [b"SUBSCRIBE", b"a"]]), Row(dict(after=then(m[0] + m[1]))), **A)
        later("no password, no name", plain(UP, ends=("closed",), more=lambda s: s[0].got == [[b"HELLO", b"3"]]), Row({}), password="", name="")
        # The confirmation of the second one comes after a message for the first.
        later("byte by byte", lambda out, c, s, r: sorted(out.strip().split("\n")) == sorted([UP, "missed a", "missed p*", "heard a: a x0", "heard a: a x1", "heard p*: p1 yes", "no more", "no more", "closed"]) and out.index("missed a") < out.index("x0") and out.index("missed p") < out.index("p1") and c == 0 and r.wrong is None and r.servers[0].got[1:] == [[b"SUBSCRIBE", b"a"], [b"PSUBSCRIBE", b"p*"]], Row(dict(slices=True, joined=b"", after=then(push(b"subscribe", b"a", 1) + m[0] + push(b"psubscribe", b"p*", 2) + m[1] + pmessage(b"p*", b"p1", b"yes")))), pattern="p*", tenths=8, **A)
        later("something new that nobody asked for", plain(UP, "missed a", "heard a: a x0"), Row(dict(after=then(push(b"invalidate", b"k") + push(b"future", 7) + m[0]))), **A)
        later("published", plain(UP, "sent m0", "sent m1", ends=("closed",), more=lambda s: s[0].got[1:] == [[b"PUBLISH", b"out", b"m0"], [b"PUBLISH", b"out", b"m1"]]), Row({}), count=2)
        later("Redis says no", plain(UP, "sent m0", "refused m1 NOPERM not you", "sent m2", ends=("closed",)), Row(dict(answer=lambda s, n: b"-NOPERM not you\r\n" if n == 2 else b":0\r\n")), count=3)
        later("a message before the answer", lambda out, c, s, r: out.count("sent m") == 3 and out.count("heard a: a x0") == 3 and c == 0 and r.wrong is None, Row(dict(answer=lambda s, n: m[0] + b":1\r\n")), count=3, **A)
        later("too long to publish", lambda out, c, s, r: "refused m0 the message is too long, see Server.messageMost" in out and c == 0 and not r.servers[0].published, Row({}), count=1, size=101, most=100)
        # It breaks. What waits is not lost, and whoever listens hears that something may be.
        later("broken and there again", plain(UP, "missed a", "heard a: a x0", GONE, UP, "missed a", "heard a: a x1", more=lambda s: s[1].got == s[0].got, t=(.5, 4)), Row(dict(after=then(m[0], .1, leave)), dict(after=then(m[1]))), tenths=22, **A)
        later("taken only after it broke", lambda out, c, s, r: [l for l in out.split("\n") if l[:5] in ("misse", "heard")] == ["missed a", "heard a: a x0", "missed a", "heard a: a x1"] and c == 0, Row(dict(after=then(m[0], .1, leave)), dict(after=then(m[1]))), wait=2000, tenths=25, **A)
        later("broken before the answer: it is not sent again", lambda out, c, s, r: "unknown m0 " + GONE[7:] in out and "sent m1" in out and c == 0 and [x.published for x in r.servers] == [["m0"], ["m1"]], Row(dict(answer=lambda s, n: leave(s)), {}), count=2)
        later("no answer", lambda out, c, s, r: "unknown m0 Redis has not answered in time" in out and "sent m1" in out and c == 0 and .9 < s < 4, Row(dict(answer=lambda s, n: b"" if n == 1 else b":0\r\n:0\r\n")), count=2, seconds=1)
        later("never a connection", lambda out, c, s, r: "refused m0 there is no connection to Redis" in out and "connected" not in out and c == 0 and .9 < s < 4, Row(closed=30), count=1, seconds=1)
        # The fourth try is after 3.5 to 7 seconds, and the fifth 4 to 8 later. So this is between the two.
        later("leave while it waits to try again", lambda out, c, s, r: out.strip().endswith("closed") and c == 0 and 7.2 <= s < 7.9, Row(closed=30), tenths=72)
        later("it comes later", lambda out, c, s, r: 1 <= out.count("broken ") <= 3 and "sent m0" in out and c == 0 and s < 8, Row({}, closed=1.2), count=1, seconds=9)
        # A primary that has become a replica says nothing by itself.
        later("no longer the primary", plain(UP, "missed a", "broken this server is a replica, and not the primary", UP, "missed a", t=(1.4, 5)), Row(dict(role=b"replica", turns=1), {}), beat=1, tenths=24, **A)
        # One task sends, and another says that the connection is there. Either may be first.
        replica = Row(*[dict(hello=about(b"slave"))] * 3); primary = Row({})
        later("the next one is the primary", lambda out, c, s, r: out.strip().split("\n") in [["broken this server is a replica, and not the primary", *l, "closed"] for l in ([UP, "sent m0"], ["sent m0", UP])] and c == 0 and s < 4, primary, port=replica.port, others=str(primary.port), count=1)
        later("it asks each second", lambda out, c, s, r: c == 0 and out.count("connected") == 1 and "broken" not in out and 3 <= r.servers[0].hellos <= 5, Row({}), beat=1, tenths=34)
        later("silence", plain(UP, "missed a", "broken the server has fallen silent", UP, "missed a", t=(2.4, 7)), Row(dict(silent=True), {}), beat=1, tenths=36, **A)
        # What will never be right ends it at once, and what may be over soon does not.
        for text, code in (("WRONGPASS invalid", "WRONGPASS"), ("NOAUTH needed", "NOAUTH"), ("NOPROTO no", "NOPROTO"), ("ERR unknown command 'HELLO'", "ERR")): later("never right: " + code, plain(f"ended [{code}] {text}", code=3, t=(0, 2)), Row(dict(hello=f"-{text}\r\n".encode())))
        later("not this channel", plain("ended [NOPERM] NOPERM no channel", code=3, t=(0, 2)), Row(dict(joined=b"-NOPERM no channel\r\n")), **A)
        for text in ("LOADING it reads", "ERR max number of clients reached", "MASTERDOWN no"): later("soon over: " + text, plain("broken " + text, UP, ends=("closed",), t=(.5, 4)), Row(dict(hello=f"-{text}\r\n".encode()), {}), tenths=15)
        later("wrong only after it was right", plain(UP, "missed a", GONE, "broken WRONGPASS no", UP, "missed a", t=(1.4, 6)), Row(dict(after=then(.1, leave)), dict(hello=b"-WRONGPASS no\r\n"), {}), tenths=40, **A)
        # Nonsense.
        for n, b in (("no Redis", b"HTTP/1.1 400 Bad Request\r\n\r\n"), ("RESP2", about(proto=2)), ("no length", b"$x\r\n"), ("a list", b"*1\r\n:1\r\n"), ("too deep", b"*1\r\n" * 50 + b":1\r\n")): later("nonsense: " + n, plain("broken the server does not speak as Redis does", UP, ends=("closed",)), Row(dict(hello=b), {}), tenths=15)
        later("an answer to nothing", plain(UP, "missed a", "broken the server does not speak as Redis does", UP, "missed a"), Row(dict(after=then(.1, b":1\r\n")), {}), tenths=17, **A)
        later("a message that is too large", plain(UP, "missed a", "broken a message has more than 1000 bytes, see Server.messageMost", UP, "missed a"), Row(dict(after=then(.1, message(b"a", b"x" * 1001))), {}), most=1000, tenths=17, **A)
        later("one that just fits", plain(UP, "missed a", "heard a: a 1000000"), Row(dict(after=then(message(b"a", b"x" * 1000000)))), most=1000000, tenths=6, **A)
        # Too much waits: 100 bytes and the name are counted with each. The last ones are still there, and `missed` is before them.
        later("too much", lambda out, c, s, r: [l for l in out.split("\n") if l[:5] in ("misse", "heard")] == ["missed a", "heard a: a x6", "heard a: a x7", "heard a: a x8"] and c == 0, Row(dict(after=then(b"".join(m)))), keep=310, wait=300, tenths=6, **A)
        for n, how, why in (("a channel twice", dict(channel="a,a"), "is there twice"), ("a channel and a pattern", dict(channel="a", pattern="a"), "is there twice"), ("a name with a space", dict(name="a b"), "the name of the connection"), ("no heartbeat", dict(beat=0), "a heartbeat is"), ("another computer", dict(port=99999), "is not an address")): later("settings: " + n, lambda out, c, s, r, why=why, n=n: n == "another computer" and TLS or c == 3 and out.startswith("ended [] ") and why in out and s < 2, Row(closed=1), **how)
        for n, ok, j in jobs: r = j.result(); check(n, ok(*r), (r[:3], r[3].wrong, [(s.got, s.published) for s in r[3].servers]))
        replica.l.close()
sys.exit(1 if failed else 0)
