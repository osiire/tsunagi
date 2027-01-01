#!/usr/bin/env python3
"""real.py [IMAGE ...]: the real Redis and Valkey in Docker, in the clear and over TLS. The images must be there already: `redis:7.0`, `redis:8.12` and `valkey/valkey:9.2` if nothing is said, all at the same time.
Not part of `tests/all.sh`. The servers can only be reached from this computer, and are gone afterwards."""
import concurrent.futures, importlib.util, os, re, socket, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + "/.."]; import build
from fake import HEAD, words
images = sys.argv[1:] or ["redis:7.0", "redis:8.12", "valkey/valkey:9.2"]; sys.argv[1:] = []
spec = importlib.util.spec_from_file_location("there", HERE + "/../rabbitmq/there.py"); there = importlib.util.module_from_spec(spec); spec.loader.exec_module(there); docker, until, Relay = there.docker, there.until, there.Relay
PASSWORD = "pen cil,=ü"; failed = 0
def command(*l): l = [x if type(x) is bytes else str(x).encode() for x in l]; return b"*%d\r\n" % len(l) + b"".join(b"$%d\r\n%s\r\n" % (len(x), x) for x in l)
def ask(port, *commands, wait=.15):
    """Whoever looks after the server. Gives all that comes within `wait` seconds after the last of it."""
    with socket.create_connection(("127.0.0.1", int(port)), 3) as s:
        s.sendall(command("HELLO", 3, "AUTH", "default", PASSWORD) + b"".join(command(*c) for c in commands)); s.settimeout(wait); b = b""
        try:
            while x := s.recv(65536): b += x
        except (TimeoutError, ConnectionError): pass
        return b
def test(d, pem, image, number):
    out = []; names = []; running = []; relays = []
    def check(n, ok, got=""):
        global failed; failed += not ok; out.append(f"{'ok  ' if ok else 'FAIL'} {n} {'' if ok else str(got)[-1500:]}")
    def up(kind, *more):
        name = f"tsunagi-redis-{os.getpid()}-{number}-{kind}"; names.append(name)
        r = docker("run", "-d", "--pull", "never", "--cpuset-cpus", there.CPUS, "--name", name, "--network", net, "-p", "127.0.0.1::6379", "-p", "127.0.0.1::6380", "-v", d + ":/c:ro", image, "valkey-server" if "valkey" in image else "redis-server", "--requirepass", PASSWORD, "--masterauth", PASSWORD, "--tls-port", "6380", "--tls-cert-file", "/c/leaf.pem", "--tls-key-file", "/c/leaf.key", "--tls-ca-cert-file", "/c/ca.pem", "--tls-auth-clients", "no", *more)
        if r.returncode: raise RuntimeError(r.stderr)
        if not alive(name): raise RuntimeError(docker("logs", name).stdout)
        return name
    def alive(name):
        def f():
            try: return b"master" in ask(there.port(6379, name))
            except (OSError, ValueError, IndexError): return False
        return until(f, 15)
    def hear(tls, port, **how):
        f = open(f"{d}/{number}-{len(running)}.txt", "w+"); p = subprocess.Popen([d + "/hear", *words(port, **{"password": PASSWORD, "beat": 1, **how})], env={"TRUST": pem, **build.names("127.0.0.1:1")} if tls else {}, stdout=f, stderr=subprocess.STDOUT)
        p.said = lambda: open(f.name).read(); running.append(p); return p
    def end(p, seconds=30):
        try: p.wait(seconds)
        except subprocess.TimeoutExpired: p.kill(); return "it hangs " + p.said(), -1
        return p.said(), p.returncode
    net = f"tsunagi-redis-{os.getpid()}-{number}"; docker("network", "create", net)
    try:
        a = up("a"); ports = [there.port(6379, a), there.port(6380, a)]; ask(ports[0], ("ACL", "SETUSER", "bob", "on", ">bob", "resetchannels", "&news", "-@all", "+hello", "+subscribe"))
        l = []
        for tls, where in ((0, ""), (1, " over TLS")):
            h = hear(tls, ports[tls], channel="out", pattern="p.*", tenths=30, name="hear"); check("connected" + where, until(lambda: "missed out" in h.said() and "missed p.*" in h.said(), 5), h.said())
            check("our name there" + where, b"name=hear" in ask(ports[0], ("CLIENT", "LIST")))
            s = hear(tls, ports[tls], count=3, size=200, tenths=1); l += [(h, s, where), (hear(tls, ports[tls], password="wrong"), "ended [WRONGPASS]", " wrong password" + where), (hear(tls, ports[tls], user="bob", password="bob", channel="secret"), "ended [NOPERM]", " not this channel" + where), (hear(tls, ports[tls], user="bob", password="bob", channel="news", tenths=25), "missed news\n", " a user who may do little" + where)]
            time.sleep(.5); ask(ports[0], ("PUBLISH", "p.1", "ü"), ("PUBLISH", "p.2", b"\xff"))
        for p, want, where in l:
            got, code = end(p)
            if type(want) is not str: s, c = end(want); check("published" + where, c == 0 and s.count("sent m") == 3, s); check("heard" + where, code == 0 and got.count("heard out: out 200") >= 3 and "heard p.*: p.1 ü" in got and "heard p.*: p.2 no text" in got and got.count("connected") == 1 and "broken" not in got, got)
            elif want.startswith("ended"): check(where, code == 3 and want in got, got)
            else: check(where, code == 0 and want in got and "broken" not in got, got)
        # The server is killed, and connections are cut. Whoever listens may miss something, but never without a word.
        relays[:] = [Relay(6379, a), Relay(6380, a)]; ears = [hear(t, relays[t].port, channel="out", tenths=200) for t in (0, 1)]; until(lambda: all("missed" in p.said() for p in ears)); mouth = hear(0, relays[0].port, count=5000, pause=1, seconds=9, tenths=1)
        time.sleep(1); ask(ports[0], ("CLIENT", "KILL", "TYPE", "pubsub")); time.sleep(3); docker("kill", a); time.sleep(.3); docker("start", a); alive(a); relays[0].to, relays[1].to = there.port(6379, a), there.port(6380, a)
        said, code = end(mouth); sent = {int(x) for x in re.findall(r"^sent m(\d+)$", said, re.M)}; check(f"it goes on to publish: {len(sent)} of 5000, {said.count('unknown m')} unknown", code == 0 and len(sent) > 4900 and said.count("\nconnected") >= 1, said[-500:])
        # When they are there again is by chance, and may be after all has been sent. So one more, as soon as both are.
        until(lambda: all(p.said().count("missed out") >= 3 for p in ears), 8); ask(relays[0].to, ("PUBLISH", "out", "m5000")); sent.add(5000)
        for p, where in zip(ears, ("", " over TLS")):
            got, code = end(p); last = -1; missed = gone = silent = 0; twice = 0
            for x in re.findall(r"^(missed out|heard out: out m\d+)$", got, re.M):
                if x == "missed out": missed += 1; free = True; continue
                n = int(x.rsplit("m", 1)[1]); between = [i for i in range(last + 1, n) if i in sent]; gone += len(between); twice += n <= last
                if between and not free: silent += len(between)
                last = n; free = False
            check(f"nothing is missed in silence{where}: {gone} gone, missed said {missed} times", code == 0 and not silent and not twice and missed >= 3 and gone > 0 and last == 5000, (silent, twice, last, got[-500:]))
        # The primary becomes a replica of another one. It keeps the connection, and says nothing.
        b = up("b"); port = there.port(6379, a); p = hear(0, port, channel="out", others=there.port(6379, b), tenths=60); until(lambda: "missed" in p.said()); t = time.monotonic(); ask(port, ("REPLICAOF", b, 6379))
        check("it notices that this is no primary any more", until(lambda: "broken this server is a replica" in p.said(), 4), p.said()); check(f"and takes the other one, after {time.monotonic() - t:.1f} s", until(lambda: p.said().count("missed out") == 2, 4), p.said()); ask(there.port(6379, b), ("PUBLISH", "out", "new")); got, code = end(p); check("and hears it", code == 0 and "heard out: out new" in got, got)
        # It stands still.
        port = there.port(6379, b); p = hear(0, port, channel="out", tenths=60); until(lambda: "missed" in p.said()); docker("pause", b); t = time.monotonic(); check("it stands still", until(lambda: "broken the server has fallen silent" in p.said(), 5) and time.monotonic() - t < 3.5, p.said()); docker("unpause", b); check("and is there again", until(lambda: p.said().count("missed out") == 2, 8), p.said()); end(p)
        # Two computers of a cluster: what one is told, those at the other hear.
        more = ["--cluster-enabled", "yes", *(["--cluster-bus-port-protected-mode", "no"] if "8.12" in image else [])]; c = [up("c", *more), up("e", *more)]; ports = [there.port(6379, x) for x in c]; ask(ports[0], ("CLUSTER", "ADDSLOTSRANGE", 0, 8000)); ask(ports[1], ("CLUSTER", "ADDSLOTSRANGE", 8001, 16383)); ip = docker("inspect", "-f", "{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}", c[1]).stdout.strip(); ask(ports[0], ("CLUSTER", "MEET", ip, 6379))
        check("the cluster", until(lambda: all(b"cluster_state:ok" in ask(x, ("CLUSTER", "INFO")) for x in ports), 20)); time.sleep(1); l = [hear(0, x, channel="out", tenths=30) for x in ports]; until(lambda: all("missed" in p.said() for p in l)); s = [end(hear(0, x, count=5, tenths=1)) for x in ports]
        for p in l: got, code = end(p); check("heard in a cluster", code == 0 and got.count("heard out: ") == 10 and all(x[0].count("sent m") == 5 for x in s), (got, s))
    except Exception as e: check("the test", False, repr(e))
    finally:
        for p in running:
            if p.poll() is None: p.kill()
        for n in names: docker("rm", "-f", "-v", n)
        docker("network", "rm", net)
    return image, out
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        pem = there.certificate(d); ok, out = build.build(d, "hear", open(HERE + "/Hear.lean").read(), HEAD); print("ok   the program" if ok else "FAIL the program " + out)
        if not ok: sys.exit(1)
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            for image, out in pool.map(lambda x: test(d, pem, x[1], x[0]), enumerate(images)): print(image, *("    " + l for l in out), sep="\n", flush=True)
    sys.exit(1 if failed else 0)
