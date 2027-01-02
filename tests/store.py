#!/usr/bin/env python3
"""store.py EXECUTABLE PORT: the database. What it says ok to must be there after kill -9 at any moment."""
import os, random, resource, signal, socket, subprocess, sys, tempfile, threading, time
# A mistake here must not take all memory of the computer. In a release each cell reserves 64 GB of addresses, without using them.
if not os.environ.get("BOOST"): resource.setrlimit(resource.RLIMIT_AS, (12 << 30, resource.RLIM_INFINITY))
exe, PORT = os.path.abspath(sys.argv[1]), int(sys.argv[2]); failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:500])
d = tempfile.TemporaryDirectory(dir=os.path.dirname(exe))  # on a real disk; /tmp may be memory
p = None
def start(wait=True):
    global p; p = subprocess.Popen([exe], cwd=d.name, stderr=subprocess.PIPE)
    end = time.time() + 5
    while wait and time.time() < end:
        try: socket.create_connection(("127.0.0.1", PORT)).close(); return
        except OSError: time.sleep(.02)
class Client:
    def __init__(self): self.s = socket.create_connection(("127.0.0.1", PORT), 20); self.f = self.s.makefile("rb")
    def ask(self, *lines):
        self.s.sendall("".join(l + "\n" for l in lines).encode()); out = []
        for _ in lines:
            l = self.f.readline()
            if not l.endswith(b"\n"): raise OSError("gone")
            out.append(l.decode()[:-1])
        return out
    def one(self, l): return self.ask(l)[0]
try:
    start(); c = Client(); c.one("count"); time.sleep(.2); idle = len(os.listdir(f"/proc/{p.pid}/fd"))
    check("nothing there", c.one("get a") == "none"); check("set", c.one("set a hello  you") == "ok" and c.one("get a") == "is hello  you")
    check("many at once", c.ask("set b 1", "del a", "get a", "count", "nonsense", "set c", "del a", "set ü 日本") == ["ok", "ok", "none", "is 1", "bad", "bad", "none", "ok"])
    c.s.sendall(b"get "); time.sleep(.05); c.s.sendall(b"b\n"); check("a line in two pieces", c.f.readline() == b"is 1\n")
    other = subprocess.run([exe], cwd=d.name, capture_output=True, timeout=5); check("a second one gives up", other.returncode == 1, other)
    locked = subprocess.run(["python3", "-c", "import fcntl; fcntl.flock(open('.store.lock'), fcntl.LOCK_EX | fcntl.LOCK_NB)"], cwd=d.name, capture_output=True); check("the file is locked", locked.returncode != 0)
    p.send_signal(signal.SIGHUP); time.sleep(.1); check("SIGHUP does nothing", p.poll() is None and c.one("get b") == "is 1")
    p.send_signal(signal.SIGTERM); check("SIGTERM", p.wait(5) == 0 and p.stderr.read() == b"bye\n")
    start(); c = Client(); check("still there", c.ask("get b", "get ü", "count") == ["is 1", "is 日本", "is 2"])
    # Some clients change things, and the program dies. Each has names of its own, and remembers what was ok.
    rnd = random.Random(1); sure = {}; maybe = {}; done = 0
    for round_ in range(12):
        def client(k):
            r = random.Random(1000 * round_ + k)
            try:
                c = Client()
                while True:
                    x = f"{k}.{r.randrange(20)}"; new = None if r.random() < .2 else str(r.random()) * r.randrange(1, 40)
                    maybe[x] = new; a = c.one(f"set {x} {new}" if new else f"del {x}")
                    sure[x] = new; del maybe[x]
                    assert a in ("ok", "none")
            except OSError: pass
        ts = [threading.Thread(target=client, args=(k,)) for k in range(8)]
        for t in ts: t.start()
        time.sleep(rnd.uniform(.05, .4)); p.kill(); p.wait()
        for t in ts: t.join()
        if round_ % 3 == 2:  # as after a power cut: the last record is not whole
            with open(d.name + "/.store", "ab") as f: f.write(os.urandom(rnd.randrange(1, 30)))
        start(); c = Client(); xs = [f"{k}.{i}" for k in range(8) for i in range(20)]
        got = {x: None if a == "none" else a[3:] for x, a in zip(xs, c.ask(*[f"get {x}" for x in xs]))}
        wrong = [x for x in xs if got[x] != sure.get(x) and not (x in maybe and got[x] == maybe[x])]; done += len(sure)
        if wrong: check(f"round {round_}", False, wrong); break
        sure = {x: got[x] for x in xs}; maybe.clear()
    check("what was ok is there after 12 kills", not wrong and done > 500, done)
    # The file is written anew when most of it is old.
    big = "x" * 1000; before = 0
    for i in range(40): c.ask(*[f"set big {i}.{j}{big}" for j in range(100)]); before = max(before, os.path.getsize(d.name + "/.store"))
    size = os.path.getsize(d.name + "/.store"); check("old things go", before < 1500000 and size < 1500000, (before, size))
    p.kill(); p.wait(); start(); c = Client(); check("and the new are there", c.one("get big") == f"is 39.99{big}")
    # Speed: many clients share one write to the disk.
    n = [0]; end = time.time() + 1
    def fast():
        c = Client()
        while time.time() < end: c.one("set s 1"); n[0] += 1
    ts = [threading.Thread(target=fast) for _ in range(50)]
    for t in ts: t.start()
    for t in ts: t.join()
    print(f"     {n[0]} changes in a second, each on the disk before its ok")
    time.sleep(.5); check("nothing left open", len(os.listdir(f"/proc/{p.pid}/fd")) == idle, os.listdir(f"/proc/{p.pid}/fd"))
finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
