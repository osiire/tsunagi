"""Tests what is special about many connections at once. The server has a timeout of 2 s and 50 slots.
Usage: epoll.py ELF"""
import build, concurrent.futures, os, random, resource, socket, struct, subprocess, sys, tempfile, time
ADDRESS = ("127.0.0.1", int(os.environ.get("PORT", 18080)))
elf = os.path.abspath(sys.argv[1])
if socket.socket().connect_ex(ADDRESS) == 0: sys.exit(f"port {ADDRESS[1]} is in use")
failed = []
def check(name, passed, got=""):
    print(("ok   " if passed else "FAIL ") + name, got if passed is False or got != "" else "")
    if not passed: failed.append(name)
def connect(timeout=10): return socket.create_connection(ADDRESS, timeout)
def ask(name): return b"GET /" + name.encode() + b" HTTP/1.1\r\n\r\n"
def read(s):
    data = bytearray()
    while part := s.recv(1 << 16): data += part
    return bytes(data)
def body(data): return data.partition(b"\r\n\r\n")[2]
def get(name):
    with connect() as s: s.sendall(ask(name)); return body(read(s))
def fds(p): return len(os.listdir(f"/proc/{p.pid}/fd"))
def cpu(p): f = open(f"/proc/{p.pid}/stat").read().split(); return (int(f[13]) + int(f[14])) / 100
def settle(p, n):
    for _ in range(60):
        if fds(p) == n: return True
        time.sleep(0.05)
    return False

rng = random.Random(1)
files = {"big": rng.randbytes(3_000_001), "mid": rng.randbytes(70_000), "small": b"small", "none": b"", "half": rng.randbytes(500_000)}
with tempfile.TemporaryDirectory() as root:
    for n, b in files.items(): open(f"{root}/{n}", "wb").write(b)
    def start(limit=None):
        p = subprocess.Popen([elf], cwd=root, preexec_fn=limit and (lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (limit, limit))))
        build.listens(ADDRESS[1], p); time.sleep(0.05); return p
    p = start()
    try:
        idle = fds(p)
        silent = [connect() for _ in range(40)]; time.sleep(0.1)
        began = time.time(); right = get("small") == files["small"]
        check("40 silent clients do not hold up another", right and time.time() - began < 0.5, f"{time.time() - began:.3f} s")
        began = time.time(); late = [read(s) for s in silent]
        check("each silent client gets 408 after 2 s", all(b" 408 " in d[:15] for d in late) and 1 < time.time() - began < 3, f"{time.time() - began:.1f} s")
        for s in silent: s.close()

        # The clock must be read again after the server has slept.
        time.sleep(1.5); s = connect(); began = time.time(); read(s); s.close(); took = time.time() - began
        check("408 after 2 s, also after a quiet time", 1.8 < took < 2.5, f"{took:.1f} s")

        # Mixed downloads, read at random speeds. A mistake in saving a task would mix up contents.
        def slow(i):
            r = random.Random(i); name = r.choice(list(files))
            with connect() as s:
                s.sendall(ask(name)); got = bytearray()
                while part := s.recv(r.choice([500, 20_000, 300_000])):
                    got += part
                    if r.random() < 0.05: time.sleep(0.01)
            got = body(bytes(got))
            return "right" if got == files[name] else "short" if files[name].startswith(got) else "corrupt"
        with concurrent.futures.ThreadPoolExecutor(30) as pool: results = list(pool.map(slow, range(150)))
        check("150 mixed downloads, 30 at once", set(results) == {"right"}, {r: results.count(r) for r in set(results)})

        # A steady but slow client is not stuck.
        def steady(rate):
            with connect() as s:
                s.sendall(ask("half")); got = bytearray()
                while part := s.recv(10_000): got += part; time.sleep(len(part) / rate)
            return body(bytes(got)) == files["half"]
        with concurrent.futures.ThreadPoolExecutor(2) as pool: check("steady clients at 100 and 200 KB/s", all(pool.map(steady, [1e5, 2e5])))
        # One that sends a byte now and then has to end its request in time.
        def trickle():
            s = connect(); began = time.time(); s.settimeout(0.2); got = b""
            while time.time() - began < 6:
                try: s.sendall(b"G"); got = s.recv(100); break
                except TimeoutError: pass
            s.close(); return time.time() - began, got
        took, got = trickle(); check("a client that sends little by little gets 408 after 2 s", 1.5 < took < 3 and b" 408 " in got[:15], f"{took:.1f} s")

        # More clients than slots: the rest wait in the kernel's queue until others time out.
        crowd = [connect() for _ in range(50)]; time.sleep(0.1); used = cpu(p); began = time.time()
        waited = get("small") == files["small"]; took = time.time() - began
        check("client 51 waits for a slot", waited and 1 < took < 4, f"{took:.1f} s, {waited}"); check("without using the processor", cpu(p) - used < 0.3, f"{cpu(p) - used:.2f} s")
        for s in crowd: s.close()

        # Clients that vanish at every stage, some with a reset, so slots are used again at once.
        def vanish(i):
            r = random.Random(i); s = connect()
            if r.random() < 0.8: s.sendall(ask(r.choice(["big", "mid", "small", "nope"])))
            if r.random() < 0.6: s.recv(r.choice([1, 5000]))
            if r.random() < 0.5: s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            s.close()
        with concurrent.futures.ThreadPoolExecutor(20) as pool: list(pool.map(vanish, range(1500)))
        check("nothing is left of 1500 clients that vanish", settle(p, idle), f"{fds(p)} descriptors"); check("still right", get("big") == files["big"])

        # A request may be cut anywhere.
        whole, right = b"GET /small HTTP/1.1\r\nHost: x\r\n\r\n", 0
        for cut in range(1, len(whole)):
            with connect() as s:
                s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                s.sendall(whole[:cut]); time.sleep(0.005); s.sendall(whole[cut:]); right += body(read(s)) == files["small"]
        check("a request cut in two at every place", right == len(whole) - 1, f"{right} of {len(whole) - 1}")
        check("alive", p.poll() is None)
    finally: p.kill(); p.wait()

    # Few descriptors: accept fails with EMFILE while tasks run, and files cannot be opened.
    # The native server has some of its own.
    p = start(); own = fds(p); p.kill(); p.wait()
    p = start(limit=own + 7)
    try:
        many = [connect() for _ in range(20)]; time.sleep(0.3); used = cpu(p); time.sleep(0.5)
        check("out of descriptors: alive, and idle", p.poll() is None and cpu(p) - used < 0.2, f"{cpu(p) - used:.2f} s")
        for s in many: s.close()
        time.sleep(0.3); check("then serves again", get("mid") == files["mid"])
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{len(failed)} failed: {failed}"); sys.exit(bool(failed))
