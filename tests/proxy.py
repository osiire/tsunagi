#!/usr/bin/env python3
"""proxy.py EXECUTABLE PORT BACK: the proxy of programs/Proxy/Main.lean, with a server behind it that misbehaves."""
import concurrent.futures, os, random, resource, socket, socketserver, subprocess, sys, threading, time
exe, PORT, BACK = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
big = random.Random(1).randbytes(3_000_000); asked = []
class Back(socketserver.BaseRequestHandler):
    def handle(self):
        s, got = self.request, b""
        while b"\r\n\r\n" not in got:
            part = s.recv(65536)
            if not part: return
            got += part
        asked.append(got); path = got.split(b" ")[1].decode()
        head = b"HTTP/1.1 200 OK\r\nX-Back: yes\r\n\r\n"
        try:
            if path == "/big": s.sendall(head + big)
            elif path == "/dead": pass
            elif path == "/silent": time.sleep(5)
            elif path == "/half": s.sendall(head + b"half"); s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, b"\1\0\0\0\0\0\0\0")
            elif path == "/drip":
                s.sendall(head)
                for i in range(8): time.sleep(0.5); s.sendall(b"%d" % i)
            else: s.sendall(head + path.encode())
        except OSError: pass
class Threads(socketserver.ThreadingTCPServer): allow_reuse_address = daemon_threads = True; request_queue_size = 200
def ask(path, method=b"GET", headers=b""):
    with socket.create_connection(("127.0.0.1", PORT), 20) as s:
        s.sendall(method + b" " + path.encode() + b" HTTP/1.1\r\nHost: a\r\n" + headers + b"\r\n"); got = bytearray()
        try:
            while part := s.recv(1 << 16): got += part
        except ConnectionResetError: pass
    head, _, body = bytes(got).partition(b"\r\n\r\n"); return head.split(b" ")[1:2], body, head
failed = []
def check(name, good, got=""):
    print("ok  " if good else "FAIL", name, got if not good else ""); good or failed.append(name)
if socket.socket().connect_ex(("127.0.0.1", PORT)) == 0: sys.exit("the port is in use")
p = subprocess.Popen([exe]); time.sleep(0.3)
fds = lambda: len(os.listdir(f"/proc/{p.pid}/fd"))
def cpu(): f = open(f"/proc/{p.pid}/stat").read().split(); return (int(f[13]) + int(f[14])) / 100
try:
    idle = fds()
    check("nobody behind: 502", ask("/x")[:2] == ([b"502"], b"no answer\n"))
    back = Threads(("127.0.0.1", BACK), Back); threading.Thread(target=back.serve_forever, daemon=True).start()
    a = ask("/hello", headers=b"Connection: keep-alive\r\nX-Mine: 1\r\n")
    check("an answer", a[:2] == ([b"200"], b"/hello") and b"X-Back: yes" in a[2], a)
    check("the request behind", asked[-1] == b"GET /hello HTTP/1.1\r\nHost: a\r\nX-Mine: 1\r\nConnection: close\r\n\r\n", asked[-1])
    check("3 MB", ask("/big")[1] == big)
    check("POST: 405", ask("/x", b"POST")[0] == [b"405"])
    check("dies without an answer: 502", ask("/dead")[:2] == ([b"502"], b"no answer\n"))
    began = time.time(); got = ask("/silent"); took = time.time() - began
    check("says nothing: 502 after 3 s", got[0] == [b"502"] and 2.8 < took < 3.5, (got, took))
    got = ask("/half"); check("dies in the middle: one head only", got[2].count(b"HTTP/1.1") == 1 and b"502" not in got[1], got)
    began = time.time(); check("slow but alive for 4 s", ask("/drip")[1] == b"01234567", time.time() - began)
    with concurrent.futures.ThreadPoolExecutor(50) as pool:
        paths = [random.choice(["/big", "/a", "/b" * 50, "/dead"]) for _ in range(300)]
        want = {"/big": big, "/dead": b"no answer\n"}
        began = time.time(); results = list(pool.map(lambda q: ask(q)[1] == want.get(q, q.encode()), paths))
        check("300 requests, 50 at once", all(results), results.count(False))
        slow = [pool.submit(ask, "/silent") for _ in range(30)]; time.sleep(0.2)
        began = time.time(); quick = ask("/x")[1] == b"/x" and time.time() - began < 0.3
        check("30 that wait behind do not hold up another", quick); [f.result() for f in slow]
    for i in range(300):
        s = socket.create_connection(("127.0.0.1", PORT)); s.sendall(b"GET /big HTTP/1.1\r\n\r\n")
        if i % 3 == 0: s.recv(1000)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, b"\1\0\0\0\0\0\0\0"); s.close()
    for _ in range(100):
        if fds() == idle: break
        time.sleep(0.05)
    left = fds()
    if left != idle:
        # Seen once and never again: so say what it is, and whether it goes away later (a slow end) or stays (something was not closed).
        for x in os.listdir(f"/proc/{p.pid}/fd"):
            try: print("open", x, os.readlink(f"/proc/{p.pid}/fd/{x}"))
            except OSError: pass
        print(*[l for l in subprocess.run(["ss", "-tanp"], capture_output=True, text=True).stdout.splitlines() if f"pid={p.pid}," in l], sep="\n")
        began = time.time()
        while fds() != idle and time.time() - began < 20: time.sleep(0.05)
        print(f"after {time.time() - began:.1f} s more: {fds()}, and {idle} at the beginning")
    check("nothing is left of 300 clients that vanish", left == idle, (left, idle))
    used = cpu(); time.sleep(1); check("idle", cpu() - used < 0.05)
    check("still right", ask("/end")[1] == b"/end" and p.poll() is None)
    # Too few descriptors for the second connection: the client still gets an answer.
    resource.prlimit(p.pid, resource.RLIMIT_NOFILE, (idle + 1, idle + 1))
    check("no descriptor for the server behind: 502", ask("/x")[0] == [b"502"])
finally: p.kill(); p.wait()
print("pass" if not failed else f"{len(failed)} failed"); sys.exit(bool(failed))
