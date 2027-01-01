#!/usr/bin/env python3
"""visits.py EXECUTABLE PORT: two counters from one library, and a page that reads one of them."""
import concurrent.futures, os, signal, socket, subprocess, sys, tempfile, time
exe, PORT = os.path.abspath(sys.argv[1]), int(sys.argv[2])
def get(target):
    with socket.create_connection(("127.0.0.1", PORT), 10) as s:
        s.sendall(b"GET /" + target + b" HTTP/1.1\r\n\r\n"); got = b""
        while part := s.recv(65536): got += part
    head, _, body = got.partition(b"\r\n\r\n"); return int(head.split()[1]), body
failed = []
def check(name, got, want): print("ok  " if got == want else "FAIL", name, "" if got == want else (got, want)); got == want or failed.append(name)
if socket.socket().connect_ex(("127.0.0.1", PORT)) == 0: sys.exit("the port is in use")
with tempfile.TemporaryDirectory() as d:
    open(f"{d}/a.txt", "w").write("a")
    def start(): p = subprocess.Popen([exe], cwd=d); time.sleep(0.3); return p
    p = start()
    try:
        check("empty", get(b"served"), (200, b"0 (others)\n0 (total)\n"))
        with concurrent.futures.ThreadPoolExecutor(10) as pool:
            check("files", set(pool.map(get, [b"a.txt"] * 30)), {(200, b"a")})
            check("missing", set(pool.map(get, [b"x"] * 7)), {(404, b"not found\n")})
        check("own file", get(b".served")[0], 404)
        check("first", get(b"served")[1], b"30 a.txt\n0 (others)\n30 (total)\n")
        check("second", get(b"lost")[1], b"7 x\n0 (others)\n7 (total)\n")
        check("own page", get(b"total")[1], b"30 files, asked 42 times\n")
        p.send_signal(signal.SIGKILL); p.wait(); p = start()
        check("after a restart", (get(b"served")[1], get(b"lost")[1]), (b"30 a.txt\n0 (others)\n30 (total)\n", b"7 x\n0 (others)\n7 (total)\n"))
        check("own memory has no file", get(b"total")[1], b"30 files, asked 3 times\n")
        # Many at once, and each time that all have their answers: the newest counts are in the file, and not some that were written late.
        want, last = 7, lambda: open(f"{d}/.lost", "rb").read()  # the last digit comes first there
        with concurrent.futures.ThreadPoolExecutor(12) as pool:
            for turn in range(1000):
                list(pool.map(get, [b"x"] * 12)); want += 12
                if f"\n{str(want)[::-1]} %78\n".encode() not in last(): break
        check("counted at the same time", (turn, last() if turn < 999 else b""), (999, b""))
        p.kill(); p.wait(); open(f"{d}/.lost", "w").write("nonsense"); p = start(); time.sleep(0.2)
        check("a broken file ends the server", (p.poll(), open(f"{d}/.lost").read()), (1, "nonsense"))
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{len(failed)} failed"); sys.exit(bool(failed))
