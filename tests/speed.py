#!/usr/bin/env python3
"""speed.py PORT EXECUTABLE...: processor time per request for a small file, 20 clients at once."""
import os, socket, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1])
for exe in sys.argv[2:]:
    with tempfile.TemporaryDirectory() as d:
        open(f"{d}/a.txt", "w").write("a" * 100)
        p = subprocess.Popen([os.path.abspath(exe)], cwd=d, env={}); time.sleep(0.3)
        def many():
            for _ in range(3000):
                with socket.create_connection(("127.0.0.1", PORT)) as s:
                    s.sendall(b"GET /a.txt HTTP/1.1\r\n\r\n"); got = b""
                    while part := s.recv(65536): got += part
                assert got.endswith(b"a" * 100), got
        def cpu(): f = open(f"/proc/{p.pid}/stat").read().split(); return int(f[13]) / 100, int(f[14]) / 100
        a = cpu(); ts = [threading.Thread(target=many) for _ in range(8)]
        for t in ts: t.start()
        for t in ts: t.join()
        b = cpu(); rss = [l for l in open(f"/proc/{p.pid}/status") if "VmRSS" in l][0].split()[1]
        print(f"{exe}: {1e6 * (b[0] - a[0]) / 24000:.0f} µs of its own and {1e6 * (b[1] - a[1]) / 24000:.0f} µs in the kernel per request, {int(rss) // 1024} MB")
        p.kill(); p.wait()
