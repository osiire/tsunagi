#!/usr/bin/env python3
"""realstay.py [IMAGE]: the real RabbitMQ is killed again and again, while programs send and receive. They must come back by themselves, and nothing may be lost. See `there.py`. Not part of `tests/all.sh`."""
import concurrent.futures, os, re, signal, socket, subprocess, sys, tempfile, threading, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + "/.."]; import build
from there import *
failed = 0; HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-2500:], flush=True)
class Relay:
    """Docker gives another port after each start, so the programs come through here."""
    def __init__(self, inside): self.inside = inside; self.to = port(inside); self.l = socket.create_server(("127.0.0.1", 0)); self.port = self.l.getsockname()[1]; threading.Thread(target=self.run, daemon=True).start()
    def run(self):
        while True:
            a, _ = self.l.accept()
            try: b = socket.create_connection(("127.0.0.1", int(self.to)), 2); b.settimeout(None)
            except OSError: a.close(); continue
            # Without this it would wait 40 ms now and then, which the programs do not.
            for x in (a, b): x.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            for x, y in ((a, b), (b, a)): threading.Thread(target=self.pass_, args=(x, y), daemon=True).start()
    def pass_(self, x, y):
        try:
            while data := x.recv(65536): y.sendall(data)
        except OSError: pass
        for s in (x, y):
            try: s.shutdown(socket.SHUT_RDWR)
            except OSError: pass
with tempfile.TemporaryDirectory() as d:
    pem = certificate(d)
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        made = pool.submit(build.build, d, "stay", open(HERE + "/Stay.lean").read(), HEAD); r = start(d)
        if r.returncode: print("FAIL no server:", r.stderr); sys.exit(1)
        try:
            ok, out = made.result(); check("the program", ok, out); check("the server", ready(), docker("logs", NAME).stdout)
            if failed: sys.exit(1)
            relays = [Relay(5672), Relay(5671)]
            def go(n, tls, queue="", count=0, size=1, pause=0, tenths=0):
                f = open(f"{d}/{n}.txt", "w"); return subprocess.Popen([d + "/stay", "127.0.0.1", str(relays[tls].port), "ann", PASSWORD, "", queue, *map(str, (count, size, pause, 60, tenths))], env={"TRUST": pem, **build.names("127.0.0.1:1")} if tls else {}, stdout=f, stderr=subprocess.STDOUT)
            def said(n): return open(f"{d}/{n}.txt").read()
            # One that receives in the clear and one over TLS, with the same queue, and one of each that sends.
            takers = [go(f"take{i}", i, queue="mail", tenths=420) for i in (0, 1)]; until(lambda: all("connected" in said(f"take{i}") for i in (0, 1)), 10); senders = [go("send0", 0, count=700, size=20, pause=30), go("send1", 1, count=700, size=1, pause=30)]
            for n in range(3):
                time.sleep(3); docker("kill", NAME) if n < 2 else ctl("close_all_connections", "for the test")
                if n < 2: docker("start", NAME); until(lambda: port(5672) != ""); relays[0].to, relays[1].to = port(5672), port(5671); until(lambda: docker("exec", "-u", "rabbitmq", NAME, "rabbitmq-diagnostics", "-q", "check_port_listener", "5671").returncode == 0)
            for p, n in zip(senders + takers, ("send0", "send1", "take0", "take1")):
                try: p.wait(70)
                except subprocess.TimeoutExpired: p.kill()
                out = said(n); print(f"    {n}: {out.count(chr(10) + 'broken ')} times broken, {len(re.findall('^connected', out, re.M))} times connected"); check(f"{n} came back each time", p.returncode == 0 and len(re.findall("^connected", out, re.M)) >= 3 and out.rfind("connected") > out.rfind("broken ") and out.rstrip().split("\n")[-1] in ("closed", "ended"), (p.returncode, out[-600:]))
            sent = [[i for l in re.findall(r"^accepted (\S+)$", said(f"send{k}"), re.M) for i in l.split(",")] for k in (0, 1)]; check("all is accepted", [len(set(l)) for l in sent] == [14000, 700], ([len(l) for l in sent], [re.findall("^left .{100}", said(f"send{k}"), re.M) for k in (0, 1)]))
            def done(*names): return [i for n in names for i in re.findall(r"^done (\S+)$", said(n), re.M)]
            # Whoever received had to go before all was there. The rest is for one more.
            def waiting(): return sum(int(l.split()[1]) for l in ctl("list_queues", "name", "messages").strip().split("\n") if l.split()[0].startswith("mail"))
            early = done("take0", "take1"); before = waiting(); p = go("last", 0, queue="mail", tenths=250); empty = until(lambda: waiting() == 0, 25); p.send_signal(signal.SIGKILL); p.wait(); all_ = early + done("last"); lost = set(sent[0]) - set(all_); print(f"    {before} were still in the queue")
            # Both senders use the names m0 to m699, so those come twice at least.
            check(f"nothing is lost: {len(set(all_))} messages, {len(all_) - 14700} times one more than once", not lost and len(all_) >= 14700 and empty, (len(lost), sorted(lost)[:9], waiting()))
        finally: stop()
sys.exit(1 if failed else 0)
