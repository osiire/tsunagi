#!/usr/bin/env python3
"""chat.py PORT chat|pool: a chat (`chat`), or connections that are used again (`pool`). Uses PORT to PORT + 2."""
import build as tools, os, select, shutil, socket, socketserver, subprocess, sys, tempfile, threading, time
ROOT = os.path.dirname(os.path.abspath(__file__)) + "/.."; PORT = int(sys.argv[1]); WHAT = sys.argv[2]; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:500])
d = tempfile.TemporaryDirectory()
def text(name):  # a program of the examples, with the ports of this test
    s = open(f"{ROOT}/programs/{name}/Main.lean").read()
    for i in range(3): s = s.replace(str(18083 + i), str(PORT + i))
    return s
def build(name, text, head=tools.HEAD): ok, out = tools.build(d.name, name, text, head); return "built\n" if ok else out
class Run:
    def __init__(self, name): self.p = subprocess.Popen([f"{d.name}/{name}"], cwd=d.name); time.sleep(.3); self.idle = self.open()
    def open(self):
        while True:
            try: return sorted(os.readlink(f"/proc/{self.p.pid}/fd/{f}") for f in os.listdir(f"/proc/{self.p.pid}/fd"))
            except FileNotFoundError: pass  # it was closed just now
    def cpu(self): return sum(int(open(f"/proc/{self.p.pid}/task/{t}/schedstat").read().split()[0]) for t in os.listdir(f"/proc/{self.p.pid}/task")) / 1e9
    def mb(self): return int([l for l in open(f"/proc/{self.p.pid}/status") if "VmRSS" in l][0].split()[1]) // 1024
    def calm(self, seconds=3):
        """Whether all that was opened is closed again."""
        end = time.time() + seconds
        while self.open() != self.idle and time.time() < end: time.sleep(.05)
        return self.open() == self.idle and self.p.poll() is None
class Client:
    def __init__(self, name, small=False):
        self.s = socket.socket(); self.got = b""
        if small: self.s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        self.s.connect(("127.0.0.1", PORT)); self.s.sendall(name + b"\n")
    def until(self, text, seconds=8):
        end = time.time() + seconds
        while text not in self.got and (left := end - time.time()) > 0 and select.select([self.s], [], [], left)[0]:
            p = self.s.recv(1 << 20)
            if not p: break
            self.got += p
        return text in self.got

# --- what the types refuse
def types():
    POOL = 'tsu pool idle of connection most 2\n'
    def refused(name, text, why, head=POOL): ok, out = tools.check(d.name, "bad", head + text, tools.HEAD.replace("import Tsunagi ", "import Tsunagi public import Front.Lines ")); check(name, not ok and why in out, out)
    def main(body): return f"tsu main\n  net.listenOn port={PORT}\n    | failed => exit status=1\n  serve most=9\n    | err => close it=socket; exit status=1\n" + body
    refused("a connection in the pool and still used", main("  idle.put it=conn key=0\n    | full => close it=conn; finish\n  net.sendAll data=\"x\" seconds=1\n    | failed => finish\n  close it=conn\n  finish\n"), "there is no 'conn'")
    refused("put twice", main("  idle.put it=conn key=0\n    | full => close it=conn; finish\n  idle.put it=conn key=0\n    | full => close it=conn; finish\n  finish\n"), "there is no 'conn'")
    refused("a full pool forgotten", main("  idle.put it=conn key=0\n    | full => finish\n  finish\n"), "would leave open: conn")
    refused("taken and not closed", main("  idle.take it=back key=0\n    | none => close it=conn; finish\n  close it=conn\n  finish\n"), "would leave open: back")
    refused("something else in a pool", main("  endSending\n    | err => close it=conn; finish\n  idle.put it=conn key=0\n    | full => close it=conn; finish\n  finish\n"), "needs it: connection, but 'conn' is receiving")
    refused("the pool of a library", "tsu main\n  lines.idle.take it=conn key=0\n    | none => finish\n  close it=conn\n  finish\n", "only the library 'lines' can use 'lines.idle.take'", "")
    refused("a value in a pool", "tsu main\n  finish\n", "'nat' is a value", "tsu pool numbers of nat most 3\n")

# --- the chat
STORM = f'''tsu cell turn : nat := 0
/-- Each time that it has changed, it is changed again. -/
tsu updateWhen other (seen : nat) -> ok (seen : nat) of turn := if turn != seen then ok (turn + 1) (turn + 1) else wait
tsu update first -> ok (seen : nat) of turn := ok turn (turn + 1)
tsu function kind (data : bytes) -> player | visitor := if data == "p".toUTF8 then player else visitor
tsu main
  net.listenOn port={PORT + 1}
    | failed => exit status=1
  serve most=9
    | err => close it=socket; exit status=1
  after seconds=60
  net.receiveBy most=1
    | eof | late | failed => close it=conn; finish
  kind
    | player =>
      first
      repeat
        other
  net.sendAll data="here" seconds=1
    | failed => close it=conn; finish
  close it=conn
  finish
'''
def chat():
    check("it builds", (o := build("chat", text("Chat"), "")) == "built\n", o); check("another one", (o := build("storm", STORM)) == "built\n", o)
    r = Run("chat")
    try:
        a = Client(b"ann"); a.until(b"* ann is here\n"); b = Client(b"bob"); check("one sees who comes", a.until(b"* bob is here\n"), a.got)
        b.s.sendall(b"hel"); time.sleep(.05); b.s.sendall(b"lo\nand\x1b[31m\x07 more\nhalf"); check("lines, whatever the pieces are", a.until(b"bob: hello\nbob: and[31m more\n") and b"half" not in a.got, a.got)
        check("the sender sees them too", b.until(b"bob: hello\n"), b.got); b.s.close(); check("one sees who leaves", a.until(b"* bob has left\n"), a.got)
        x = Client(b"n" * 200); x.until(b"never", 2); check("a name that is too long", x.got == b"", x.got); x.s.close()
        x = Client(b"early\nfirst\nsecond"); x.s.sendall(b"\n"); check("lines right behind the name", a.until(b"early: first\nearly: second\n"), a.got); x.s.close()
        a.s.close(); check("nothing left open", r.calm(), (r.open(), r.idle))

        cs = [Client(b"c%d" % i) for i in range(300)]; cs[-1].until(b"* c299 is here\n"); t, u = time.time(), r.cpu()
        for i in range(50): cs[0].s.sendall(b"message %d\n" % i); time.sleep(.002)
        ok = all(c.until(b"c0: message 49\n") for c in cs); t, u = time.time() - t, r.cpu() - u
        want = b"".join(b"c0: message %d\n" % i for i in range(50)); check("300 clients get 50 messages in order", ok and all(want in c.got for c in cs))
        print(f"     {u * 1e6 / 15000:.1f} µs of the processor for each message to each client, {r.mb()} MB")
        for c in cs: c.got = b""
        for c in cs: c.s.sendall(b"all\n")
        ok = all([c.until(b"c299: all\n") for c in cs]); time.sleep(.2)
        for c in cs: c.until(b"never", .01)
        check("all speak at once, and all see the same", ok and all(c.got.count(b": all\n") == 300 for c in cs) and len({c.got for c in cs}) == 1, [c.got.count(b": all\n") for c in cs][:9])

        slow = Client(b"slow", small=True); cs[1].until(b"* slow is here\n"); worst = 0; left = False
        for i in range(400):  # 6 MB
            for c in cs[:1]: c.s.sendall(b"".join(b"%d.%d " % (i, j) + b"x" * 1000 + b"\n" for j in range(15)))
            now = time.time(); mark = b"c0: %d.14 " % i
            for c in cs[:2]: ok = c.until(mark) and ok; left |= b"* slow has left\n" in c.got; c.got = b""
            worst = max(worst, time.time() - now)
        check("a slow client delays nobody", ok and worst < 1, worst); print(f"     the longest delay was {worst * 1000:.0f} ms, {r.mb()} MB")
        check("the slow one has to go", left or cs[1].until(b"* slow has left\n", 14)); check("the memory stays small", r.mb() < 60, r.mb())
        for c in cs + [slow]: c.s.close()
        check("nothing left open after 301 clients", r.calm(5), len(r.open()))
    finally: r.p.kill(); r.p.wait()
    # A cell with a big table is changed in place, and not copied for each message.
    check("a chat that keeps much", (o := build("big", text("Chat").replace("keep : Nat := 1000", "keep : Nat := 200000"), "")) == "built\n", o)
    r = Run("big")
    try:
        c = Client(b"a"); c.until(b"* a is here\n")
        def each(n):
            u = r.cpu()
            for i in range(n): c.got = b""; c.s.sendall(b"%d\n" % i); c.until(b"a: %d\n" % i)
            return (r.cpu() - u) / n * 1e6
        each(300); a = each(500)
        for _ in range(100): c.s.sendall(b"\n" * 3000)
        c.s.sendall(b"end\n"); c.until(b"a: end\n", 20); b = each(500); check("a message costs the same with 300000 lines in the log", b < 3 * a, (a, b)); print(f"     {a:.0f} µs with an empty log, {b:.0f} µs with a full one")
    finally: r.p.kill(); r.p.wait()
    # Two tasks that wake each other for ever.
    r = Run("storm")
    try:
        def visit():
            with socket.create_connection(("127.0.0.1", PORT + 1), 5) as s: s.sendall(b"x"); return s.recv(9)
        two = [socket.create_connection(("127.0.0.1", PORT + 1)) for _ in range(2)]; [s.sendall(b"p") for s in two]; time.sleep(.1); visit(); u = r.cpu(); time.sleep(.2)
        busy = r.cpu() - u; t = time.time(); got = [visit() for _ in range(50)]; check("two that wake each other all the time do not keep others waiting", busy > .1 and got == [b"here"] * 50 and time.time() - t < 1, (busy, got[:3], time.time() - t))
    finally: r.p.kill(); r.p.wait()

# --- connections that are used again
class Lines(socketserver.StreamRequestHandler):
    def handle(self):
        s = self.server; s.came += 1; s.now.add(self.connection)
        try:
            for l in self.rfile:
                w = l.strip().decode()
                if w == "slow": time.sleep(6)
                if w.startswith("wait"): time.sleep(.3)
                self.wfile.write(f"you said {w}\n".encode() + (b"and more\n" if w == "more" else b""))
        except OSError: pass
        s.now.discard(self.connection)
class Back(socketserver.ThreadingTCPServer):
    allow_reuse_address = daemon_threads = True; request_queue_size = 200
    def __init__(self): super().__init__(("127.0.0.1", PORT + 2), Lines); self.came, self.now = 0, set(); threading.Thread(target=self.serve_forever, args=(.05,), daemon=True).start()
    def stop(self):
        self.shutdown(); self.server_close()
        for c in list(self.now): c.shutdown(socket.SHUT_RDWR)
def ask(word):
    with socket.create_connection(("127.0.0.1", PORT + 1), 9) as s:
        s.sendall(f"GET /ask/{word} HTTP/1.1\r\n\r\n".encode()); got = b""
        while p := s.recv(65536): got += p
    return got.split(b" ")[1] + b" " + got.split(b"\r\n\r\n", 1)[1]
def together(words):
    out = {}; ts = [threading.Thread(target=lambda w=w: out.update({w: ask(w)})) for w in words]
    for t in ts: t.start()
    for t in ts: t.join()
    return out
def pool():
    check("it builds", (o := build("front", text("Front"), "")) == "built\n", o)
    r = Run("front"); back = Back()
    try:
        got = [ask(f"w{i}") for i in range(100)]; check("100 questions on one connection", got == [b"200 you said w%d" % i for i in range(100)] and back.came == 1, (got[:2], back.came))
        words = [f"wait{i}" for i in range(120)]; got = together(words); check("120 at once, each with its own answer", all(got[w] == f"200 you said {w}".encode() for w in words), got)
        time.sleep(.2); held = len(r.open()) - len(r.idle); check("the pool keeps 50 and closes the others", held == 50 and len(back.now) == 50, (held, len(back.now)))
        came = back.came; ask("more"); time.sleep(.2); check("nonsense is not asked for twice", len(back.now) == 49, len(back.now)); check("after more than one line, a connection is not used again", ask("next") == b"200 you said next" and back.came == came, back.came); check("the others still are", len(r.open()) - len(r.idle) == 49, len(r.open()))
        back.stop(); time.sleep(.1); check("nobody there", ask("x") == b"502 no answer"); check("all broken ones are closed", r.calm(), len(r.open()))
        back = Back(); check("it is back", ask("x") == b"200 you said x")
        back.stop(); back = Back(); check("old connections that broke are not noticed by clients", ask("y") == b"200 you said y" and back.came == 1, back.came)
        out = ask("slow"); check("an answer that comes too late", out == b"502 no answer", out); time.sleep(1.2)
        check("is not taken for the next one", [ask("a"), ask("b")] == [b"200 you said a", b"200 you said b"])
    finally: r.p.kill(); r.p.wait(); back.stop()
{'chat': lambda: chat(), 'pool': lambda: (types(), pool())}[WHAT]()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
