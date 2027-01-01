#!/usr/bin/env python3
"""gone.py PORT [tls]: an `orRead` in the middle of an answer, and `http.heard`. A client that goes is noticed at once, and what a client asks for early is not lost."""
import build, os, re, socket, ssl, struct, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv[2:]; failed = 0
# Each answer waits for 1.5 seconds, or until somebody asks for /tell. What became of it goes to stderr.
PROGRAM = '''tsu function kind (request : http.Request) -> wait (name : text) | tell (answer : http.Answer) :=
  if request.path == "/tell" then tell (.text "told") else wait request.path
tsu cell rounds_ : nat := 0
tsu function rounds -> ok (round : nat) reads rounds_ := ok rounds_
tsu update tellAll -> ok of rounds_ := ok (rounds_ + 1)
tsu updateWhenBy told_ (round : nat) -> ok reads rounds_ := if rounds_ > round then ok else wait
tsu function begun -> ok (answer : http.Answer) := ok (.text "begin ")
tsu function line (name : text, what : text) -> ok (text : text) := ok s!"{name} {what}\\n"
tsu function piece (what : text) -> ok (data : bytes) := ok what.toUTF8
tsu function wasTold -> ok (what : text) := ok "told"
tsu function wasLate -> ok (what : text) := ok "timeout"
tsu part waiting (conn : http.owing, name : text) -> next (conn : http.client) | over
  begun
  http.replyStream seconds=2
    | over => return over
  afterMilliseconds milliseconds=1500
  rounds
  repeat
    told_.orRead
      | ok => wasTold; break
      | late => wasLate; break
      | err => http.breakOff; return over
      | ready =>
        http.heard
          | over => line what="over"; print; return over
  line
  print
  piece
  http.more seconds=2
    | tooMuch => http.breakOff; return over
    | failed => return over
  http.last seconds=2
    | over => return over
  return next
tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=5 seconds=2
      | over => return done
    kind
      | wait =>
        waiting
          | over => return done
        continue
    tellAll
    http.reply seconds=2
      | over => return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=%d
    | failed => exit status=1
  repeat
    door.next most=50
      | over | failed => exit status=1
    guest.spawn
''' % PORT
if TLS:
    PROGRAM = PROGRAM.replace("http.", "https.").replace("https.Request", "http.Request").replace("https.Answer", "http.Answer").replace("  https.welcome\n", '  tlsServer.currentIdentity\n    | missing => close it=conn; return done\n  tlsServer.agree seconds=5\n    | failed => return done\n  https.welcome\n').replace("tsu main\n", 'tsu main\n  loadFile name=".cert" data=certificate\n    | missing | err => exit status=2\n  loadFile name=".key" data=key\n    | missing | err => exit status=2\n  identityIn\n    | bad => exit status=2\n  tlsServer.setIdentity\n', 1)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:700], flush=True)
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "p", PROGRAM, build.HEAD.replace("TsunagiHttp\n", "TsunagiHttp public import TsunagiHttp.Https\n")); check("builds", ok, out[out.find("error"):])
    if not ok: sys.exit(1)
    if TLS:
        subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=x", "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", d + "/.key", "-out", d + "/.cert"], check=True, capture_output=True); trust = ssl.create_default_context(cafile=d + "/.cert")
    p = subprocess.Popen([d + "/p"], cwd=d, stderr=subprocess.PIPE); said = {}
    def listen():
        for l in p.stderr: name, what = l.decode().split(); said[name] = (what, time.time())
    threading.Thread(target=listen, daemon=True).start()
    def connect():
        for _ in range(100):
            try: s = socket.create_connection(("127.0.0.1", PORT), 5); break
            except ConnectionRefusedError: time.sleep(.05)
        return trust.wrap_socket(s, server_hostname="127.0.0.1") if TLS else s
    def ask(name, more=b"", method=b"GET"): return method + b" /" + name.encode() + b" HTTP/1.1\r\nHost: x\r\n" + more + b"\r\n"
    def until(s, words):
        b = b""
        while words not in b:
            q = s.recv(65536)
            if not q: return b + b"<end>"
            b += q
        return b
    def begin(name, *l): s = connect(); s.sendall(ask(name, *l)); until(s, b"begin "); return s
    def became(name, seconds=1.2):
        """What the program said of it, and how long after now."""
        t = time.time()
        while "/" + name not in said and time.time() < t + seconds: time.sleep(.005)
        what, at_ = said.get("/" + name, ("nothing", t + 99)); return what, at_ - t
    def ends(s):
        """Says over TLS that this was all. The program closes at once, without a word."""
        try: s.unwrap()
        except OSError: pass
    try:
        s = begin("closes"); time.sleep(.1); s.close(); a = became("closes"); check("a client that closes is noticed at once", a[0] == "over" and a[1] < .1, a)
        s = begin("resets"); s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); os.close(s.detach()); a = became("resets"); check("one that breaks off too", a[0] == "over" and a[1] < .1, a)
        s = connect(); s.sendall(ask("atonce")); s.close(); a = became("atonce"); check("one that goes before the answer", a[0] in ("over", "nothing") and a[1] != 1.5, a)
        if TLS: s = begin("ends"); ends(s); a = became("ends"); check("one that says that it ends", a[0] == "over" and a[1] < .1, a)
        l = [begin(f"many{i}") for i in range(20)]; [x.close() for x in l[:10]]; time.sleep(.1); t = connect(); t.sendall(ask("tell")); until(t, b"told"); a = [became(f"many{i}")[0] for i in range(20)]
        check("ten that go and ten that are told", a == ["over"] * 10 + ["told"] * 10, a); b = [until(x, b"0\r\n\r\n") for x in l[10:]]; check("and they hear it", all(b"told" in x for x in b), b[0])
        s = l[10]; s.sendall(ask("stays")); until(s, b"begin "); a = became("stays", 2.5); check("nobody says anything", a[0] == "timeout" and 1.3 < a[1] < 1.8, a); until(s, b"0\r\n\r\n")
        # What comes early is the next request, in one piece or in some.
        s.sendall(ask("first")); until(s, b"begin "); q = ask("second"); s.sendall(q[:9]); time.sleep(.2); check("half a request is not the end", "/first" not in said, said.get("/first")); s.sendall(q[9:])
        b = until(s, b"0\r\n\r\n"); b += until(s, b"0\r\n\r\n") if b"HTTP/1.1" not in b else b""; a = became("second", 2.5); check("a second request comes in the middle, and is answered", b"timeout" in b and b.count(b"HTTP/1.1 200") == 1 and a[0] == "timeout", (b, a))
        s = begin("greedy"); t = time.time()
        try: s.sendall(b"x" * 40000); b = until(s, b"0\r\n\r\n")
        except OSError: b = b"<end>"
        a = became("greedy"); check("too much of it ends the connection", a[0] == "over" and time.time() - t < 1 and b"0\r\n" not in b, (a, b[-60:]))
        # The body of this one is never read, so what comes is no new request. It is told all the same.
        s = connect(); s.sendall(ask("body", b"Content-Length: 30000\r\n", b"POST")); until(s, b"begin "); s.sendall(b"y" * 15000); time.sleep(.2); check("a body that nobody reads", "/body" not in said, said.get("/body")); t = connect(); t.sendall(ask("tell")); until(t, b"told"); a = became("body"); check("and its client is told", a[0] == "told" and a[1] < .1, a)
        # Nor is it gathered in memory: it is read and thrown away, and then the client is told like all others.
        def mb(): return int([l for l in open(f"/proc/{p.pid}/status") if "VmRSS" in l][0].split()[1]) // 1024
        s = connect(); s.sendall(ask("large", b"Content-Length: 60000000\r\n", b"POST")); until(s, b"begin "); s.settimeout(5); first = mb(); most = 0
        for _ in range(50): s.sendall(b"y" * 1000000); most = max(most, mb())
        b = until(s, b"0\r\n\r\n"); check("a large body that nobody reads is thrown away", most - first < 20 and b"timeout" in b, (first, most, b[-60:])); s.close()
        def ticks(): return sum(map(int, open(f"/proc/{p.pid}/stat").read().rsplit(")", 1)[1].split()[11:13]))
        s = begin("quiet"); s.sendall(b"G"); n = ticks(); time.sleep(1); n = ticks() - n; check("to wait costs nothing, also when something has come", n <= 3, n)
        check("it goes on", p.poll() is None)
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
