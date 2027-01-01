#!/usr/bin/env python3
"""tlsserver.py PORT [inside] [apart]: a server over TLS, and clients of all kinds: slow, broken, silent, and somebody on the way. PORT and the next one must be free."""
import build, concurrent.futures, hashlib, os, pty, re, select, signal, socket, ssl, subprocess, sys, tempfile, threading, time, traceback, warnings
PORT = int(sys.argv[1]); failed = 0; lock = threading.Lock(); warnings.simplefilter("ignore")
def check(n, ok, got=""):
    global failed
    with lock: failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1200], flush=True)
PROGRAM = '''-- Only the first line: behind the head, a body may begin, and that is no text.
def target (r : ByteArray) : List String := ((String.fromUTF8? ⟨r.data.takeWhile (· != 13)⟩).getD "").splitOn " "
tsu function portOf (arguments : texts) -> ok (port : nat, back : nat) := ok ((arguments.head?.bind (·.toNat?)).getD 0) ((arguments[1]?.bind (·.toNat?)).getD 0)
tsu function route (request : bytes) -> size (size : nat) | short (size : nat) | again (times : nat) | body | relay | other := match target request with
  | ["GET", t, _] => if t.startsWith "/size/" then size ((t.drop 6).toNat?.getD 0) else if t.startsWith "/short/" then short ((t.drop 7).toNat?.getD 0) else if t.startsWith "/again/" then again ((t.drop 7).toNat?.getD 0) else if t == "/relay" then relay else other
  | ["POST", "/body", _] => body
  | _ => other
tsu function big (size : nat) -> ok (data : bytes) := ok ⟨Array.ofFn fun i : Fin size => .ofNat (i.val % 251)⟩
tsu function summed (body : bytes) -> ok (text : text) := ok s!"{body.size} {body.data.foldl (fun a b => (a * 31 + b.toNat) % 1000003) 7}"
tsu function more (size : nat) -> ok (size : nat) := ok (size + 1)
tsu function here (back : nat) -> ok (text : text) := ok s!"127.0.0.1:{back}"
tsu function nop -> ok := ok
tsu function ask -> ok (data : bytes) := ok "GET / HTTP/1.0\\r\\n\\r\\n".toUTF8
tsu function noted (why : reason) -> ok (text : text) := ok s!"{why.text}\\n"

/-- `size` is what the head says -/
tsu part give (conn : https.owing, size : nat, data : bytes) -> done
  https.begin status=200 type="application/octet-stream" seconds=5
    | failed => return done
  https.more seconds=5
    | failed => return done
    | ok | tooMuch => https.end
        | done | short => return done

tsu function less (times : nat) -> more (times : nat) | zero := if times == 0 then zero else more (times - 1)
tsu part renewals (times : nat) -> done | failed
  loadFile name=".cert" data=certificate
    | missing | err => return failed
  loadFile name=".key" data=key
    | missing | err => return failed
  repeat
    less
      | zero => return done
    identityIn
      | bad => return failed
    identityIn identity=other
      | bad => return failed
    joinIdentities
      | bad => return failed
    tlsServer.setIdentity

tsu part answer (conn : https.owing, request : bytes, back : nat) -> done
  route
    | size =>
      big
      give
      return done
    | again =>
      renewals
        | done => https.answer status=200 body="renewed"; return done
        | failed => https.answer status=500 body="failed"; return done
    | short =>
      big
      more
      give
      return done
    | body =>
      https.readBody most=3000000 seconds=3
        | tooLong => https.refuse status=413 body="too long"; return done
        | bad => https.refuse status=400 body="bad"; return done
        | late => https.refuse status=408 body="late"; return done
        | gone => close it=conn; return done
      summed
      https.answer status=200 body=text
      return done
    | relay =>
      here
      address
        | bad => https.answer status=500 body="address"; return done
      ask
      net.connectTo conn=back seconds=2
        | failed => https.answer status=502 body="nobody"; return done
      net.sendAll conn=back seconds=2
        | failed => close it=back; https.answer status=502 body="gone"; return done
      net.receiveSome conn=back data=piece seconds=3
        | eof | failed => close it=back; https.answer status=502 body="nothing"; return done
      https.relay seconds=5 wait=3
      return done
    | other => https.answer status=404 body="not here"; return done

tsu part visit (conn : connection, back : nat) -> done
  tlsServer.currentIdentity
    | missing => close it=conn; return done
  tlsServer.agree seconds=3
    | failed => noted; print; return done
  https.readHead seconds=3
    | tooLong => https.refuse status=431 body="too long"; return done
    | late => https.answer status=408 body="late"; return done
    | gone => close it=conn; return done
  answer
  return done
tsu part guest (conn : connection, seat : door.seat, back : nat) -> done
  visit
  door.leave
  return done

tsu main
  arguments
    | err => exit status=9
  portOf
  loadFile name=".cert" data=certificate
    | missing | err => exit status=8
  loadFile name=".key" data=key
    | missing | err => exit status=8
  identityIn
    | bad => exit status=7
  loadFile name=".cert2" data=certificate
    | missing => nop
    | err => exit status=8
    | ok =>
      loadFile name=".key2" data=key
        | missing | err => exit status=8
      identityIn identity=other
        | bad => exit status=7
      joinIdentities
        | bad => exit status=6
  tlsServer.setIdentity
  net.listenOn
    | failed => exit status=6
  repeat
    door.next most=300
      | over | failed => exit status=5
    guest.spawn
'''
with tempfile.TemporaryDirectory() as d:
    def sh(*a): return subprocess.run(a, cwd=d, check=True, capture_output=True)
    def key(n, *how): sh("openssl", "genpkey", "-out", n + ".key", *(how or ("-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256")))
    def root(n): key(n); sh("openssl", "req", "-x509", "-new", "-key", n + ".key", "-subj", "/CN=" + n, "-days", "30", "-out", n + ".pem", "-addext", "basicConstraints=critical,CA:TRUE", "-addext", "keyUsage=critical,keyCertSign")
    def cert(n, by, ext, *how):
        key(n, *how); sh("openssl", "req", "-new", "-key", n + ".key", "-subj", "/CN=" + n, "-out", n + ".csr"); open(f"{d}/{n}.ext", "w").write(ext)
        sh("openssl", "x509", "-req", "-in", n + ".csr", "-CA", by + ".pem", "-CAkey", by + ".key", "-CAcreateserial", "-extfile", n + ".ext", "-days", "30", "-out", n + ".pem")
    root("ca"); cert("middle", "ca", "basicConstraints=critical,CA:TRUE\nkeyUsage=keyCertSign\n"); own = "subjectAltName=DNS:good.test,IP:127.0.0.1\n"
    cert("good", "middle", own); cert("rsa", "ca", own, "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:2048"); cert("ed", "ca", own, "-algorithm", "ED25519"); cert("weak", "ca", own, "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:1024")
    read = lambda n: open(d + "/" + n, "rb").read(); chain = read("good.pem") + read("middle.pem")
    ok, out = build.build(d, "server", PROGRAM.replace("tlsServer.agree ", "tlsServer.agreeApart ") if "apart" in sys.argv[2:] else PROGRAM, "module\npublic import Tsunagi\npublic import TsunagiHttp.Https\n" + ("inside" in sys.argv[2:]) * "public import Tsunagi.TlsInside\n" + "public section\nopen Tsunagi\n"); check("builds", ok, out)
    if not ok: sys.exit(1)
    running = []
    def start(name, port, c, k, more={}, **env):
        w = f"{d}/{name}"; os.mkdir(w); open(w + "/.cert", "wb").write(c); open(w + "/.key", "wb").write(k)
        for f, b in more.items(): open(f"{w}/{f}", "wb").write(b)
        p = subprocess.Popen([d + "/server", str(port), str(PORT + 1)], cwd=w, stdin=subprocess.DEVNULL, stderr=open(w + "/log", "w"), env={**{k: v for k, v in os.environ.items() if k == "LD_LIBRARY_PATH"}, **env}, start_new_session=True); running.append(p); return p
    def up(port):
        for _ in range(100):
            try: socket.create_connection(("127.0.0.1", port), 1).close(); return True
            except OSError: time.sleep(.05)
    pattern = bytes(range(251)); body = lambda n: (pattern * (n // 251 + 1))[:n]; good = b"GET /size/5 HTTP/1.0\r\n\r\n"
    trust = ssl.create_default_context(cafile=d + "/ca.pem")
    def plain(timeout=15): return socket.create_connection(("127.0.0.1", PORT), timeout)
    def client(c=trust, s=None): return c.wrap_socket(s or plain(), server_hostname="good.test", suppress_ragged_eofs=False)
    def rest(s):
        b = b""
        while p := s.recv(65536): b += p
        return b
    def ask(data, c=trust, s=None):
        with client(c, s) as x: x.sendall(data); return rest(x)  # this raises if it is cut off
    def after(r): return r.partition(b"\r\n\r\n")[2]
    tests = []
    def test(f): tests.append(f)
    def fails(f, *kinds):
        try: r = f()
        except kinds or (OSError,) as e: return e
        return None if r == b"" else r
    try:
        # What is no pair of a certificate and its key. The program must say no, and never ask anybody for a password.
        sh("openssl", "pkcs8", "-topk8", "-in", "good.key", "-passout", "pass:abc", "-out", "locked.key")
        def refused(n, c, k):
            p = start("no " + n, PORT + 1, c, k)
            try: code = p.wait(10)
            except subprocess.TimeoutExpired: p.kill(); code = "runs"
            check("no pair: " + n, code == 7, code)
        with concurrent.futures.ThreadPoolExecutor(4) as pool: list(pool.map(lambda a: refused(*a), [
            ("another key", chain, read("rsa.key")), ("a key with a password", chain, read("locked.key")), ("no certificate", b"", read("good.key")), ("no key", chain, b""), ("exchanged", read("good.key"), chain),
            ("the wrong order", read("middle.pem") + read("good.pem"), read("good.key")), ("a broken one behind", chain + b"-----BEGIN CERTIFICATE-----\nAAAA\n-----END CERTIFICATE-----\n", read("good.key")),
            ("noise", os.urandom(5000), os.urandom(5000)), ("a weak key", read("weak.pem"), read("weak.key"))]))
        # The same in front of a real terminal, where OpenSSL would ask.
        w = d + "/no a key with a password"; pid, tty = pty.fork()
        if pid == 0: os.chdir(w); os.execv(d + "/server", ["server", str(PORT), "0"])
        said = b""; code = None; t = time.time()
        while code is None and time.time() - t < 5:
            if select.select([tty], [], [], .1)[0]:
                try: said += os.read(tty, 999)
                except OSError: pass
            p, status = os.waitpid(pid, os.WNOHANG); code = os.waitstatus_to_exitcode(status) if p else None
        if code is None: os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0)
        os.close(tty); check("nobody is asked for a password", code == 7 and said == b"", (code, said))
        for n in ("rsa", "ed"):
            p = start(n, PORT, read(n + ".pem"), read(n + ".key")); up(PORT); r = ask(good); check("a certificate of the kind " + n, after(r) == body(5), r); p.kill(); p.wait()
        open(d + "/evil.cnf", "w").write("openssl_conf = a\n[a]\nssl_conf = b\n[b]\nsystem_default = c\n[c]\nMinProtocol = TLSv1\nCipherString = ALL:@SECLEVEL=0\n")
        server = start("main", PORT, chain, read("good.key"), OPENSSL_CONF=d + "/evil.cnf"); check("starts", up(PORT) and server.poll() is None); log = d + "/main/log"
        V = ssl.TLSVersion
        def version(v, want):
            c = ssl.create_default_context(cafile=d + "/ca.pem"); c.set_ciphers("ALL:@SECLEVEL=0"); c.minimum_version = c.maximum_version = v
            e = fails(lambda: ask(good, c)); check(v.name, (after(e) == body(5) if isinstance(e, bytes) else False) if want else isinstance(e, OSError) and "ALERT" in str(e).upper(), e)
        for v, w in ((V.TLSv1_3, True), (V.TLSv1_2, True), (V.TLSv1_1, False), (V.TLSv1, False)): test(lambda v=v, w=w: version(v, w))
        test(lambda: check("a client that does not know us gives up", isinstance(fails(lambda: ask(good, ssl.create_default_context())), ssl.SSLCertVerificationError)))
        def curl():
            r = subprocess.run(["curl", "-sS", "--cacert", d + "/ca.pem", "--resolve", f"good.test:{PORT}:127.0.0.1", f"https://good.test:{PORT}/size/1000"], capture_output=True, timeout=20); check("curl", r.stdout == body(1000) and not r.stderr, r)
        test(curl)
        def large(): r = after(ask(b"GET /size/30000000 HTTP/1.0\r\n\r\n")); check("30 MB, and a proper end", r == body(30000000), len(r))
        test(large)
        def short():
            with client() as x: x.sendall(b"GET /short/7 HTTP/1.0\r\n\r\n"); r = rest(x); check("less than the head said: the client can see it", b"Content-Length: 8\r" in r and len(after(r)) == 7, r)
        test(short)
        def slow(n, pause):
            with client() as x:
                x.sendall(b"GET /size/%d HTTP/1.0\r\n\r\n" % n); h = hashlib.sha256(); got = b""
                while p := x.recv(65536): got += p; time.sleep(pause)
                check(f"{n} bytes to one who is slow, and a proper end", after(got) == body(n), len(got))
        for n in (8000000, 131000, 131072, 260000, 262144, 300000): test(lambda n=n: slow(n, .005))
        def upload(n):
            b = body(n); s = 7
            for c in b: s = (s * 31 + c) % 1000003
            r = after(ask(b"POST /body HTTP/1.0\r\nContent-Length: %d\r\n\r\n" % n + b)); check(f"{n} bytes from the client", r == b"%d %d" % (n, s), r)
        for n in (0, 1, 129, 1000, 16384, 16385, 2000000): test(lambda n=n: upload(n))
        def toolong(): r = ask(b"POST /body HTTP/1.0\r\nContent-Length: 5000000\r\n\r\n" + b"x" * 5000000); check("a body that is too long: the answer comes all the same", r.startswith(b"HTTP/1.1 413") and after(r) == b"too long", r)
        test(toolong)
        test(lambda: (lambda r: check("a head that is too long", b" 431 " in r[:20], r[:99]))(ask(b"GET / HTTP/1.0\r\n" + b"a: b\r\n" * 5000)))
        def bits():
            with client() as x:
                for b in good: x.sendall(bytes([b])); time.sleep(.02)
                check("a request byte by byte", after(rest(x)) == body(5))
        test(bits)
        def late(first):
            with client() as x:
                x.sendall(first); t = time.time(); r = rest(x); t = time.time() - t; check(f"it does not wait for ever after {first[:9]}", b" 408 " in r[:20] and 2 < t < 6, (r, t))
        test(lambda: late(b"GET / HT")); test(lambda: late(b"POST /body HTTP/1.0\r\nContent-Length: 9\r\n\r\nabc")); test(lambda: late(b""))
        def broken(n, data, wait=False):
            with plain() as x:
                t = time.time(); x.sendall(data); r = b""
                try:
                    while p := x.recv(999): r += p
                except OSError: pass
                t = time.time() - t; check("no TLS: " + n, b"HTTP" not in r and t < (6 if wait else 2), (r, t))
        test(lambda: broken("HTTP", good)); test(lambda: broken("noise", os.urandom(3000))); test(lambda: broken("nothing", b"", True)); test(lambda: broken("half a word", b"\x16\x03\x01\x02\x00\x01", True)); test(lambda: broken("an endless one", b"\x16\x03\x01\xff\xff" + b"\x01" * 100000))
        def drip():
            with plain() as x:
                t = time.time()
                try:
                    x.sendall(b"\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03")
                    while time.time() - t < 12: x.sendall(b"a"); time.sleep(.1)
                except OSError: pass
                check("a greeting byte by byte has an end", time.time() - t < 6, time.time() - t)
        test(drip)
        def others():
            l = [plain() for _ in range(150)]; t = time.time(); r = after(ask(good)); t = time.time() - t; check("150 silent ones do not stop the others", r == body(5) and t < 1, t); [x.close() for x in l]
        test(others)
        def secret():
            seen = []; through = tap(lambda b: (seen.append(b), b)[1]); r = ask(b"GET /size/5000 HTTP/1.0\r\nX: topsecret\r\n\r\n", s=through)
            all_ = b"".join(seen); check("nobody on the way can read it", after(r) == body(5000) and b"topsecret" not in all_ and body(100) not in all_ and b"Content-Length" not in all_)
        def tap(change, back=lambda b: b):
            a, b = socket.socketpair(); a.settimeout(15); y = plain()
            def go(x, y, f):
                try:
                    while p := x.recv(65536):
                        p = f(p)
                        if p is None: break
                        y.sendall(p)
                except OSError: pass
                for z in (x, y):
                    try: z.shutdown(socket.SHUT_RDWR)
                    except OSError: pass
            threading.Thread(target=go, args=(b, y, change), daemon=True).start(); threading.Thread(target=go, args=(y, b, back), daemon=True).start(); return a
        test(secret)
        def changed(where, up_):
            at = [0]
            def flip(b):
                i = where - at[0]; at[0] += len(b); return b[:i] + bytes([b[i] ^ 1]) + b[i + 1:] if 0 <= i < len(b) else b
            data = b"POST /body HTTP/1.0\r\nContent-Length: 2000\r\n\r\n" + b"x" * 2000 if up_ else b"GET /size/20000 HTTP/1.0\r\n\r\n"
            r = fails(lambda: ask(data, s=tap(flip) if up_ else tap(lambda b: b, flip))); check(f"byte {where} {'to' if up_ else 'from'} the server is changed", isinstance(r, OSError), r)
        for w in (0, 3, 50, 300, 900, 1500, 2500): test(lambda w=w: changed(w, True))
        for w in (0, 60, 200, 700, 1300, 9000): test(lambda w=w: changed(w, False))
        def cut():
            # Somebody cuts off what the client sends: the server must not take it for all. It has no answer then.
            at = [0]
            def stop(b): at[0] += len(b); return b if at[0] < 1500 else None
            r = fails(lambda: ask(b"POST /body HTTP/1.0\r\nContent-Length: 90000\r\n\r\n" + b"x" * 90000, s=tap(stop))); check("cut off on the way", isinstance(r, OSError), r)
        test(cut)
        def ends():
            with client() as x:
                x.sendall(b"POST /body HTTP/1.0\r\nContent-Length: 9\r\n\r\nabc")
                try: x.unwrap()
                except OSError: pass
            check("an end in the middle", after(ask(good)) == body(5))
        test(ends)
        def resumes(v):
            c = ssl.create_default_context(cafile=d + "/ca.pem"); c.maximum_version = v
            with client(c) as x: x.sendall(good); rest(x); old = x.session
            with c.wrap_socket(plain(), server_hostname="good.test", session=old) as x: x.sendall(good); r = rest(x); check(f"nothing is kept for the next time, {v.name}", not x.session_reused and after(r) == body(5), r)
        test(lambda: resumes(V.TLSv1_2)); test(lambda: resumes(V.TLSv1_3))
        def openssl(letter, *how):
            p = subprocess.Popen(["openssl", "s_client", "-connect", f"127.0.0.1:{PORT}", "-CAfile", d + "/ca.pem", *how], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            time.sleep(.5); p.stdin.write(b"GET /size/5 HTTP/1.0\n"); p.stdin.flush(); time.sleep(.2); p.stdin.write(letter + b"\n"); p.stdin.flush(); time.sleep(.3)
            try: p.stdin.write(b"\n"); p.stdin.flush(); time.sleep(.5); p.stdin.close()
            except OSError: pass
            try: return p.stdout.read()
            finally: p.kill()
        test(lambda: (lambda r: check("new keys in the middle", body(5) in r, r[-900:]))(openssl(b"K", "-tls1_3", "-crlf")))
        test(lambda: (lambda r: check("no second agreement", b"no renegotiation" in r.lower() and body(5) not in r, r[-900:]))(openssl(b"R", "-tls1_2", "-crlf")))
        # A server behind, without TLS.
        behind = socket.socket(); behind.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1); behind.bind(("127.0.0.1", PORT + 1)); behind.listen(9); turns = [True, False]
        def serve_behind():
            for whole in turns:
                x, _ = behind.accept(); x.recv(999); x.sendall(b"HTTP/1.0 200 OK\r\n\r\n" + b"y" * 300000); time.sleep(.3)
                if not whole: x.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, b"\1\0\0\0\0\0\0\0")
                x.close()
        def relays():
            threading.Thread(target=serve_behind, daemon=True).start(); r = after(ask(b"GET /relay HTTP/1.0\r\n\r\n")); check("passes on what another server says", r == b"y" * 300000, len(r))
            r = fails(lambda: ask(b"GET /relay HTTP/1.0\r\n\r\n")); check("the server behind breaks off: the client can see it", isinstance(r, ssl.SSLError), r)
        test(relays)
        with concurrent.futures.ThreadPoolExecutor(10) as pool:
            for f in [pool.submit(t) for t in tests]:
                try: f.result()
                except Exception as e: check("no accident", False, "".join(traceback.format_exception(e))[-900:])
        said = open(log).read(); check("it says why", "TLS does not work" in said and "it took too long" in said and "broke off" in said, said[-500:])
        # One server with several names, and one that gets new certificates all the time.
        cert("two", "ca", "subjectAltName=DNS:two.test,DNS:*.two.test\n")
        def with_name(name, v=None, port=PORT + 1):
            c = ssl.create_default_context(cafile=d + "/ca.pem"); c.check_hostname = False
            if v: c.maximum_version = v
            with c.wrap_socket(socket.create_connection(("127.0.0.1", port), 10), server_hostname=name) as x:
                shown = [b for a, b in x.getpeercert()["subjectAltName"]]; x.sendall(good); return shown[0], after(rest(x)) == body(5)
        behind.close(); p = start("several", PORT + 1, chain, read("good.key"), {".cert2": read("two.pem"), ".key2": read("two.key")})
        check("starts with two", up(PORT + 1) and p.poll() is None)
        for name, want in (("good.test", "good.test"), ("two.test", "two.test"), ("TWO.test", "two.test"), ("a.two.test", "two.test"), ("a.b.two.test", "good.test"), ("other.test", "good.test"), (None, "good.test")):
            for v in (V.TLSv1_2, V.TLSv1_3): r = with_name(name, v); check(f"the certificate for {name}, {v.name}", r == (want, True), r)
        p.kill(); p.wait()
        # Many. Nothing is left behind.
        def state(): return len(os.listdir(f"/proc/{server.pid}/fd")), int(re.search(r"VmRSS:\s*(\d+)", open(f"/proc/{server.pid}/status").read())[1])
        def many(n):
            with concurrent.futures.ThreadPoolExecutor(8) as pool: return all(pool.map(lambda i: (after(ask(good)) == body(5)) if i % 4 else (broke(), True)[1], range(n)))
        def broke():
            with plain() as x: x.sendall(b"\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03")
        time.sleep(.5); one = many(400); time.sleep(.3); a = state(); t = time.time(); two = many(2000); t = time.time() - t; time.sleep(.3); b = state()
        check("2000 connections, and nothing is left behind", one and two and b[0] <= a[0] and b[1] - a[1] < 8000, (one, two, a, b)); print(f"{2000 / t:.0f} connections a second, {b[1] // 1024} MB")
        def rss(): return state()[1]
        def renew(n): return after(ask(b"GET /again/%d HTTP/1.0\r\n\r\n" % n))
        r = renew(200); a = rss(); ok = r == b"renewed" and all(renew(200) == b"renewed" and after(ask(good)) == body(5) for _ in range(10)); b = rss(); check("2000 new certificates, and nothing is left behind", ok and b - a < 4000, (r, ok, a, b))
        # Here each new certificate is used by a connection, which must let it go again.
        ok = all(renew(1) == b"renewed" for _ in range(100)); a = rss(); ok = ok and all(renew(1) == b"renewed" for _ in range(1000)); b = rss(); check("1000 more, each with a connection", ok and b - a < 4000, (ok, a, b))
        check("it still runs", server.poll() is None)
    finally:
        for p in running:
            if p.poll() is None: p.kill()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
