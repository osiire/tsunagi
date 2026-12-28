#!/usr/bin/env python3
"""tls.py FETCH [inside]: who is believed, and what happens when somebody on the way cuts, changes or delays. All servers are our own."""
import build, concurrent.futures, hashlib, os, socket, ssl, subprocess, sys, tempfile, threading, time
fetch = os.path.abspath(sys.argv[1]); # With LD_LIBRARY_PATH, it is tried with the OpenSSL that is there.
OTHER = {k: v for k, v in os.environ.items() if k == "LD_LIBRARY_PATH"}; INSIDE = sys.argv[2:] == ["inside"]; failed = 0; lock = threading.Lock()
def check(n, ok, got=""):
    global failed
    with lock: failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1500])
PROGRAM = '''tsu function readArguments (arguments : texts) -> ok (where_ : text, host : text, text : text, times : nat, size : nat) | bad :=
  match arguments with | [a, b, c, n, s] => ok a b c (n.toNat?.getD 0) (s.toNat?.getD 0) | _ => bad
tsu function big (size : nat) -> ok (data : bytes) := ok ⟨Array.ofFn fun i : Fin size => .ofNat (i.val % 251)⟩
tsu function count (times : nat) -> more (times : nat) | done := if times == 0 then done else more (times - 1)
tsu main (outside : outside)
  arguments
    | err => exit status=9
  readArguments
    | bad => exit status=9
  address text=where_
    | bad => exit status=9
  placeOf
    | bad => exit status=9
  loadFile
    | missing | err => exit status=9
  trustIn
    | bad => exit status=8
  big
  repeat
    count
      | done => break
    tls.connectTo seconds=5
      | failed => reasonText; print; exit status=3
    tls.sendAll seconds=5
      | failed => close it=conn; reasonText; print; exit status=4
    repeat
      tls.receiveSome seconds=5 data=answer
        | got =>
          write data=answer
            | err => tls.close; exit status=5
          continue
        | eof => tls.close; break
        | cut => close it=conn; exit status=6
        | failed => close it=conn; exit status=7
  usage
    | err => exit status=9
  mega
  print
  exit status=0
'''.replace("tsu main", "tsu function mega (memory : nat) -> ok (text : text) := ok (toString (memory / 1048576))\ntsu main", 1)
with tempfile.TemporaryDirectory() as d:
    def sh(*a, **k): return subprocess.run(a, cwd=d, check=True, capture_output=True, **k)
    def key(n): sh("openssl", "ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", n + ".key")
    def root(n):
        key(n); sh("openssl", "req", "-x509", "-new", "-key", n + ".key", "-subj", "/CN=" + n, "-days", "30", "-out", n + ".pem", "-addext", "basicConstraints=critical,CA:TRUE", "-addext", "keyUsage=critical,keyCertSign")
    def cert(n, by, names="DNS:good.test", extra="", when=("-days", "30"), cn="somebody"):
        key(n); sh("openssl", "req", "-new", "-key", n + ".key", "-subj", "/CN=" + cn, "-out", n + ".csr")
        open(f"{d}/{n}.ext", "w").write((f"subjectAltName={names}\n" if names else "") + (extra or "basicConstraints=CA:FALSE\n"))
        sh("openssl", "x509", "-req", "-in", n + ".csr", "-CA", by + ".pem", "-CAkey", by + ".key", "-CAcreateserial", "-extfile", n + ".ext", "-out", n + ".pem", *when)
        open(f"{d}/{n}.chain", "w").write(open(f"{d}/{n}.pem").read() + (open(f"{d}/{by}.pem").read() if by not in ("ca", "stranger") else ""))
    root("ca"); root("stranger")
    cert("good", "ca"); cert("star", "ca", "DNS:*.good.test"); cert("half", "ca", "DNS:g*d.test"); cert("ip", "ca", "IP:127.0.0.1"); cert("ip6", "ca", "IP:::1"); cert("other", "ca", "DNS:other.test"); cert("cn", "ca", "", cn="good.test")
    cert("old", "ca", when=("-not_before", "20200101000000Z", "-not_after", "20210101000000Z")); cert("new", "ca", when=("-not_before", "20990101000000Z", "-not_after", "21000101000000Z"))
    cert("unknown", "stranger"); cert("client", "ca", extra="extendedKeyUsage=clientAuth\n"); cert("middle", "ca", "DNS:middle", "basicConstraints=critical,CA:TRUE\nkeyUsage=keyCertSign\n"); cert("chained", "middle"); cert("fake", "good")
    cert("zero", "ca", "DNS:good.test.evil.test")
    page = b"HTTP/1.0 200 OK\r\nContent-Length: 5\r\n\r\nhello"; names = []
    def serve(talk, name="good", context=None, times=1, raw=False, six=False):
        """Gives an address. `talk` gets each connection, with TLS already if not `raw`."""
        s = socket.socket(socket.AF_INET6 if six else socket.AF_INET); s.bind(("::1" if six else "127.0.0.1", 0)); s.listen(64)
        if not raw:
            c = context or ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); c.load_cert_chain(f"{d}/{name}.chain", f"{d}/{name}.key"); c.sni_callback = lambda o, n, _: names.append(n)
        def one(x):
            try:
                x.settimeout(20); x.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                if not raw: x = c.wrap_socket(x, server_side=True)
                talk(x)
            except (OSError, ssl.SSLError): pass
            finally: x.close()
        def loop():
            for _ in range(times): x, _ = s.accept(); threading.Thread(target=one, args=(x,), daemon=True).start()
            s.close()
        threading.Thread(target=loop, daemon=True).start(); return ("[::1]:%d" if six else "127.0.0.1:%d") % s.getsockname()[1]
    def head(x):
        b = b""
        while b"\r\n\r\n" not in b:
            p = x.recv(65536)
            if not p: break
            b += p
        return b
    def answer(data, bye=True):
        def talk(x):
            head(x); x.sendall(data)
            if bye: x.unwrap()
            else: x.shutdown(socket.SHUT_RDWR) if not isinstance(x, ssl.SSLSocket) else os.close(x.detach())
        return talk
    def get(address, host="good.test", trust="ca.pem", path="/", **env):
        r = subprocess.run([fetch, f"https://{host}{path}", *([address] if address else [])], cwd=d, env={"SSL_CERT_FILE": trust, **OTHER, **env}, capture_output=True, timeout=40); return r.returncode, r.stdout, r.stderr.decode()
    tests = []
    def test(f): tests.append(f)
    good = (0, b"hello", "")
    def believed(what, want, name="good", host="good.test", **k): test(lambda: (lambda r: check(what, r == good if want is None else r[0] == 3 and r[1] == b"" and want in r[2], r))(get(serve(answer(page), name), host, **k)))
    believed("a good certificate", None); believed("for all names below", None, "star", "www.good.test"); believed("an address", None, "ip", "127.0.0.1"); believed("through somebody in between", None, "chained")
    believed("the name in other letters", None, host="GOOD.test")
    name = "another name"; believed("another name", name, "other"); believed("a name below", name, host="www.good.test"); believed("not two names below", name, "star", "a.b.good.test"); believed("nor the name itself", name, "star"); believed("half a star", name, "half", "good.test")
    believed("the name only in the old place", name, "cn"); believed("a longer name", name, "zero"); believed("an address without a certificate for it", name, host="127.0.0.1"); believed("a name with a certificate for an address", name, "ip")
    believed("too old", "too old", "old"); believed("too new", "not valid yet", "new"); nobody = "nobody that we trust"; believed("a stranger", nobody, "unknown"); believed("we trust somebody else", nobody, trust="stranger.pem"); believed("it says so itself", nobody, "unknown", trust="ca.pem")
    believed("a certificate for clients", "certificate is wrong", "client"); believed("signed by one who may not", "certificate is wrong", "fake")
    believed("both are trusted", None, "unknown", trust="both.pem"); open(d + "/both.pem", "w").write(open(d + "/ca.pem").read() + open(d + "/stranger.pem").read())
    open(d + "/broken.pem", "w").write(open(d + "/ca.pem").read() + "-----BEGIN CERTIFICATE-----\nAAAA\n-----END CERTIFICATE-----\n"); open(d + "/empty.pem", "w").close(); open(d + "/noise.pem", "wb").write(os.urandom(9999))
    for f in ("broken.pem", "empty.pem", "noise.pem", "missing.pem", "."): test(lambda f=f: (lambda r: check(f"nobody to trust: {f}", r[0] == 2 and "nobody to trust" in r[2], r))(get("127.0.0.1:1", trust=f)))
    def version(lo, hi, want):
        c = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); c.set_ciphers("ALL:@SECLEVEL=0"); c.minimum_version = lo; c.maximum_version = hi; r = get(serve(answer(page), context=c)); check(f"{lo.name} to {hi.name}", (r == good) == want and (want or r[0] == 3), r)
    V = ssl.TLSVersion; import warnings; warnings.simplefilter("ignore")
    test(lambda: version(V.TLSv1_2, V.TLSv1_2, True)); test(lambda: version(V.TLSv1_3, V.TLSv1_3, True)); test(lambda: version(V.TLSv1, V.TLSv1_1, False))
    def result(what, address, code, body=None, says=None, **k): test(lambda: (lambda r: check(what, r[0] == code and (body is None or r[1] == body) and (says is None or says in r[2]), r))(get(address() if callable(address) else address, **k)))
    huge = os.urandom(1000) * 30000; H = b"HTTP/1.0 200 OK\r\n\r\n"
    result("30 MB", lambda: serve(answer(b"HTTP/1.0 200 OK\r\nContent-Length: %d\r\n\r\n" % len(huge) + huge)), 0, huge); result("30 MB to the end", lambda: serve(answer(H + huge)), 0, huge)
    result("a proper end", lambda: serve(answer(H + b"abc")), 0, b"abc"); result("cut off, and nobody said how long it is", lambda: serve(answer(H + b"abc", bye=False)), 4, b"abc", "cut off"); result("cut off before the length", lambda: serve(answer(page[:-1], bye=False)), 4, b"hell")
    result("an end before the length", lambda: serve(answer(page[:-1])), 4, b"hell"); result("complete, then broken off", lambda: serve(answer(page, bye=False)), 0, b"hello"); result("cut in the head", lambda: serve(answer(b"HTTP/1.0 200 OK\r\n", bye=False)), 4); result("more than it said", lambda: serve(answer(page + b"xyz")), 0, b"hello")
    result("not found", lambda: serve(answer(b"HTTP/1.1 404 No\r\nContent-Length: 2\r\n\r\nno")), 1, b"no"); result("no web server", lambda: serve(answer(b"220 mail\r\n\r\n")), 3); result("two lengths", lambda: serve(answer(b"HTTP/1.0 200 OK\r\nContent-Length: 1\r\ncontent-length: 5\r\n\r\nhello")), 3); result("an endless head", lambda: serve(answer(b"HTTP/1.0 200 OK\r\n" + b"a: b\r\n" * 100000)), 3)
    result("nobody there", "127.0.0.1:1", 3, b"", "nobody listens"); result("no TLS there", lambda: serve(lambda x: (x.recv(999), x.sendall(page)), raw=True), 3, b"", "TLS does not work"); result("it ends at once", lambda: serve(lambda x: x.recv(9999), raw=True), 3, b"", "broke off"); result("it says nothing", lambda: serve(lambda x: time.sleep(15), raw=True), 3, b"", "too long")
    def drip(x):
        x.recv(9999)
        for _ in range(200): x.sendall(b"\x16" if _ == 0 else b"\x03"); time.sleep(.1)
    result("nonsense, slowly", lambda: serve(drip, raw=True), 3, b"")
    # Somebody on the way.
    def between(change, size=65536):
        to = serve(answer(b"HTTP/1.0 200 OK\r\nContent-Length: 100000\r\n\r\n" + b"x" * 100000)); host, port = to.split(":")
        def talk(x):
            y = socket.create_connection((host, int(port)))
            def up():
                try:
                    while b := x.recv(65536): y.sendall(b)
                except OSError: pass
            threading.Thread(target=up, daemon=True).start(); at = 0
            while b := y.recv(size):
                b2 = change(at, b); at += len(b)
                if b2 is None: x.shutdown(socket.SHUT_WR); break
                x.sendall(b2)
        return serve(talk, raw=True)
    def flip(where): return lambda at, b: b if not at <= where < at + len(b) else b[:where - at] + bytes([b[where - at] ^ 1]) + b[where - at + 1:]
    def tampered(where): r = get(between(flip(where))); check(f"byte {where} is changed", r[0] == 3 and r[1] == b"x" * len(r[1]) and len(r[1]) < 100000 and "TLS does not work" in r[2], (r[0], len(r[1]), r[2]))
    for where in (0, 5, 60, 300, 700, 3000, 50000, 90000): test(lambda where=where: tampered(where))
    def cut(where): r = get(between(lambda at, b: b if at + len(b) <= where else None, 100)); check(f"cut after {where}", r[0] == (3 if where < 1000 else 4) and len(r[1]) < 100000, (r[0], len(r[1]), r[2]))
    for where in (100, 400, 20000, 80000): test(lambda where=where: cut(where))
    test(lambda: (lambda r: check("in pieces of 7 bytes", r[0] == 0 and r[1] == b"x" * 100000, (r[0], len(r[1]), r[2])))(get(between(lambda at, b: b, 7))))
    # Which OpenSSL. One in the program is there in any case. Else it says so if there is none, or one without all that we need.
    def which():
        print(subprocess.run([fetch, "--version"], capture_output=True, text=True).stderr.strip())
        r = subprocess.run([fetch, "--version"], capture_output=True, text=True); mine = subprocess.run(["openssl", "version"], capture_output=True, text=True).stdout.partition(" (")[0].strip()
        check("which OpenSSL", r.returncode == 0 and (r.stdout + r.stderr).strip().startswith(("OpenSSL 3.", "OpenSSL 4.")) and (INSIDE or OTHER or (r.stdout + r.stderr).strip() == mine), (r, mine))
        os.mkdir(d + "/lib"); open(d + "/lib/none.c", "w").write("const char *OpenSSL_version(int n) { return \"wrong\"; }\n"); [sh("cc", "-shared", "-fPIC", "-o", f"lib/libssl.so.{n}", "lib/none.c") for n in (3, 4)]
        r = get(serve(answer(page)), LD_LIBRARY_PATH=d + "/lib"); check("without a good OpenSSL", r == good if INSIDE else r[0] == 2 and r[1] == b"" and "libssl.so.3" in r[2], r)
        env = {k: v for k, v in os.environ.items()}; r = subprocess.run([d + "/echo", "127.0.0.1:1", "good.test", d + "/ca.pem", "1", "1"], env={**env, "LD_LIBRARY_PATH": d + "/lib"}, capture_output=True, text=True); check("nobody to trust without it", r.returncode == (3 if INSIDE else 8), r)
    # IPv6, and names that have both kinds of addresses.
    test(lambda: (lambda r: check("IPv6", r == good, r))(get(serve(answer(page), six=True))))
    def url(name, want, host="[::1]"):
        a = serve(answer(page), name, six=True); r = get(None, f"{host}:{a.rpartition(':')[2]}"); check(f"{host} with the certificate {name}", r == good if want is None else r[0] == 3 and want in r[2], r)
    test(lambda: url("ip6", None)); test(lambda: url("ip6", None, "[0:0::0:1]")); test(lambda: url("ip", "another name")); test(lambda: url("good", "another name"))
    hosts = []; test(lambda: (lambda a: (get(a, "[::1]:" + a.rpartition(":")[2]), check("the request to an IPv6 address", hosts and b"\r\nHost: " + a.encode() + b"\r\n" in hosts[0], hosts)))(serve(lambda x: (hosts.append(head(x)), x.sendall(page), x.unwrap()), "ip6", six=True)))
    def dns(answers):
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.bind(("127.0.0.1", 0)); s.settimeout(30); asked = []
        def loop():
            try:
                while True:
                    q, a = s.recvfrom(999); kind = q[-3]; l = answers.get(kind, []); asked.append(kind)
                    s.sendto(q[:2] + b"\x81\x80\0\1" + bytes([0, len(l), 0, 0, 0, 0]) + q[12:] + b"".join(b"\xc0\x0c\0" + bytes([kind]) + b"\0\1\0\0\0\1" + bytes([0, len(x)]) + x for x in l), a)
            except OSError: pass
        threading.Thread(target=loop, daemon=True).start(); return "127.0.0.1:%d" % s.getsockname()[1], asked
    four, six, dead = bytes([127, 0, 0, 1]), bytes(15) + b"\1", bytes([127, 0, 0, 9])
    def named(what, answers, listens, want, kinds):
        a = serve(answer(page), six=listens); server, asked = dns(answers); r = get(None, "good.test:" + a.rpartition(":")[2], **build.names(server)); check(what, (r == good if want is None else r[0] == 3 and want in r[2]) and asked == kinds, (r, asked))
    test(lambda: named("a name with IPv4", {1: [four], 28: [six]}, False, None, [1])); test(lambda: named("a name with IPv6 only", {28: [six]}, True, None, [1, 28]))
    test(lambda: named("nobody at the first address", {1: [dead, four]}, False, None, [1])); test(lambda: named("nobody at IPv4", {1: [dead, four], 28: [six]}, True, None, [1, 28]))
    test(lambda: named("nobody anywhere", {1: [dead], 28: [six]}, False, "good.test: nobody listens there", [1, 28])); test(lambda: named("no address", {}, False, "good.test: it has no address", [1, 28])); test(lambda: named("only three of them", {1: [dead] * 3 + [four]}, False, "nobody listens", [1, 28]))
    # Certificates that were called back. The lists lie at a web server, and each of its paths can be spoiled.
    import http.server
    web = {}; fetched = []
    class Lists(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            fetched.append(self.path); f = web.get(self.path)
            if f is None: self.send_error(404); return
            if callable(f): f(self); return
            self.send_response(200); self.send_header("Content-Length", str(len(f))); self.end_headers(); self.wfile.write(f)
        def log_message(self, *a): pass
    at = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Lists); at.handle_error = lambda *a: None; threading.Thread(target=at.serve_forever, daemon=True).start(); place = "http://127.0.0.1:%d/" % at.server_port
    def signer(n, by=None, extra="", usage="keyCertSign,cRLSign"):
        if by: cert(n, by, "DNS:" + n, f"basicConstraints=critical,CA:TRUE\nkeyUsage=critical,{usage}\n" + extra)
        else: key(n); sh("openssl", "req", "-x509", "-new", "-key", n + ".key", "-subj", "/CN=" + n, "-days", "30", "-out", n + ".pem", "-addext", "basicConstraints=critical,CA:TRUE", "-addext", "keyUsage=critical," + usage)
    def serial(n): return sh("openssl", "x509", "-in", n + ".pem", "-noout", "-serial", text=True).stdout.strip().split("=")[1]
    counter = [0]
    def crl(by, gone=(), only=None, when=("-crldays", "9")):
        counter[0] += 1; n = f"list{counter[0]}"
        open(f"{d}/{n}.idx", "w").write("".join(f"R\t491231000000Z\t260101000000Z\t{x}\tunknown\t/CN=x\n" for x in gone)); open(f"{d}/{n}.no", "w").write("%04X\n" % (0x1000 + counter[0]))
        open(f"{d}/{n}.cnf", "w").write(f"[ca]\ndefault_ca=d\n[d]\ndatabase={d}/{n}.idx\ncrlnumber={d}/{n}.no\ndefault_md=sha256\ncrl_extensions=e\n[e]\nauthorityKeyIdentifier=keyid\n" + (f"issuingDistributionPoint=critical,@i\n[i]\nfullname=URI:{only}\n" if only else ""))
        sh("openssl", "ca", "-config", n + ".cnf", "-gencrl", "-cert", by + ".pem", "-keyfile", by + ".key", "-out", n + ".pem", *when); return sh("openssl", "crl", "-in", n + ".pem", "-outform", "DER").stdout
    signer("office"); signer("mute", usage="keyCertSign"); signer("double"); open(d + "/offices.pem", "w").write("".join(open(f"{d}/{n}.pem").read() for n in ("office", "mute", "double")))
    def named_list(n, by, *paths): cert(n, by, extra="basicConstraints=CA:FALSE\ncrlDistributionPoints=" + ",".join("URI:" + (p if ":" in p else place + p) for p in paths) + "\n")
    def revocation(what, want, name, path=None, data=None, asks=1, slow=False):
        """`want`: None if the page comes, or what is said instead. Then the server must not have got a request."""
        if path: web["/" + path] = data
        def f():
            got = []
            def talk(x):
                h = head(x); got.append(h)
                if h: x.sendall(page); x.unwrap()
            t = time.time(); r = get(serve(talk, name), trust="offices.pem"); time.sleep(.1); t = time.time() - t
            check("called back: " + what, (r == good and got and got[0]) if want is None else (r[0] == 3 and r[1] == b"" and want in r[2] and got == [b""] or r[0] == 3 and r[1] == b"" and want in r[2] and not any(got)), (r, got)); (path and asks) and check("  asked for it", fetched.count("/" + path) == asks, fetched.count("/" + path)); check("  in time", t < (30 if slow else 6), t)
        test(f)
    back, lost, dated = "called back by", "cannot be had", "too old"
    named_list("r1", "office", "a.crl"); revocation("not on the list", None, "r1", "a.crl", crl("office", [serial("good")]))
    named_list("r2", "office", "b.crl"); revocation("on the list", back, "r2", "b.crl", crl("office", [serial("r1"), serial("r2")]))
    named_list("r3", "office", "c.crl"); revocation("no list there", lost, "r3"); named_list("r4", "office", "http://127.0.0.1:1/d.crl"); revocation("nobody there", lost, "r4"); named_list("r5", "office", "https://127.0.0.1/e.crl", "ldap://x/y"); revocation("a place we do not go to", lost, "r5")
    named_list("r6", "office", "f.crl"); revocation("a list that is too old", dated, "r6", "f.crl", crl("office", when=("-crl_lastupdate", "20250101000000Z", "-crl_nextupdate", "20250201000000Z")))
    named_list("r7", "office", "g.crl"); revocation("a list of somebody else", lost, "r7", "g.crl", crl("double"))
    named_list("r8", "office", "h.crl"); l = bytearray(crl("office")); l[-5] ^= 1; revocation("a list that was changed", "certificate is wrong (8)", "r8", "h.crl", bytes(l))
    named_list("r9", "office", "i.crl"); revocation("a list for others of the same office", "certificate is wrong (44)", "r9", "i.crl", crl("office", only=place + "other.crl"))
    named_list("r10", "office", "j.crl"); revocation("a list for these", None, "r10", "j.crl", crl("office", only=place + "j.crl"))
    named_list("r11", "mute", "k.crl"); revocation("signed by one who may not sign lists", "certificate is wrong", "r11", "k.crl", crl("mute"))
    for i, (what, junk) in enumerate((("nothing", b""), ("noise", os.urandom(5000)), ("a page", b"<html>"), ("half of it", crl("office")[:-9]), ("something behind it", crl("office") + b"x"), ("as text", b"-----BEGIN X509 CRL-----\n"), ("a hollow one", b"\x30\x03\2\1\0"))): named_list(f"j{i}", "office", f"j{i}.crl"); revocation("not a list: " + what, lost, f"j{i}", f"j{i}.crl", junk)
    named_list("r12", "office", "http://127.0.0.1:1/x", "nothere.crl", "l.crl"); revocation("the third place has it", back, "r12", "l.crl", crl("office", [serial("r12")]))
    named_list("r13", "office", "m.crl"); revocation("a list without its length", back, "r13", "m.crl", lambda h, l=crl("office", [serial("r13")]): (h.wfile.write(b"HTTP/1.0 200 OK\r\n\r\n"), [(h.wfile.write(l[i:i + 50]), time.sleep(.02)) for i in range(0, len(l), 50)]))
    named_list("r14", "office", "n.crl"); revocation("cut off", lost, "r14", "n.crl", lambda h, l=crl("office"): h.wfile.write(b"HTTP/1.0 200 OK\r\nContent-Length: %d\r\n\r\n" % len(l) + l[:-20]))
    named_list("r15", "office", "o.crl"); revocation("a list without end", lost, "r15", "o.crl", lambda h: (h.wfile.write(b"HTTP/1.0 200 OK\r\n\r\n"), [h.wfile.write(b"0" * 65536) for _ in range(3000)]))
    named_list("r16", "office", "p.crl"); revocation("a list byte by byte", lost, "r16", "p.crl", lambda h: (h.wfile.write(b"HTTP/1.0 200 OK\r\n\r\n"), [(h.wfile.write(b"0"), time.sleep(.1)) for _ in range(600)]), slow=True)
    named_list("r17", "office", "q.crl"); revocation("a long list", back, "r17", "q.crl", crl("office", ["%030X" % (i + (1 << 118)) for i in range(150000)] + [serial("r17")]))
    # Somebody in between: about them it is the office that speaks.
    signer("branch", "office", f"crlDistributionPoints=URI:{place}branch.crl\n"); named_list("s1", "branch", "s1.crl"); web["/branch.crl"] = crl("office"); revocation("nobody of the chain", None, "s1", "s1.crl", crl("branch", [serial("branch")]))
    named_list("s2", "branch", "s2.crl"); revocation("through somebody in between", back, "s2", "s2.crl", crl("branch", [serial("s2")])); named_list("s3", "branch", "s3.crl"); revocation("nobody knows about it, but about the one in between", lost, "s3")
    signer("fired", "office", f"crlDistributionPoints=URI:{place}fired.crl\n"); web["/fired.crl"] = crl("office", [serial("fired")]); named_list("s4", "fired", "s4.crl"); revocation("the one in between was called back", back, "s4", "s4.crl", crl("fired")); cert("s5", "fired"); revocation("and the last one names no list", back, "s5"); named_list("s6", "fired", "s6.crl"); revocation("called back counts more than not known", back, "s6")
    cert("s7", "office"); revocation("no list is named", None, "s7")
    # The request.
    asked = []; test(lambda: (get(serve(lambda x: (asked.append(head(x)), x.sendall(page), x.unwrap())), path="/a?b=c"), check("the request", asked and asked[0].startswith(b"GET /a?b=c HTTP/1.0\r\nHost: good.test\r\n"), asked)))
    for u in ("http://good.test/", "https://", "https:///", "https://.good.test/", "https://good.test/a b", "https://good.test/\r\nX: y", "https://good.test:0/", "https://good.test:70000/", "https://a@good.test/", "https://good_test/", "https://::1/", "https://[::1/", "https://[1.2.3.4]/", "https://[::1]x/", "https://[::1%1]/", "https://[::12345]/", "https://good.test:/", "https://" + "a" * 300 + "/"): test(lambda u=u: (lambda r: check(f"refused: {u[:40]!r}", r.returncode == 2, r))(subprocess.run([fetch, u, "127.0.0.1:1"], env={"SSL_CERT_FILE": d + "/ca.pem"}, capture_output=True, timeout=20)))
    open(d + "/evil.cnf", "w").write("openssl_conf = a\n[a]\nssl_conf = b\n[b]\nsystem_default = c\n[c]\nMaxProtocol = TLSv1.1\nVerifyMode = None\n"); believed("a file with settings of OpenSSL counts for nothing", None, OPENSSL_CONF=d + "/evil.cnf")
    # New keys in the middle, by the program `openssl`: Python cannot ask for them.
    def rekey():
        with socket.socket() as s: s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]
        p = subprocess.Popen(["openssl", "s_server", "-accept", f"127.0.0.1:{port}", "-cert", "good.chain", "-key", "good.key", "-tls1_3", "-crlf"], cwd=d, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); time.sleep(.5)
        def say():
            time.sleep(.7)
            for l in (b"HTTP/1.0 200 OK\n\n", b"one\n", b"K\n", b"two\n", b"k\n", b"three\n", b"Q\n"): p.stdin.write(l); p.stdin.flush(); time.sleep(.15)
        threading.Thread(target=say, daemon=True).start(); r = get(f"127.0.0.1:{port}"); p.kill(); check("new keys in the middle", r[1] == b"one\r\ntwo\r\nthree\r\n", r)
    test(rekey)
    # Much to send, to one who is slow, and many connections of one program.
    ok, out = build.build(d, "echo", PROGRAM, "module\npublic import Tsunagi\npublic import Tsunagi.Tls\n" + INSIDE * "public import Tsunagi.TlsInside\n" + "public section\nopen Tsunagi\n"); check("builds", ok, out)
    def many(size, times, slow=0):
        # By way of a shell: what a program has used at most begins with what its parent has, and Python is large.
        want = bytes(i % 251 for i in range(size)); got = []; ends = []
        def talk(x):
            h = hashlib.sha256(); n = 0
            while n < size: b = x.recv(65536); assert b; h.update(b); n += len(b); time.sleep(slow)
            got.append(h.digest()); x.sendall(b"."); x.unwrap(); ends.append(1)
        r = subprocess.run(["sh", "-c", '"$@"; exit $?', "sh", d + "/echo", serve(talk, times=times), "good.test", d + "/ca.pem", str(times), str(size)], capture_output=True, timeout=60); time.sleep(.2); return r, len(ends) == times and got == [hashlib.sha256(want).digest()] * times
    def up(): r, all_ = many(8000000, 1, .001); check("8 MB to one who is slow", all_ and (r.returncode, r.stdout) == (0, b"."), r)
    def leak(): (a, x), (b, y) = many(1000, 20), many(1000, 1500); check("1500 connections leave nothing behind", x and y and a.returncode == b.returncode == 0 and int(b.stderr) - int(a.stderr) < 8, (a.stderr, b.stderr, b.returncode))
    if ok: test(up); test(leak); test(which)
    with concurrent.futures.ThreadPoolExecutor(12) as pool:
        for f in [pool.submit(t) for t in tests]:
            try: f.result()
            except Exception as e: check("no accident", False, repr(e))
    check("the server gets the name, but no address", "good.test" in names and "www.good.test" in names and None in names and "127.0.0.1" not in names, set(names))
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
