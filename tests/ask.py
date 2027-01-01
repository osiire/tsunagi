#!/usr/bin/env python3
"""ask.py PORT: `httpClient.ask` and `httpsClient.ask` against servers that are made here, and the lists of certificates that were called back, which are kept. PORT must be free."""
import build, http.client, http.server, json, os, socket, ssl, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
HEAD = "module\npublic import Tsunagi public import TsunagiHttp public import TsunagiHttp.Ask\npublic section\nopen Tsunagi\n"
# It asks what it is told to, one after the other, so that what it keeps can be seen.
PROGRAM = """def textIn (j : json.Value) (name : String) : String := ((j.field name).bind (·.asText)).getD ""
def pairs (j : json.Value) (name : String) : List (String × String) := match j.field name with
  | some (.object l) => l.map fun (k, v) => (k, v.asText.getD "")
  | _ => []
tsu function told (body : bytes) -> ok (asks : httpsClient.Request, seconds : nat, most : nat) | clear (asks : httpClient.Request, most : nat) | bad := match json.readBytes body with
  | none => bad
  | some j =>
    let url := textIn j "url"
    let r : httpsClient.Request := match textIn j "kind" with
      | "json" => .json url ((j.field "body").getD .null)
      | "put" => .json url ((j.field "body").getD .null) "PUT"
      | "form" => .form url (pairs j "body")
      | "bearer" => ({ url } : httpsClient.Request).bearer (textIn j "body")
      | _ => { url, method := match textIn j "method" with | "" => "GET" | m => m, headers := pairs j "headers", body := (textIn j "body").toUTF8 }
    if (j.field "clear").isSome then clear r 100000 else
    ok r ((((j.field "again").bind (·.asInt)).getD 3600).toNat) 100000
tsu function shown (reply : httpsClient.Reply) -> ok (answer : http.Answer) := ok (json.Value.answer (.object [("status", reply.status), ("good", reply.good),
  ("headers", .object (reply.headers.map fun (k, v) => (k, .text v))), ("twice", .option ((reply.header "twice").map .text)), ("json", .option reply.json), ("body", (String.fromUTF8? reply.body).getD "?")]))
tsu function notShown (text : text, kind : text) -> ok (answer : http.Answer) := ok (json.Value.answer (.object [(kind, text)]))
tsu part visit (conn : connection, trust : trust) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=5
      | over => return done
    http.takeBody most=1000000 seconds=5
      | over => return done
    told
      | bad => notShown text="?" kind="bad"; http.reply seconds=5
        | over => return done
        | next => continue
      | clear =>
        httpClient.ask request=asks seconds=2
          | got => shown
          | notAsked => notShown kind="notAsked"
          | failed => notShown kind="failed"
        http.reply seconds=5
          | over => return done
        continue
    revocation.lookAgain
    httpsClient.ask request=asks seconds=2
      | got => shown
      | notAsked => notShown kind="notAsked"
      | failed => notShown kind="failed"
    http.reply seconds=5
      | over => return done
tsu part guest (conn : connection, seat : door.seat, trust : trust) -> done
  visit
  door.leave
  return done

tsu main (outside : outside)
  placeOf text="trust.pem"
    | bad => exit status=7
  loadFile
    | missing | err => exit status=7
  trustIn
    | bad => exit status=7
  net.listenOn port=%d
    | failed => exit status=1
  repeat
    door.next most=50
      | over | failed => exit status=1
    guest.spawn
""" % PORT

with tempfile.TemporaryDirectory() as d:
    def sh(*a): return subprocess.run(a, cwd=d, check=True, capture_output=True).stdout
    def cert(n, by=None, says=""):
        """An office of its own, or one for 127.0.0.1 that `by` has signed."""
        sh("openssl", "ecparam", "-name", "prime256v1", "-genkey", "-noout", "-out", n + ".key"); open(f"{d}/{n}.ext", "w").write("[x]\n" + (says or "basicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign,cRLSign\n"))
        sh("openssl", "req", "-new", "-key", n + ".key", "-subj", "/CN=" + n, "-out", n + ".csr"); sh("openssl", "x509", "-req", "-in", n + ".csr", "-days", "9", "-extfile", n + ".ext", "-extensions", "x", "-out", n + ".pem", *(["-CA", by + ".pem", "-CAkey", by + ".key"] if by else ["-signkey", n + ".key"]))
    def serial(n): return sh("openssl", "x509", "-in", n + ".pem", "-noout", "-serial").decode().strip().split("=")[1]
    number = [0]
    def crl(by, gone=(), lasts=9 * 86400):
        number[0] += 1; n = f"l{number[0]}"; open(f"{d}/{n}.idx", "w").write("".join(f"R\t491231000000Z\t260101000000Z\t{x}\tunknown\t/CN=x\n" for x in gone)); open(f"{d}/{n}.no", "w").write("%04X\n" % (4096 + number[0]))
        open(f"{d}/{n}.cnf", "w").write(f"[ca]\ndefault_ca=d\n[d]\ndatabase={d}/{n}.idx\ncrlnumber={d}/{n}.no\ndefault_md=sha256\ncrl_extensions=e\n[e]\nauthorityKeyIdentifier=keyid\n")
        sh("openssl", "ca", "-config", n + ".cnf", "-gencrl", "-cert", by + ".pem", "-keyfile", by + ".key", "-out", n + ".pem", "-crlsec", str(lasts)); return sh("openssl", "crl", "-in", n + ".pem", "-outform", "DER")
    web, fetched = {}, []
    class Lists(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            fetched.append(self.path); f = web.get(self.path)
            if f is None: self.send_error(404); return
            self.send_response(200); self.send_header("Content-Length", str(len(f))); self.end_headers(); self.wfile.write(f)
        def log_message(self, *a): pass
    at = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Lists); threading.Thread(target=at.serve_forever, daemon=True).start(); place = f"http://127.0.0.1:{at.server_port}/"
    def leaf(n, by, *paths): cert(n, by, "subjectAltName=IP:127.0.0.1\n" + ("crlDistributionPoints=" + ",".join("URI:" + place + p for p in paths) + "\n" if paths else "")); return serve(n)
    asked = []; reply = [None]
    def serve(n):
        """A server with this certificate, or without TLS if there is none. It keeps what it gets, and says what `reply` has."""
        x = n and ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); n and x.load_cert_chain(f"{d}/{n}.pem", f"{d}/{n}.key"); l = socket.create_server(("127.0.0.1", 0))
        def one(c):
            c.settimeout(5); c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            try:
                c = x.wrap_socket(c, server_side=True) if n else c; b = b""
                while b"\r\n\r\n" not in b: b += c.recv(65536) or 1 / 0
                h, body = b.split(b"\r\n\r\n", 1); size = [int(l[16:]) for l in h.split(b"\r\n") if l.startswith(b"Content-Length: ")]
                while size and len(body) < size[0]: body += c.recv(65536) or 1 / 0
                asked.append((h.decode(), body)); r = reply[0]; r(c) if callable(r) else c.sendall(r); n and c.unwrap()
            except (OSError, ZeroDivisionError): pass
            finally: c.close()
        def run():
            while True: threading.Thread(target=one, args=(l.accept()[0],), daemon=True).start()
        threading.Thread(target=run, daemon=True).start(); return f"http{'s' if n else ''}://127.0.0.1:{l.getsockname()[1]}"
    def ask(url, **more):
        c = http.client.HTTPConnection("127.0.0.1", PORT, timeout=30); c.request("POST", "/", json.dumps({"url": url, **more})); a = json.loads(c.getresponse().read()); c.close(); return a
    cert("office"); open(d + "/trust.pem", "w").write(open(d + "/office.pem").read()); plain = leaf("plain", "office"); clear = serve(None)
    ok, out = build.build(d, "app", PROGRAM, HEAD); check("it is built", ok, out[-3000:])
    if not ok: sys.exit(1)
    p = subprocess.Popen([d + "/app"], cwd=d, env={**os.environ, **build.names("127.0.0.1:1")})
    try:
        for _ in range(200):
            if socket.socket().connect_ex(("127.0.0.1", PORT)) == 0: break
            time.sleep(.02)
        good = b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nTwice: a\r\nTWICE: b\r\nContent-Length: 7\r\n\r\n{\"a\":1}"; reply[0] = good
        ask_ = ask
        for way, other, to, how_ in (("https", "http", plain, {}), ("http", "https", clear, {"clear": 1})):
            def ask(url, **more): return ask_(url, **how_, **more)
            reply[0] = good
            # What goes out.
            host = to.split("//")[1]
            def sends(what, first, lines, sent, **how): r = ask(to + "/v1/x?y=%20", **how); h, b = asked[-1]; l = h.split("\r\n"); check(f"{way}: sends {what}", r.get("good") and l[0] == first and sorted(l[1:]) == sorted([f"Host: {host}", "Connection: close"] + lines) and b == sent, (r, h, b))
            agent, any_ = "User-Agent: tsunagi", "Accept: */*"
            sends("GET", "GET /v1/x?y=%20 HTTP/1.1", [agent, any_], b""); sends("DELETE", "DELETE /v1/x?y=%20 HTTP/1.1", [agent, any_], b"", method="DELETE"); sends("a POST of nothing", "POST /v1/x?y=%20 HTTP/1.1", [agent, any_, "Content-Length: 0"], b"", method="POST")
            sends("PATCH with headers", "PATCH /v1/x?y=%20 HTTP/1.1", ["X-A: b c", "accept: text/csv", "user-agent: me", "Content-Length: 4"], "é!!".encode(), method="PATCH", body="é!!", headers={"X-A": "b c", "accept": "text/csv", "user-agent": "me"})
            js = [agent, "Accept: application/json", "Content-Type: application/json"]; j = {"n": 1, "t": "長\n"}; w = b'{"n":1,"t":"\xe9\x95\xb7\\u000a"}'
            sends("JSON", "POST /v1/x?y=%20 HTTP/1.1", js + [f"Content-Length: {len(w)}"], w, kind="json", body=j); sends("JSON with PUT", "PUT /v1/x?y=%20 HTTP/1.1", js + [f"Content-Length: {len(w)}"], w, kind="put", body=j)
            sends("a form", "POST /v1/x?y=%20 HTTP/1.1", [agent, any_, "Content-Type: application/x-www-form-urlencoded", "Content-Length: 16"], b"a=b%26c&d%20=%2B", kind="form", body={"a": "b&c", "d ": "+"}); sends("a token", "GET /v1/x?y=%20 HTTP/1.1", [agent, any_, "Authorization: Bearer t0k.en"], b"", kind="bearer", body="t0k.en")
            big = "x" * 900000; r = ask(to, method="POST", body=big); check(f"{way}: sends much, and `/` if there is no path", r.get("good") and asked[-1][0].startswith("POST / HTTP/1.1\r\n") and asked[-1][1] == big.encode(), r)
            r = ask(to); check(f"{way}: reads JSON and headers", r["json"] == {"a": 1} and r["twice"] == "a, b" and r["headers"]["content-type"] == "application/json", r)
            n = len(asked)
            for what, more in [("the other kind of address", {"url": other + to[len(way):]}), ("no address", {"url": "x"}), ("a space", {"url": to + "/a b"}), ("a new line", {"url": to + "/\r\nX: y"}), ("somebody in it", {"url": to.replace("//", "//me@")}), ("a method with a space", {"method": "GET /"}), ("CONNECT", {"method": "CONNECT"}), ("a name with a colon", {"headers": {"a:b": "c"}}), ("a new line in a value", {"headers": {"a": "s3cret\r\nb: c"}}), ("a token with a new line", {"kind": "bearer", "body": "s3cret\n"}), ("a letter outside of ASCII", {"headers": {"a": "s3cretü"}}), ("a length of its own", {"headers": {"content-Length": "3"}}), ("another host", {"headers": {"Host": "s3cret"}})]:
                r = ask(**{"url": to, **more}); check(f"{way}: does not ask: {what}", "cannot be asked" in r.get("notAsked", "") and "s3cret" not in str(r), r)
            check(f"{way}: and none of that went out", len(asked) == n, asked[n:])
            # What comes back.
            def gives(what, r, want, **how): reply[0] = r; a = ask(to, **how); check(f"{way}: reads {what}", all(a.get(k) == v for k, v in want.items()), a)
            H = b"HTTP/1.1 "
            for s, g in ((201, True), (299, True), (301, False), (404, False), (500, False)): gives(s, H + b"%d x\r\nContent-Length: 2\r\n\r\nhi" % s, {"status": s, "good": g, "body": "hi", "json": None})
            gives("204", H + b"204 No Content\r\n\r\n", {"status": 204, "body": ""}); gives("an answer to HEAD", H + b"200 OK\r\nContent-Length: 500\r\n\r\n", {"status": 200, "body": ""}, method="HEAD")
            gives("chunks to HEAD", H + b"200 OK\r\nTransfer-Encoding: chunked\r\n\r\n", {"status": 200, "body": ""}, method="HEAD"); gives("chunks", H + b"200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\n\r\n", {"body": "hi"})
            gives("what ends with the connection", H + b"200 OK\r\n\r\nhi", {"status": 200, "body": "hi"}); gives("what comes before the answer", H + b"103 Early Hints\r\nLink: </a>\r\n\r\n" + H + b"100 Continue\r\n\r\n" + good, {"status": 200, "body": '{"a":1}'})
            def slowly(c):
                for x in H + b"103 Early Hints\r\n\r\n" + good: c.sendall(bytes([x]))
            gives("the same byte by byte", slowly, {"status": 200, "body": '{"a":1}'})
            for what, r in [("another protocol", H + b"101 Switching Protocols\r\n\r\n" + good), ("99", H + b"099 x\r\n\r\n"), ("too much", H + b"200 OK\r\nContent-Length: 100001\r\n\r\n" + b"x" * 100001), ("half of it", H + b"200 OK\r\nContent-Length: 9\r\n\r\nx"), ("nothing", b""), ("only what comes before", (H + b"103 x\r\n\r\n") * 30), ("silence", lambda c: time.sleep(3))]:
                reply[0] = r; a = ask(to); check(f"{way}: nobody knows after {what}", a.get("failed") and len(a) == 1, a)
            reply[0] = good; r = ask(f"{way}://127.0.0.1:1/"); check(f"{way}: nobody there: not asked", "nobody listens" in r.get("notAsked", ""), r); r = ask(f"{way}://nowhere.test/"); check(f"{way}: no name: not asked", r.get("notAsked"), r)
        ask = ask_
        cert("stranger"); r = ask(leaf("s", "stranger")); check("a stranger: not asked", r.get("notAsked"), r)

        # Lists that are kept.
        def look(what, url, want, count, **how):
            """`want`: None if the answer comes, or what is said instead. `count`: how often a list is fetched for that."""
            fetched.clear(); n = len(asked); t = time.time(); r = ask(url, **how); check(what, (r.get("good") if want is None else want in r.get("notAsked", "") and len(asked) == n) and len(fetched) == count and time.time() - t < 3, (r, fetched, time.time() - t))
        gone, lost = "called back", "nobody knows"
        a = leaf("a", "office", "one"); b = leaf("b", "office", "one"); web["/one"] = crl("office", [serial("b")])
        look("the first time the list is fetched", a, None, 1); look("the second time it is there", a, None, 0); look("also for another server, which is on it", b, gone, 0); web["/one"] = crl("office", [serial("a"), serial("b")]); look("a newer one is not seen yet", a, None, 0)
        # What was put away for 0 seconds is old at once.
        c = leaf("c", "office", "two"); web["/two"] = crl("office"); look("with 0 it is fetched", c, None, 1, again=0); look("each time", c, None, 1, again=0); web["/two"] = crl("office", [serial("c")]); look("so a new one is seen at once", c, gone, 1, again=0)
        e = leaf("e", "office", "three"); look("no list and none kept", e, lost, 1); look("and that is not kept", e, lost, 1); web["/three"] = crl("office"); look("then there is one", e, None, 1, again=0); del web["/three"]; look("gone again: the old one counts", e, None, 1); look("and for a while nobody asks for it", e, None, 0)
        f = leaf("f", "office", "four"); web["/four"] = crl("office"); look("one more", f, None, 1, again=0); web["/four"] = b"0\x01"; look("a broken one does not take its place", f, None, 1, again=0); web["/four"] = crl("stranger"); look("nor one of a stranger", f, None, 1, again=0); l = bytearray(crl("office")); l[-5] ^= 1; web["/four"] = bytes(l); look("nor one that was changed", f, None, 1, again=0); web["/four"] = crl("office", [serial("f")]); look("but a good one does", f, gone, 1, again=0)
        g = leaf("g", "office", "five"); web["/five"] = crl("office", lasts=3); look("one that is good for 3 seconds", g, None, 1); look("is kept", g, None, 0); time.sleep(3.2); del web["/five"]; look("but not longer than it is good", g, "too old", 1); web["/five"] = crl("stranger"); look("one of a stranger does not help", g, lost, 1); del web["/five"]; look("and is not kept", g, "too old", 1); web["/five"] = crl("office"); look("then a new one is fetched", g, None, 1); look("and kept", g, None, 0)
        # Two places: one is kept, but over, and the other one is new.
        cert("office2"); h = leaf("h", "office", "six", "seven"); web["/six"] = crl("office", lasts=2); web["/seven"] = crl("stranger"); look("two places", h, None, 2); look("both are kept", h, None, 0); time.sleep(2.2); web["/six"] = crl("office", [serial("h")]); look("over: both are fetched", h, gone, 2)
        k = leaf("k", "office", "eight", "nine"); web["/eight"] = b"<html>"; web["/nine"] = crl("office"); look("what is no list does not spoil the next one", k, None, 2)
        l = [None] * 20; ts = [threading.Thread(target=lambda i=i: l.__setitem__(i, ask(a))) for i in range(20)]; [t.start() for t in ts]; [t.join() for t in ts]; check("many at once", all(r.get("good") for r in l), l)
        check("it still runs", p.poll() is None)
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
