#!/usr/bin/env python3
"""sent.py PORT [tls]: what `http` tells the program for its log: the status that a client really got, how many bytes, whether that was all, what was refused before the program saw it, and what stands in all lines of a client. The bytes are compared with those that came."""
import build, collections, gzip, json, os, socket, ssl, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv[2:]; failed = 0
HEAD = "module\npublic import Tsunagi public import Tsunagi.Log public import TsunagiHttp public import TsunagiHttp.Https\npublic section\nopen Tsunagi\n"
PROGRAM = r'''
namespace access
tsu log answered info "answered" (request : http.Request, sent : http.Sent, milliseconds : nat)
tsu log streamed info "streamed" (request : http.Request, sent : http.Sent)
tsu log unread info "unread" (request : http.Request, status : nat)
tsu log refused info "refused" (context : log.Fields, status : nat)
tsu log gone info "gone" (context : log.Fields, status : nat)
end access
tsu cell clients : nat := 0
tsu function another -> ok (context : log.Fields) writes clients := ok (({} : log.Fields).and "client" (clients + 1)) (clients + 1)
def big : String := String.join ((List.range 40000).map fun n => s!"{n * n} ")
tsu function bigPiece -> ok (data : bytes) := ok big.toUTF8
tsu function some_ -> ok (data : bytes) := ok "some more".toUTF8
tsu function route (request : http.Request) -> only (request : http.Request, answer : http.Answer) | body (request : http.Request) | stream (request : http.Request, answer : http.Answer) | cut (request : http.Request, answer : http.Answer) | file (request : http.Request, path : path) | with_ (request : http.Request, path : path, answer : http.Answer) :=
  let asked := request
  let request := { request with context := request.context.and "path" request.path }
  let tagged (a : http.Answer) := a.with "ETag" "\"x\""
  match request.path with
  | "/body" => body request
  | "/stream" => stream request (.text "begin")
  | "/stream/packed" => stream request (http.Answer.text "begin").packed
  | "/cut" => cut request (.text "begin")
  | "/packed" => only request (http.Answer.text ("abc " |> List.replicate 500 |> String.join)).packed
  | "/big" => only request (.text big)
  | "/big/packed" => only request (http.Answer.text big).packed
  | "/tagged" => only request (tagged (.text "tagged"))
  | "/odd" => only request (.text "odd" 100)
  | _ => match (http.fileOf.run asked "/file/").1 with
    | .inl (p, _) => file request p
    | .inr _ => match (http.fileOf.run asked "/with/").1 with
    | .inl (p, _) => with_ request p ((http.Answer.ofFile p "no-cache").with "Content-Security-Policy" "default-src 'none'")
    | .inr _ => only request (.text "nothing\n" 404)
tsu function lengthOf (body : bytes) -> ok (answer : http.Answer) := ok (.text s!"{body.size}")
tsu function notThere -> ok (answer : http.Answer) := ok (.text "no file\n" 404)
namespace app
tsu part client (conn : connection, context : log.Fields) -> done
  http.welcomeAs
  repeat
    http.nextRequest idle=60 seconds=1
      | over =>
        http.wasRefused
          | yes => access.refused; return done
          | no => access.gone; return done
    now
    route
      | only => http.reply seconds=2
          | over => elapsed; access.answered; return done
      | body =>
        http.takeBody most=1000 seconds=1
          | over => access.unread; return done
        lengthOf
        http.reply seconds=2
          | over => elapsed; access.answered; return done
      | file => http.replyFile cache="" seconds=2
          | over => elapsed; access.answered; return done
          | missing => notThere; http.reply seconds=2
              | over => elapsed; access.answered; return done
      | with_ => http.replyFileAs seconds=2
          | over => elapsed; access.answered; return done
          | missing => notThere; http.reply seconds=2
              | over => elapsed; access.answered; return done
      | cut =>
        http.replyStream seconds=2
          | over => access.streamed; return done
        http.breakOff
        access.streamed
        return done
      | stream =>
        http.replyStream seconds=2
          | over => access.streamed; return done
        bigPiece
        http.more seconds=2
          | tooMuch => http.breakOff; return done
          | failed => access.streamed; return done
        some_
        http.more seconds=2
          | tooMuch => http.breakOff; return done
          | failed => access.streamed; return done
        http.last seconds=2
          | over => access.streamed; return done
        access.streamed
        continue
    elapsed
    access.answered
end app
tsu use app as safeApp with http as https, connection as served
tsu part visit (conn : connectionNEEDS) -> done
  another
  RUN
  return done
tsu part guest (conn : connection, seat : door.seatNEEDS) -> done
  visit
  door.leave
  return done
tsu logged main
  net.listenOn port=%d
    | failed => exit status=1
  START
  repeat
    door.next most=20
      | over | failed => exit status=1
    guest.spawn
''' % PORT
PLAIN = ("", "app.client")
SAFE = ('''loadFile name=".cert" data=certificate
    | missing | err => close it=socket; exit status=1
  loadFile name=".key" data=key
    | missing | err => close it=socket; exit status=1
  identityIn
    | bad => close it=socket; exit status=1''', '''tlsServer.agree seconds=5
    | failed => return done
  safeApp.client''')
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
with tempfile.TemporaryDirectory() as d:
    start, run = SAFE if TLS else PLAIN
    ok, out = build.build(d, "p", PROGRAM.replace("  START\n", f"  {start}\n" if start else "").replace("RUN", run).replace("NEEDS", ", identity : identity" if TLS else ""), HEAD); check("builds", ok and "warning" not in out, out[out.find("error"):])
    if not ok: sys.exit(1)
    if TLS: subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=x", "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", d + "/.key", "-out", d + "/.cert"], check=True, capture_output=True); trust = ssl.create_default_context(cafile=d + "/.cert")
    open(d + "/.log.conf", "w").write("format = json"); open(d + "/a.txt", "w").write("line\n" * 1000); open(d + "/b.bin", "wb").write(os.urandom(300000)); os.utime(d + "/a.txt", (1e9, 1e9)); os.utime(d + "/b.bin", (1e9, 1e9))
    log = open(d + "/log", "wb"); p = subprocess.Popen([d + "/p"], cwd=d, stdout=log); clients = 0
    def connect(small=False):
        global clients
        for _ in range(100):
            c = socket.socket(); c.settimeout(10)
            if small: c.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
            if c.connect_ex(("127.0.0.1", PORT)) == 0: break
            c.close(); time.sleep(.02)
        clients += 1; return trust.wrap_socket(c, server_hostname="127.0.0.1") if TLS else c
    def all_lines(): return [json.loads(l) for l in open(d + "/log", "rb").read().split(b"\n")[:-1]]
    def lines(): return [l for l in all_lines() if l["name"].startswith("access.")]
    def wait(n):
        # Over TLS, to close waits up to ten seconds for a client that reads nothing, and the line comes after that.
        end = time.time() + 15
        while len(lines()) < n and time.time() < end: time.sleep(.02)
        return lines()[n - 1] if len(lines()) >= n else {}
    n = 0
    def said(what, want, **more):
        """The next line, without what is not the same each time."""
        global n
        n += 1; l = wait(n); got = {k: v for k, v in l.items() if k not in ("time", "level", "message", "milliseconds")}; good = got == want and list(l)[4] == "client"
        check(what, good, (got, want)); return l
    def all_(data):
        c = connect(); c.sendall(data); b = b""
        try:
            while x := c.recv(65536): b += x
        except OSError: pass
        c.close(); return b
    G = lambda path, more="", method="GET", close=True: f"{method} {path} HTTP/1.1\r\nHost: x\r\n{more}{'Connection: close' + chr(13) + chr(10) if close else ''}\r\n".encode()
    def unchunked(b):
        out = b""
        while (n := int((b.partition(b"\r\n"))[0], 16)): b = b.partition(b"\r\n")[2]; out += b[:n]; b = b[n + 2:]
        return out
    Z = "Accept-Encoding: gzip\r\n"; F = "/file/"
    try:
        # One answer to each connection, so the bytes that came are those of the answer.
        for what, path, more, method, status in [("a short answer", "/tagged", "", "GET", 200), ("one that the client has", "/tagged", 'If-None-Match: "x"\r\n', "GET", 304), ("HEAD", "/big", "", "HEAD", 200), ("a long answer", "/big", "", "GET", 200), ("packed", "/packed", Z, "GET", 200), ("packed in pieces", "/big/packed", Z, "GET", 200), ("a status that is none", "/odd", "", "GET", 500),
                ("a file", F + "b.bin", "", "GET", 200), ("a file, packed", F + "a.txt", Z, "GET", 200), ("a file that the client has", F + "a.txt", "If-Modified-Since: Sun, 09 Sep 2001 01:46:40 GMT\r\n", "GET", 304), ("a piece of a file", F + "b.bin", "Range: bytes=5-99\r\n", "GET", 206), ("behind its end", F + "b.bin", "Range: bytes=999999-\r\n", "GET", 416), ("the head of a file", F + "b.bin", "", "HEAD", 200), ("no such file", F + "none", "", "GET", 404), ("a file with POST", F + "a.txt", "", "POST", 405)]:
            b = all_(G(path, more, method)); l = said(what, {"name": "access.answered", "client": clients, "path": path, "status": status, "bytes": len(b), "whole": True}); check("and that is what came", b.split(b" ")[1:2] == [str(status).encode()] and 0 <= l.get("milliseconds", -1) < 3000, (b[:100], l))
        # The headers of the program go with the file, whole, packed, in part, and with a 304. The type is that of the name.
        for what, more, method, status in [("whole", "", "GET", 200), ("packed", Z, "GET", 200), ("in part", "Range: bytes=5-9\r\n", "GET", 206), ("HEAD", "", "HEAD", 200), ("304", "If-Modified-Since: Sun, 09 Sep 2001 01:46:40 GMT\r\n", "GET", 304)]:
            b = all_(G("/with/a.txt", more, method)); said(f"a file with headers of the program, {what}", {"name": "access.answered", "client": clients, "path": "/with/a.txt", "status": status, "bytes": len(b), "whole": True})
            head, _, body = b.partition(b"\r\n\r\n"); h = head.lower().split(b"\r\n")
            check("and they are there, each once", h.count(b"content-security-policy: default-src 'none'") == 1 and h.count(b"cache-control: no-cache") == 1 and (status == 304 or any(l.startswith(b"content-type: text/plain") for l in h)) and (b"content-encoding: gzip" in h) == (what == "packed"), b[:600])
            if what == "packed": body = gzip.decompress(unchunked(body))
            check("and so is the file", {"whole": body == b"line\n" * 1000, "packed": body == b"line\n" * 1000, "in part": body == b"line\n"}.get(what, body == b""), body[:100])
        b = all_(G("/with/none.txt")); said("no such file, and other headers would have been there", {"name": "access.answered", "client": clients, "path": "/with/none.txt", "status": 404, "bytes": len(b), "whole": True})
        for what, path, more, method in [("a stream", "/stream", "", "GET"), ("a stream, packed", "/stream/packed", Z, "GET"), ("the head of a stream", "/stream", "", "HEAD")]:
            b = all_(G(path, more, method)); said(what, {"name": "access.streamed", "client": clients, "path": path, "status": 200, "bytes": len(b), "whole": True})
        b = all_(G("/cut")); said("a stream that the program breaks off", {"name": "access.streamed", "client": clients, "path": "/cut", "status": 200, "bytes": len(b), "whole": False})
        b = all_(b"GET /stream HTTP/1.0\r\n\r\n"); said("a stream with HTTP/1.0", {"name": "access.streamed", "client": clients, "path": "/stream", "status": 200, "bytes": len(b), "whole": True})
        # Several with one connection: the client stays the same, and what belongs to a request does not come again.
        c = connect(); c.sendall(G("/tagged", close=False) + G("/stream", close=False) + G("/body", "Content-Length: 5\r\n", "POST", close=False) + b"hello" + G("/none")); b = b""
        while x := c.recv(65536): b += x
        c.close(); l = [wait(n + 4)] and lines()[n:n + 4]; n += 4
        check("four with one connection", [(x["client"], x["path"], x["status"], x["whole"]) for x in l] == [(clients, p_, s, True) for p_, s in (("/tagged", 200), ("/stream", 200), ("/body", 200), ("/none", 404))] and sum(x["bytes"] for x in l) == len(b), (l, len(b)))
        # What `http` refuses itself.
        for what, data, status in [("no request", b"what\r\n\r\n", 400), ("no Host", b"GET / HTTP/1.1\r\n\r\n", 400), ("a long head", G("/", "A: " + "b" * 70000 + "\r\n"), 431), ("half a head", b"GET / HT", 408)]:
            b = all_(data); said("refused: " + what, {"name": "access.refused", "client": clients, "status": status}); check("and the client was told the same", b.startswith(f"HTTP/1.1 {status} ".encode()), b[:60])
        for what, data, status in [("too long", G("/body", "Content-Length: 1001\r\n", "POST"), 413), ("too long, in chunks", G("/body", "Transfer-Encoding: chunked\r\n", "POST") + b"3ea\r\n" + b"x" * 1002 + b"\r\n0\r\n\r\n", 413), ("no chunks", G("/body", "Transfer-Encoding: chunked\r\n", "POST") + b"xyz\r\n", 400), ("too late", G("/body", "Content-Length: 9\r\n", "POST") + b"abc", 408)]:
            b = all_(data); said("a body: " + what, {"name": "access.unread", "client": clients, "path": "/body", "status": status}); check("and the client was told the same", b.startswith(f"HTTP/1.1 {status} ".encode()), b[:60])
        c = connect(); c.close(); said("a client that says nothing", {"name": "access.gone", "client": clients, "status": 0})
        c = connect(); c.sendall(G("/body", "Content-Length: 9\r\n", "POST") + b"abc"); c.close(); said("one that goes in the middle of a body", {"name": "access.unread", "client": clients, "path": "/body", "status": 0})
        # One that reads nothing, and is cut off.
        for what, path, name in [("a file", F + "b.bin", "answered"), ("an answer", "/big", "answered"), ("an answer in pieces", "/big/packed", "answered"), ("a stream", "/stream", "streamed")]:
            if path == F + "b.bin": open(d + "/b.bin", "wb").write(os.urandom(30_000_000)); os.utime(d + "/b.bin", (1e9, 1e9)); most = 30_000_000
            else: most = 400_000
            # What Linux takes at once of a short answer is whole for us, so only the file is surely cut.
            c = connect(small=True); c.sendall(G(path, Z)); n += 1; l = wait(n); came = 0
            # What Linux took still comes, but no more: so the log must not say more.
            try:
                while x := c.recv(65536): came += len(x)
            except OSError: pass
            c.close()
            good = l.get("path") == path and l["status"] == 200 and l["name"] == "access." + name and 0 <= l["bytes"] < most and (l["bytes"] > 0 or path == "/big" and not l["whole"]) and l["bytes"] <= came
            check(f"nobody reads {what}", good and (path != F + "b.bin" or not l["whole"] and l["bytes"] > 65536), (l, came))
        # The library writes lines of its own: one when a request is there, and one when its answer has ended, however it ended.
        time.sleep(.3); l = all_lines(); of = lambda *names: [x for x in l if x["name"] in names]; what = lambda x: tuple(x.get(k) for k in ("client", "status", "bytes", "whole"))
        a = collections.Counter(map(what, of("httpLog.answered"))); b = collections.Counter(map(what, of("access.answered", "access.streamed"))); more = a - b
        check("the library says the same of each answer, and no more", not b - a and sorted(x[1] for x in more.elements()) == [400, 408, 413, 413], (b - a, more))
        check("each request has one line, and then one for how it ended", len(of("httpLog.asked")) == len(of("httpLog.answered")) + len(of("httpLog.gone")) and len(of("httpLog.gone")) == 1, [len(of("httpLog." + x)) for x in ("asked", "answered", "gone")])
        check("what was refused", [(x["client"], x["status"]) for x in of("httpLog.refused")] == [(x["client"], x["status"]) for x in of("access.refused")], of("httpLog.refused"))
        last = {}; good = True
        for x in l:
            if x["name"] == "httpLog.asked": good &= x["client"] not in last; last[x["client"]] = (x["method"], x["path"])
            elif x["name"] in ("httpLog.answered", "httpLog.gone"): good &= last.pop(x["client"], None) == (x["method"], x["path"])
        check("the request comes before its answer, and both show the same", good and not last, last)
        check("it still runs", p.poll() is None and len(lines()) == n, (p.poll(), len(lines()), n))
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
