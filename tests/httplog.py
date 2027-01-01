#!/usr/bin/env python3
"""httplog.py PORT [tls]: the access log that `http` and `https` write themselves: the program says nothing about it. Which lines there are, at which level, what is in them and what never is, and that a program without a log writes none. `sent.py` compares them for all the ways in which an answer can end. Without `tls`, also the programs with `readHead`."""
import build, concurrent.futures, json, os, re, socket, ssl, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv[2:]; failed = 0
HEAD = "module\npublic import Tsunagi public import Tsunagi.Log public import TsunagiHttp public import TsunagiHttp.Https\npublic section\nopen Tsunagi\n"
PROGRAM = r'''
tsu function route (request : http.Request) -> body | only (answer : http.Answer) :=
  match request.path with
  | "/body" => body
  | "/499" => only (.text "x" 499)
  | "/500" => only (.text "x" 500)
  | "/503" => only (.text "x" 503)
  | _ => only (.text "x")
tsu function fine -> ok (answer : http.Answer) := ok (.text "x")
tsu function hidden (arguments : texts) -> yes (what : httpLog.Show) | no := if arguments.isEmpty then no else yes fun r => [("word", log.shown (r.path.take 3).toString), ("status", log.shown 7)]
namespace app
tsu part client (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=2 seconds=1
      | over => return done
    route
      | only => http.reply seconds=2
          | over => return done
      | body =>
        http.takeBody most=10 seconds=1
          | over => return done
        fine
        http.reply seconds=2
          | over => return done
end app
tsu use app as safeApp with http as https, connection as served
tsu part visit (conn : connectionNEEDS) -> done
  RUN
  return done
tsu part guest (conn : connection, seat : door.seatNEEDS) -> done
  visit
  door.leave
  return done
MAIN
  arguments
    | err => exit status=9
  hidden
    | yes => httpLog.shows
  net.listenOn port=%d
    | failed => exit status=1
  START
  repeat
    door.next most=20
      | over | failed => exit status=1
    guest.spawn
''' % PORT
START = '''loadFile name=".cert" data=certificate
    | missing | err => close it=socket; exit status=1
  loadFile name=".key" data=key
    | missing | err => close it=socket; exit status=1
  identityIn
    | bad => close it=socket; exit status=1'''
# One request to each connection, and a server behind, which passes on what comes.
SHORT = r'''
tsu function route (request : bytes) -> whole | pieces | few | back | body | bad :=
  match ((String.fromUTF8Lossy request).splitOn " ")[1]?.getD "" with | "/whole?SECRET" => whole | "/pieces" => pieces | "/few" => few | "/back" => back | "/body" => body | _ => bad
tsu function some_ -> ok (data : bytes) := ok "12345".toUTF8
tsu part visit (conn : connection) -> done
  http.readHead seconds=1
    | gone => close it=conn; return done
    | late => http.refuse status=408 body="slow"; return done
    | tooLong => http.refuse status=431 body="long"; return done
  route
    | whole => http.answer status=200 body="fine"; return done
    | bad => http.answer status=500 body="bad"; return done
    | body =>
      http.readBody most=100 seconds=1
        | gone => close it=conn; return done
        | bad | late | tooLong => http.refuse status=400 body="no"; return done
      http.answer status=200 body="fine"; return done
    | back =>
      address text="127.0.0.1:%d" address=there
        | bad => http.answer status=502 body="no"; return done
      net.connectTo address=there seconds=2 conn=back
        | failed => http.answer status=502 body="no"; return done
      net.receiveSome conn=back data=piece seconds=2
        | eof | failed => close it=back; http.answer status=502 body="no"; return done
      http.relay seconds=2 wait=2
      return done
    | few =>
      http.begin status=200 type="a/b" size=6 seconds=2
        | failed => return done
      some_
      http.more seconds=2
        | tooMuch => http.breakOff; return done
        | failed => return done
      http.end
        | short => return done
      return done
    | pieces =>
      http.begin status=201 type="a/b" size=5 seconds=2
        | failed => return done
      some_
      http.more seconds=2
        | tooMuch => http.breakOff; return done
        | failed => return done
      http.end
        | short => return done
      return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu logged main
  net.listenOn port=%d
    | failed => exit status=1
  repeat
    door.next most=20
      | over | failed => exit status=1
    guest.spawn
''' % (PORT + 3, PORT + 2)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1200], flush=True)
with tempfile.TemporaryDirectory() as d:
    text = PROGRAM.replace("  START\n", f"  {START}\n" if TLS else "").replace("NEEDS", ", identity : identity" if TLS else "").replace("RUN", "tlsServer.agree seconds=5\n    | failed => return done\n  safeApp.client" if TLS else "app.client")
    todo = [("logged", text.replace("MAIN", "tsu logged main")), ("plain", text.replace("MAIN", "tsu main"))] + ([] if TLS else [("short", SHORT)])
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for (name, _), (ok, out) in zip(todo, pool.map(lambda x: build.build(d, *x, HEAD), todo)): check(f"{name} builds", ok and "warning" not in out, out[out.find("error"):])
    if failed: sys.exit(1)
    if TLS: subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=x", "-days", "9", "-addext", "subjectAltName=IP:127.0.0.1", "-keyout", d + "/.key", "-out", d + "/.cert"], check=True, capture_output=True); trust = ssl.create_default_context(cafile=d + "/.cert")
    def raw(data, port=PORT, end=False):
        """Sends this, and gives our port and all that comes."""
        with socket.create_connection(("127.0.0.1", port), 5) as c:
            mine = c.getsockname()[1]
            if TLS: c = trust.wrap_socket(c, server_hostname="127.0.0.1")
            c.settimeout(8); c.sendall(data); b = b""
            if end: c.close(); return mine, b
            try:
                while x := c.recv(65536): b += x
            except (ConnectionResetError, ssl.SSLEOFError): pass
            c.close(); return mine, b
    def ask(path, method="GET", more="", body="", **o): return raw(f"{method} {path} HTTP/1.1\r\nHost: a\r\nConnection: close\r\n{more}\r\n{body}".encode(), **o)
    def started(name, conf, *arguments, port=PORT):
        open(d + "/.log.conf", "w").write(conf); p = subprocess.Popen([f"{d}/{name}", *arguments], cwd=d, stdout=open(d + "/log", "wb")); assert build.listens(port, p); return p
    def lines(n):
        """Waits for so many, and a little for one too many."""
        end = time.time() + 8
        while open(d + "/log", "rb").read().count(b"\n") < n and time.time() < end: time.sleep(.02)
        time.sleep(.1); return [json.loads(l, object_pairs_hook=once) for l in open(d + "/log", "rb").read().split(b"\n")[:-1]]
    def once(pairs): assert len(dict(pairs)) == len(pairs), pairs; return dict(pairs)
    p = started("logged", "format = json")
    try:
        me, got = ask("/a?key=SECRET", more="Cookie: SECRET\r\n"); l = lines(2); ms = l[1].pop("milliseconds", None); [x.pop("time") for x in l]; same = [("client", f"127.0.0.1:{me}"), ("method", "GET"), ("path", "/a")]
        check("first the request", len(l) == 2 and list(l[0].items()) == [("level", "info"), ("name", "httpLog.asked"), ("message", "asked"), *same], l)
        check("then the answer", list(l[1].items()) == [("level", "info"), ("name", "httpLog.answered"), ("message", "answered"), *same, ("status", 200), ("bytes", len(got)), ("whole", True)] and isinstance(ms, int), l)
        for path in "/499", "/500", "/503": ask(path)
        l = lines(8); check("the level is that of the status", [(x["status"], x["level"]) for x in l[3::2]] == [(499, "info"), (500, "error"), (503, "error")] and {x["level"] for x in l[::2]} == {"info"}, l)
        ask("/a", "BREW"); x = lines(10)[-1]; check("a method of nobody's", x["method"] == "other", x)
        ask("/" + "x" * 5000); x = lines(12)[-1]; check("a long path is cut", x["path"] == "/" + "x" * 999 + "...", x)
        me, got = raw(b"nonsense SECRET\r\n\r\n"); x = lines(13)[-1]; x.pop("time"); check("what was no request", b" 400 " in got and x == {"level": "info", "name": "httpLog.refused", "message": "this was no request, or it took too long", "client": f"127.0.0.1:{me}", "status": 400}, x)
        ask("/body", "POST", "Content-Length: 11\r\n", "SECRET SECR"); x = lines(15)[-1]; check("a body that is too long", (x["name"], x["level"], x["status"], x["path"]) == ("httpLog.answered", "info", 413, "/body"), x)
        # The request is in the log while its body is still on its way.
        with socket.create_connection(("127.0.0.1", PORT)) as c:
            if TLS: c = trust.wrap_socket(c, server_hostname="127.0.0.1")
            c.sendall(b"POST /body HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nab"); l = lines(16); check("the request is there before the answer", len(l) == 16 and l[-1]["name"] == "httpLog.asked", l[-1]); c.close()
        x = lines(17)[-1]; check("who goes before the answer", (x["name"], x["path"]) == ("httpLog.gone", "/body"), x)
        with socket.create_connection(("127.0.0.1", PORT)) as c:
            if TLS: c = trust.wrap_socket(c, server_hostname="127.0.0.1")
            c.close()
        check("who only comes and goes makes no line", len(lines(17)) == 17, lines(17)); check("nothing that a client wrote but the path", "SECRET" not in open(d + "/log").read())
    finally: p.kill(); p.wait()
    p = started("logged", "format = json\nlevel httpLog = error")
    try: ask("/a"); raw(b"nonsense\r\n\r\n"); ask("/500"); l = lines(1); check("`level httpLog = error` leaves what went wrong here", [x["status"] for x in l] == [500], l)
    finally: p.kill(); p.wait()
    p = started("logged", "format = json\nlevel httpLog.answered = off")
    try: ask("/500"); l = lines(1); check("only the requests", [x["name"] for x in l] == ["httpLog.asked"], l)
    finally: p.kill(); p.wait()
    p = started("logged", "format = json", "hide")
    try: ask("/secret"); l = lines(2); check("a program can show something else than the path", [x.get("word") for x in l] == ["/se"] * 2 and l[1]["status"] == 200 and "secret" not in str(l), l)
    finally: p.kill(); p.wait()
    for name, conf in ("logged", "level httpLog = off"), ("plain", ""):
        p = started(name, conf)
        try: b = ask("/500")[1]; time.sleep(.3); check(f"nothing: {name} {conf}", b" 500 " in b and not open(d + "/log", "rb").read())
        finally: p.kill(); p.wait()
    if not TLS:
        behind = socket.create_server(("127.0.0.1", PORT + 3)); answer = b"HTTP/1.1 203 OK\r\n\r\n" + b"y" * 99
        def serve():
            c, _ = behind.accept(); c.sendall(answer); c.close()
        threading.Thread(target=serve, daemon=True).start(); p = started("short", "format = json", port=PORT + 2)
        try:
            for i, (path, status, whole, o) in enumerate([("/whole?SECRET", 200, True, {}), ("/x", 500, True, {}), ("/pieces", 201, True, {}), ("/few", 200, False, {}), ("/back", 203, True, {})]):
                me, b = ask(path, port=PORT + 2, **o); l = lines(2 * i + 2)[2 * i:]
                check(f"with `readHead`: {path}", [x["name"] for x in l] == ["httpLog.asked", "httpLog.answered"] and all((x["client"], x["path"], x["method"]) == (f"127.0.0.1:{me}", path.split("?")[0], "GET") for x in l) and (l[1]["status"], l[1]["bytes"], l[1]["whole"], l[1]["level"]) == (status, len(b), whole, "error" if status == 500 else "info"), (l, b))
            ask("/body", "POST", "Content-Length: 5\r\n", "ab", port=PORT + 2, end=True); l = lines(12)[10:]; check("with `readHead`: gone in its body", [x["name"] for x in l] == ["httpLog.asked", "httpLog.gone"], l)
            b = raw(b"GET / HT", PORT + 2)[1]; l = lines(13)[12:]; check("with `readHead`: half a head", len(l) == 1 and (l[0]["status"], l[0]["bytes"]) == (408, len(b)) and "path" not in l[0], l)
        finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
