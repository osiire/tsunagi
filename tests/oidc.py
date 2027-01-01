#!/usr/bin/env python3
"""oidc.py PORT: the login with Entra ID, against one that is made here, and that lies, breaks off or is slow where it is told to. PORT and the next two must be free."""
import base64, build, hashlib, hmac, http.client, json, os, socket, subprocess, sys, tempfile, time
from entra import *
from urllib.parse import parse_qsl, quote, urlsplit
PORT = int(sys.argv[1]); IDP = PORT + 2; failed = 0
TENANT, CLIENT, OTHER = "8a1f5c1e-0d3b-4c5e-9f57-2b1f0c9d7e11", "11111111-2222-3333-4444-555555555555", "99999999-2222-3333-4444-555555555555"
SECRET = "a+b&c=d~e%f 8Q"; KEY = "0123456789abcdef0123456789abcdef"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
HEAD = "module\npublic import Tsunagi public import Tsunagi.Log public import TsunagiHttp public import TsunagiOidc\n@[expose] public section\nopen Tsunagi\n"
PROGRAM = """structure Config where
  address : Address
  login : oidc.Config
def wrong (c : Config) : List String := c.login.wrong
tsu config settings of Config file ".test.conf" environment "T" check wrong
tsu log notIn warn "no" (why : text)
tsu log cannotStart error "cannot start" (why : text)
tsu function taken (config : Config) -> ok (address : address, login : oidc.Config) := ok config.address config.login
tsu function route (request : http.Request) -> back | leave | other := match request.path with | "/login/back" => back | "/leave" => leave | _ => other
tsu function hello (user : oidc.User, request : http.Request) -> ok (answer : http.Answer) := ok (json.Value.answer (.object [("oid", user.oid), ("name", user.name), ("account", user.account), ("target", request.target)]))
tsu part answerTo (request : http.Request) -> ok (answer : http.Answer)
  route
    | back =>
      oidc.back seconds=2
        | no => notIn; return ok
      return ok
    | leave => oidc.leave; return ok
    | other =>
      oidc.who
        | unknown => oidc.enter; return ok
      hello
      return ok
tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=30 seconds=5
      | over => return done
    answerTo
    http.reply seconds=5
      | over => return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu logged main (outside : outside)
  settings.load
    | bad => cannotStart; log.exit status=2
  taken
  oidc.setUp config=login
    | failed => cannotStart; log.exit status=3
  net.listenAt
    | failed => log.exit status=4
  repeat
    door.next most=100
      | over | failed => log.exit status=5
    guest.spawn
"""
def sign(use, data, key=KEY, client=CLIENT): return hmac.digest(key.encode(), f"tsunagi-oidc {use} {TENANT} {client}\n".encode() + data, "sha256")
def seal(use, j, **more): said = text64(json.dumps(j).encode()); return said + "." + text64(sign(use, said.encode(), **more))
def ask(path, cookies={}, port=PORT, method="GET", **headers):
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=15); h = {"Accept": "text/html", **{k.replace("_", "-"): v for k, v in headers.items()}}
    if cookies: h["Cookie"] = "; ".join(f"{k}={v}" for k, v in cookies.items())
    c.request(method, path, headers=h); a = c.getresponse(); a.text = a.read().decode(); c.close()
    a.set = {l.split("=", 1)[0]: l.split(";")[0].split("=", 1)[1] for l in a.headers.get_all("Set-Cookie", [])}; a.place = a.headers["Location"]; return a
def begin(path="/", port=PORT):
    a = ask(path, port=port); q = dict(parse_qsl(urlsplit(a.place).query)); entra.nonce = q["nonce"]; return a, q
def login(path="/", token=None, reply=None):
    """All of it. Gives what the browser gets at the end."""
    a, q = begin(path); entra.token, entra.reply = token, reply; return ask(f"/login/back?code=c0de%2B&state={q['state']}&session_state=x", a.set)
seen = 0
# Without those that `http` writes itself.
def lines(): return [l for l in open(f"{d}/log", encoding="utf-8").read().splitlines() if " httpLog." not in l]
def why():
    """The next line of the log. Another thread writes it, so it may come after the answer."""
    global seen; stop = time.time() + 5
    while len(l := lines()) <= seen and time.time() < stop: time.sleep(.005)
    seen = len(l); return (l or [""])[-1]

with tempfile.TemporaryDirectory() as d:
    certificate(d, "good", "IP:127.0.0.1"); certificate(d, "name", "DNS:other.test"); certificate(d, "stranger", "IP:127.0.0.1")
    open(d + "/trust", "w").write(open(d + "/good.pem").read() + open(d + "/name.pem").read())
    ok, out = build.build(d, "app", PROGRAM, HEAD); check("it is built", ok, out[-3000:])
    if not ok: sys.exit(1)
    entra = Entra(d, IDP, TENANT, CLIENT); servers = []
    def env(port, **more): return {**os.environ, "T_ADDRESS": f"127.0.0.1:{port}", "T_LOGIN_TENANT": TENANT.upper(), "T_LOGIN_CLIENT": CLIENT, "T_LOGIN_SECRET": SECRET, "T_LOGIN_HOME": "https://app.example.com", "T_LOGIN_KEY": KEY, "T_LOGIN_AUTHORITY": "127.0.0.1", "T_LOGIN_PORT": str(IDP), "T_LOGIN_TRUST": d + "/trust", **{"T_LOGIN_" + k: v for k, v in more.items()}}
    def start(port, log, **more):
        servers.append(subprocess.Popen([d + "/app"], cwd=d, env=env(port, **more), stdout=open(f"{d}/{log}", "w")))
        for _ in range(200):
            if socket.socket().connect_ex(("127.0.0.1", port)) == 0: return
            time.sleep(.02)
    try:
        for what, more in [("a tenant that is none", {"TENANT": "common"}), ("a home with a path", {"HOME": "https://a.test/x"}), ("a home without TLS", {"HOME": "http://a.test"}), ("a home that looks like localhost", {"HOME": "http://localhost.evil.test"}), ("a short key", {"KEY": "x" * 31}), ("no trust", {"TRUST": d + "/nothing"})]:
            r = subprocess.run([d + "/app"], cwd=d, env=env(PORT, **more), capture_output=True, text=True, timeout=10); check(f"does not start with {what}", r.returncode in (2, 3) and "cannotStart" in r.stdout, r)
        start(PORT, "log"); start(PORT + 1, "log2", HOME="http://localhost:18080", LASTS="1m")

        # To Entra ID.
        a, q = begin("/a?b=c%20d"); u = urlsplit(a.place); cookie = a.headers["Set-Cookie"]
        check("goes to Entra ID", a.status == 303 and f"{u.scheme}://{u.netloc}{u.path}" == f"https://127.0.0.1:{IDP}/{TENANT}/oauth2/v2.0/authorize", a.place)
        check("asks properly", {k: q[k] for k in ("client_id", "response_type", "redirect_uri", "response_mode", "scope", "code_challenge_method")} == {"client_id": CLIENT, "response_type": "code", "redirect_uri": "https://app.example.com/login/back", "response_mode": "query", "scope": "openid profile", "code_challenge_method": "S256"}, q)
        check("the cookie is for this server alone", cookie.startswith("__Host-login=") and all(w in cookie for w in ("; Path=/", "; HttpOnly", "; Secure", "; SameSite=Lax", "; Max-Age=900")) and "Domain" not in cookie, cookie)
        check("nothing is kept on the way", a.headers["Cache-Control"] == "no-store")
        b, q2 = begin(); check("each login has values of its own", all(len(q[k]) == 43 and q[k] != q2[k] for k in ("state", "nonce", "code_challenge")) and len({q["state"], q["nonce"], q["code_challenge"]}) == 3)
        for h in ({"Sec-Fetch-Mode": "no-cors"}, {"Sec-Fetch-Mode": "cors"}, {"Accept": "image/png"}): a = ask("/favicon.ico", **h); check(f"no login for {h}", a.status == 401 and not a.set and not a.place, a.status)
        a = ask("/", method="POST"); check("no login for a POST", a.status == 401 and not a.set)

        # And back.
        a, q = begin("/a?b=c%20d"); r = ask(f"/login/back?code=c0de%2B&state={q['state']}", a.set); s = r.set.get("__Host-session", ""); head, asked = entra.asked[-1]; line = [l for l in r.headers.get_all("Set-Cookie", []) if "session" in l][0]
        check("logged in, and back where it was", r.status == 303 and r.place == "/a?b=c%20d", (r.status, r.place, lines()))
        check("its cookie too", all(w in line for w in ("; Path=/", "; HttpOnly", "; Secure", "; SameSite=Lax", "; Max-Age=28800")), line)
        check("the cookie of the login is gone", any(l.startswith("__Host-login=;") and "Max-Age=0" in l for l in r.headers.get_all("Set-Cookie")))
        verifier = asked.pop("code_verifier"); check("the code is asked for with the verifier", text64(hashlib.sha256(verifier.encode()).digest()) == q["code_challenge"] and 43 <= len(verifier) <= 128, verifier)
        check("and with all else", asked == {"grant_type": "authorization_code", "client_id": CLIENT, "client_secret": SECRET, "code": "c0de+", "redirect_uri": "https://app.example.com/login/back", "scope": "openid profile"} and head.startswith(f"POST /{TENANT}/oauth2/v2.0/token HTTP/1.1\r\n") and f"Host: 127.0.0.1:{IDP}\r\n" in head, (head, asked))
        session = {"__Host-session": s}; r = ask("/x?y", session); check("it is known who it is", r.status == 200 and json.loads(r.text) == {"oid": OID, "name": "山田 <b>", "account": "ann@example.com", "target": "/x?y"}, r.text)
        r = ask("/", {"a": "b=c", **session, "z": ""}); check("also among other cookies", r.status == 200)
        check("a scripts request too", ask("/", session, Sec_Fetch_Mode="cors").status == 200)
        for t, want in [("//evil.test/", "/"), ("/\\evil.test", "/"), ("/" + "x" * 1000, "/"), ("/" + "x" * 999, "/" + "x" * 999)]: r = login(t); check(f"from {t[:14]} to {want[:9]}", r.place == want, r.place)
        check("an object ID in large letters is the same", json.loads(ask("/", {"__Host-session": login(token={"oid": OID.upper()}).set["__Host-session"]}).text)["oid"] == OID)
        r = login(token={"name": "長" * 5000, "preferred_username": None}); check("a long name still fits", r.status == 303 and len(r.set["__Host-session"]) < 3500 and json.loads(ask("/", {"__Host-session": r.set["__Host-session"]}).text)["name"] == "長" * 100, len(str(r.set)))

        # Tokens that are not for us.
        now = int(time.time())
        def refused(what, words, **how):
            r = login(**how); w = why(); check(f"refuses {what}", r.status == 502 and "__Host-session" not in r.set and r.place is None and words in w and "127.0.0.1" not in r.text, (r.status, r.set, w))
        for what, t, words in [("another issuer", {"iss": f"https://127.0.0.1:{IDP}/{OTHER}/v2.0"}, "somebody else"), ("no issuer", {"iss": None}, "somebody else"), ("another program", {"aud": OTHER}, "another program"), ("several programs", {"aud": [CLIENT, OTHER]}, "another program"),
            ("another tenant", {"tid": OTHER}, "another tenant"), ("no tenant", {"tid": None}, "another tenant"), ("another nonce", {"nonce": "x"}, "another login"), ("no nonce", {"nonce": None}, "another login"), ("a token that is over", {"exp": now - 400}, "is over"), ("no end", {"exp": None}, "no end"), ("an end that is a text", {"exp": "99999999999"}, "no end"),
            ("a token for later", {"nbf": now + 600}, "not good yet"), ("nobody", {"oid": None}, "who it is"), ("an object ID that is none", {"oid": "x' or 1=1"}, "who it is"), ("two parts", lambda j: token(j).rsplit(".", 1)[0], "three parts"), ("no JSON", lambda j: "e30.bm9uZQ.c2ln", "no sense"), ("no Base64", lambda j: "e30.+/=.c2ln", "no sense")]: refused(what, words, token=t)
        check("clocks may be a little apart", login(token={"exp": now - 100, "nbf": now + 200}).status == 303)

        # Answers of all kinds.
        for f in (chunked, bytewise, toEnd): r = login(reply=f); check(f"reads an answer: {f.__name__}", r.status == 303, lines()[-1:])
        for f, words in [(cut, "cut off"), (short, "cut off"), (twice, "no answer"), (huge, "too long"), (junk, "no answer"), (silent, "too long"), (drips, "too long"), (flood, "too long"), (says("400 Bad Request", {"error": "invalid_client", "error_description": "AADSTS7000222: over\r\nTrace: 1"}), "AADSTS7000222"), (says("200 OK", {}), "no token"), (says("200 OK", []), "no token"), (says("302 Found", {}), "302")]:
            t = time.time(); refused(f"an answer: {f.__name__} {words}", words, reply=f); check("in time", time.time() - t < 6, time.time() - t)
        n = len(entra.asked)
        for entra.shows in ("name", "stranger"): refused(f"a certificate: {entra.shows}", "cannot be asked")
        entra.shows = "good"; check("and has sent it nothing", len(entra.asked) == n)
        check("no secret in the log", all(quote(x) not in l and x not in l for l in open(d + "/log", encoding="utf-8") for x in (SECRET, KEY, "c0de")))

        # What comes back in a wrong way. None of it goes to Entra ID.
        a, q = begin(); b, q2 = begin(); st = q["state"]; seed = json.loads(base64.urlsafe_b64decode(a.set["__Host-login"].split(".")[0] + "==="))["seed"]; L = "__Host-login"
        def nothing(what, path, cookies, words):
            r = ask("/login/back" + path, cookies); w = why(); check(f"refuses {what}", r.status == 400 and "__Host-session" not in r.set and words in w, (r.status, w))
        check("the test signs as the program does", ask("/", {"__Host-session": seal("session", {"oid": OID, "name": "", "account": "", "until": now + 100})}).status == 200)
        nothing("no cookie", f"?code=c&state={st}", {}, "no login"); nothing("the state of another login", f"?code=c&state={st}", b.set, "begun last"); nothing("no state", "?code=c", a.set, "begun last"); nothing("no code", f"?state={st}", a.set, "no code"); nothing("nothing at all", "", a.set, "begun last")
        nothing("half a %", f"?code=%4&state={st}", a.set, "no sense"); nothing("what Entra ID refused", f"?error=access_denied&error_description=AADSTS65004&state={st}", a.set, "AADSTS65004"); nothing("a refusal from a stranger", "?error=evil", a.set, "begun last")
        nothing("a login that took too long", f"?code=c&state={st}", {L: seal("login", {"seed": seed, "back": "/", "until": now - 1})}, "too long"); nothing("a session as a login", f"?code=c&state={st}", {L: seal("session", {"seed": seed, "back": "/", "until": now + 99})}, "no login")
        nothing("a changed cookie", f"?code=c&state={st}", {L: "A" + a.set[L][1:]}, "no login"); check("Entra ID was not asked", len(entra.asked) == n)
        r = ask(f"/login/back?code=c&state={st}", {L: seal("login", {"seed": seed, "back": "//evil.test", "until": now + 99})}); check("goes nowhere else, even if it is signed", r.place != "//evil.test", r.place)
        good = {"oid": OID, "name": "", "account": "", "until": now + 100}; body, mark = s.split(".")
        for what, v in [("over", seal("session", {**good, "until": now})), ("another use", seal("login", good)), ("another key", seal("session", good, key="x" * 32)), ("another program", seal("session", good, client=OTHER)), ("no end", seal("session", {k: v for k, v in good.items() if k != "until"})), ("changed", text64(json.dumps({**good, "oid": OTHER}).encode()) + "." + mark), ("no sign", body + "."), ("no sign at all", body), ("half a sign", body + "." + mark[:21]), ("a sign that goes on", s + "A"), ("a third part", s + ".x"), ("empty", ""), ("only a point", ".")]:
            r = ask("/", {"__Host-session": v}); check(f"no session: {what}", r.status == 303 and "/authorize?" in r.place, r.status)
        r = ask("/", {"session": s}); check("no session under another name", r.status == 303)

        r = ask("/leave", session, method="POST"); check("logs out, here and there", r.status == 303 and r.set == {"__Host-session": ""} and r.place == f"https://127.0.0.1:{IDP}/{TENANT}/oauth2/v2.0/logout" and "Max-Age=0" in r.headers["Set-Cookie"], (r.status, r.set, r.place))
        a, q = begin(port=PORT + 1); r = ask(f"/login/back?code=c&state={q['state']}", a.set, port=PORT + 1); l = r.headers.get_all("Set-Cookie")
        check("on localhost without TLS", r.status == 303 and set(r.set) == {"login", "session"} and not any("Secure" in x for x in l) and "Max-Age=60;" in l[1] and q["redirect_uri"] == "http://localhost:18080/login/back", l)
        check("both still run", all(p.poll() is None for p in servers))
    finally:
        for p in servers: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
