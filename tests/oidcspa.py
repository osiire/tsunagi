#!/usr/bin/env python3
"""oidcspa.py PORT PROGRAM: the login where the browser fetches the token (`programs/Spa`), against an Entra ID that is made here. The signatures are real ones, made by `openssl`. PORT and the next two must be free."""
import hashlib, html, http.client, json, os, re, socket, subprocess, sys, tempfile, time
from entra import *
from urllib.parse import parse_qsl, urlencode, urlsplit
PORT = int(sys.argv[1]); IDP = PORT + 2; APP = os.path.abspath(sys.argv[2]); failed = 0
TENANT, CLIENT, OTHER = "8a1f5c1e-0d3b-4c5e-9f57-2b1f0c9d7e11", "11111111-2222-3333-4444-555555555555", "99999999-2222-3333-4444-555555555555"
KEY = "0123456789abcdef0123456789abcdef"; HOME = "https://app.example.com"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
def rsa(d, name, bits=2048, exponent=65537):
    subprocess.run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", f"rsa_keygen_bits:{bits}", "-pkeyopt", f"rsa_keygen_pubexp:{exponent}", "-out", f"{d}/{name}.rsa"], check=True, capture_output=True)
    n = subprocess.run(["openssl", "rsa", "-in", f"{d}/{name}.rsa", "-noout", "-modulus"], check=True, capture_output=True, text=True).stdout.split("=")[1].strip()
    return {"kty": "RSA", "use": "sig", "kid": name, "n": text64(bytes.fromhex(n)), "e": text64(exponent.to_bytes((exponent.bit_length() + 7) // 8, "big"))}
def signed(d, j, key="one", kid=None, alg="RS256", hash="sha256"):
    said = text64(json.dumps({"alg": alg, "kid": kid or key}).encode()) + "." + text64(json.dumps(j).encode())
    sign = subprocess.run(["openssl", "dgst", f"-{hash}", "-sign", f"{d}/{key}.rsa"], input=said.encode(), check=True, capture_output=True).stdout
    return said + "." + text64(sign)
def ask(path, cookies={}, method="GET", body=None, **headers):
    c = http.client.HTTPConnection("127.0.0.1", PORT, timeout=15); h = {"Accept": "text/html", **{k.replace("_", "-"): v for k, v in headers.items()}}
    if cookies: h["Cookie"] = "; ".join(f"{k}={v}" for k, v in cookies.items())
    c.request(method, path, body=body, headers=h); a = c.getresponse(); a.text = a.read().decode(); c.close()
    a.set = {l.split("=", 1)[0]: l.split(";")[0].split("=", 1)[1] for l in a.headers.get_all("Set-Cookie", [])}; a.place = a.headers["Location"]; return a
def begin(path="/"):
    a = ask(path); return a, dict(parse_qsl(urlsplit(a.place).query))
def claims(nonce, **change):
    now = int(time.time()); j = {"iss": f"https://127.0.0.1:{IDP}/{TENANT}/v2.0", "aud": CLIENT, "tid": TENANT, "nonce": nonce, "exp": now + 3600, "nbf": now, "oid": OID, "name": "Ann", "preferred_username": "ann@example.com"}
    for k, v in change.items():
        if v is None: j.pop(k)
        else: j[k] = v
    return j
def send(token, cookies, **headers): return ask("/login/token", cookies, "POST", urlencode({"id_token": token}), Content_Type="application/x-www-form-urlencoded", **headers)
seen = 0
def why():
    global seen; stop = time.time() + 5
    # Without the lines that `http` writes itself.
    while len(l := [x for x in open(f"{d}/log", encoding="utf-8").read().splitlines() if " httpLog." not in x]) <= seen and time.time() < stop: time.sleep(.005)
    seen = len(l); return (l or [""])[-1]

with tempfile.TemporaryDirectory() as d:
    certificate(d, "good", "IP:127.0.0.1"); open(d + "/trust", "w").write(open(d + "/good.pem").read())
    one, two, small, low = rsa(d, "one"), rsa(d, "two"), rsa(d, "small", bits=1024), rsa(d, "low", exponent=3)
    entra = Entra(d, IDP, TENANT, CLIENT); entra.keys = {"keys": [{"kty": "EC", "kid": "other"}, one, small, low]}
    env = {**os.environ, "SPA_ADDRESS": f"127.0.0.1:{PORT}", "SPA_LOGIN_TENANT": TENANT, "SPA_LOGIN_CLIENT": CLIENT, "SPA_LOGIN_SPA": "true", "SPA_LOGIN_HOME": HOME, "SPA_LOGIN_CALLBACK": "/", "SPA_LOGIN_KEY": KEY, "SPA_LOGIN_AUTHORITY": "127.0.0.1", "SPA_LOGIN_PORT": str(IDP), "SPA_LOGIN_TRUST": d + "/trust"}
    for what, more in [("no secret and no spa", {"SPA_LOGIN_SPA": "false"}), ("a callback that is no path", {"SPA_LOGIN_CALLBACK": "back"}), ("a callback with a question", {"SPA_LOGIN_CALLBACK": "/a?b"}), ("a callback to another computer", {"SPA_LOGIN_CALLBACK": "//evil.test"})]:
        r = subprocess.run([APP], cwd=d, env={**env, **more}, capture_output=True, text=True, timeout=10); check(f"does not start with {what}", r.returncode == 2 and "cannot start" in r.stdout, r)
    server = subprocess.Popen([APP], cwd=d, env=env, stdout=open(f"{d}/log", "w"))
    try:
        for _ in range(200):
            if socket.socket().connect_ex(("127.0.0.1", PORT)) == 0: break
            time.sleep(.02)

        # To Entra ID and to the page that fetches the token.
        a, q = begin("/a?b=c")
        check("goes to Entra ID", a.status == 303 and q["redirect_uri"] == HOME and q["code_challenge_method"] == "S256", a.place)
        n = len(entra.asked); r = ask(f"/?code=%22%3E%3Cb%3E&state={q['state']}", a.set)
        data = {k: html.unescape(v) for k, v in re.findall(r' data-(\w+)="([^"]*)"', r.text)}
        check("the page has what the script needs", r.status == 200 and data["client"] == CLIENT and data["redirect"] == HOME and data["code"] == '"><b>' and data["url"] == f"https://127.0.0.1:{IDP}/{TENANT}/oauth2/v2.0/token", (r.status, data))
        check("the verifier is the one of this login", text64(hashlib.sha256(data["verifier"].encode()).digest()) == q["code_challenge"], data)
        check("nothing of the address can become HTML", "<b>" not in r.text, r.text)
        script = re.search(r"<script>(.*)</script>", r.text, re.S)[1]; policy = r.headers["Content-Security-Policy"]
        import base64
        check("only this script may run", f"'sha256-{base64.b64encode(hashlib.sha256(script.encode()).digest()).decode()}'" in policy and "default-src 'none'" in policy and f"connect-src https://127.0.0.1:{IDP}" in policy, policy)
        check("not kept, and no session yet", r.headers["Cache-Control"] == "no-store" and not r.set and n == len(entra.asked), (r.set, len(entra.asked)))
        r = ask(f"/?code=c&state={begin()[1]['state']}", a.set); check("not for the state of another login", r.status == 400, r.status)

        # The token.
        now = int(time.time())
        r = send(signed(d, claims(q["nonce"])), a.set)
        check("logged in, and back where it was", r.status == 303 and r.place == "/a?b=c" and "__Host-session" in r.set and r.set.get("__Host-login") == "", (r.status, r.place, r.set, why()))
        head, _ = entra.asked[-1]; check("the keys were asked for", head.startswith(f"GET /{TENANT}/discovery/v2.0/keys HTTP/1.1\r\n"), head)
        s = {"__Host-session": r.set["__Host-session"]}; r = ask("/", s); check("it is known who it is", r.status == 200 and OID in r.text and "ann@example.com" in r.text, r.text)
        why()
        def refused(what, words, make):
            a, q = begin(); r = send(make(q["nonce"]), a.set); w = why()
            check(f"refuses {what}", r.status == 502 and "__Host-session" not in r.set and words in w, (r.status, r.set, w))
        def resigned(nonce):
            head, _, sign = signed(d, claims(nonce)).split(".")
            return f"{head}.{text64(json.dumps(claims(nonce, oid=OTHER)).encode())}.{sign}"
        refused("claims that were changed", "signature", resigned)
        refused("another key under this name", "signature", lambda n: signed(d, claims(n), key="two", kid="one"))
        refused("a key that Entra ID does not show", "does not show", lambda n: signed(d, claims(n), key="two"))
        refused("a short key", "signature", lambda n: signed(d, claims(n), key="small"))
        refused("another hash", "signature", lambda n: signed(d, claims(n), hash="sha384"))
        for alg in ("none", "HS256", "RS384"): refused(f"alg {alg}", "not signed with RS256", lambda n: signed(d, claims(n), alg=alg))
        refused("no signature", "signature", lambda n: signed(d, claims(n)).rsplit(".", 1)[0] + ".")
        refused("a longer signature", "signature", lambda n: signed(d, claims(n)).replace(".", ".", 2) + "AAAA")
        for what, change, words in [("another issuer", {"iss": "x"}, "somebody else"), ("another program", {"aud": OTHER}, "another program"), ("another tenant", {"tid": OTHER}, "another tenant"), ("a token that is over", {"exp": now - 400}, "is over"), ("no end", {"exp": None}, "no end"), ("a token for later", {"nbf": now + 600}, "not good yet"), ("nobody", {"oid": None}, "who it is")]:
            refused(what, words, lambda n: signed(d, claims(n, **change)))
        refused("the token of another login", "another login", lambda n: signed(d, claims(begin()[1]["nonce"])))
        a, q = begin(); r = send(signed(d, claims(q["nonce"]), key="low"), a.set); check("a small exponent is fine", r.status == 303, why())
        why()
        a, q = begin(); t = signed(d, claims(q["nonce"])); n = len(entra.asked)
        r = send(t, {}); check("no token without a login that was begun", r.status == 400 and "no login" in why() and len(entra.asked) == n, r.status)
        r = send(t, a.set, Sec_Fetch_Site="cross-site"); check("no token from another site", r.status == 403 and len(entra.asked) == n, r.status)
        r = ask("/login/token", a.set, "POST", "x=1"); check("no token at all", r.status == 502 and "no token" in why(), r.status)
        r = send("x" * 30000, a.set); check("too long", r.status == 413, r.status)
        entra.reply = says("500 Internal Server Error", {}); r = send(t, a.set); check("no keys", r.status == 502 and "no keys" in why(), r.status)
        entra.reply = says("200 OK", {"keys": 1}); r = send(t, a.set); check("keys that are none", r.status == 502 and "does not show" in why(), r.status)
        entra.keys = {"keys": [two]}; r = send(signed(d, claims(q["nonce"]), key="two"), a.set); check("a new key is taken at once", r.status == 303, why())
        check("no token in the log", t not in open(d + "/log").read())
        check("it still runs", server.poll() is None)
    finally:
        server.kill(); server.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
