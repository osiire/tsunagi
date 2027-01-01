#!/usr/bin/env python3
"""metrics.py MEASURED PORT: what a program says to Prometheus. MEASURED is `programs/Measured`, made with PORT for its pages and PORT + 1 for its numbers. Both must be free, and so must PORT + 2."""
import build, os, re, socket, subprocess, sys, tempfile, time, urllib.error, urllib.request
EXE = os.path.abspath(sys.argv[1]); PORT = int(sys.argv[2]); failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1500], flush=True)
def raw(port, data, seconds=8):
    with socket.create_connection(("127.0.0.1", port), 5) as s:
        s.settimeout(seconds); s.sendall(data); b = b""
        try:
            while x := s.recv(65536): b += x
        except ConnectionResetError: pass
        return b
LINE = re.compile(r'([a-zA-Z_][a-zA-Z0-9_]*)(?:\{((?:[a-zA-Z_][a-zA-Z0-9_]*="(?:[^"\\\n]|\\[\\"n])*",?)*)\})? (-?[0-9.]+)')
def read(text):
    """The numbers by name and labels. Strict: each line must be right, and each name must have its type before it, once."""
    out = {}; types = {}
    for l in text.split("\n")[:-1]:
        if l.startswith("# HELP "): continue
        if l.startswith("# TYPE "): _, _, n, t = l.split(" "); assert n not in types, l; types[n] = t; continue
        m = LINE.fullmatch(l); assert m, l
        labels = tuple((k, re.sub(r"\\(.)", lambda x: "\n" if x[1] == "n" else x[1], v)) for k, v in re.findall(r'([a-zA-Z_0-9]+)="((?:[^"\\]|\\.)*)"', m[2] or ""))
        assert m[1] in types or types.get(re.sub("_(bucket|sum|count)$", "", m[1])) == "histogram", l
        assert (m[1], labels) not in out, l; out[m[1], labels] = float(m[3])
    assert text.endswith("\n"); return out
def page(port):
    with urllib.request.urlopen(f"http://127.0.0.1:{port}/metrics", timeout=5) as r: return r.headers, read(r.read().decode())
def post(path, body=b""):
    try:
        with urllib.request.urlopen(urllib.request.Request(f"http://127.0.0.1:{PORT}{path}", data=body), timeout=5) as r: return r.status
    except urllib.error.HTTPError as e: return e.code
HEAD = "module\npublic import Tsunagi public import Tsunagi.Metrics public import TsunagiHttp.Https public import TsunagiHttp.Metrics\npublic section\nopen Tsunagi\n"
PROGRAM = """
namespace shop
tsu counter ordersTaken "orders \\"taken\\"\\nhere \\\\" (kind : text, size : nat)
tsu gauge busy "busy"
tsu histogram packing "packing" below 10, 1500
tsu counter many "many" (n : nat)
end shop
tsu function nasty -> ok (kind : text) := ok "a\\"b\\\\\\nc} 7\\nü"
tsu function next (n : nat) -> ok (n : nat) | done := if n ≥ 50 then done else ok (n + 1)
tsu function zero -> ok (n : nat) := ok 0
tsu function sentNone -> ok (sent : http.Sent) := ok { status := 200, bytes := 5 }
-- Over TLS it is the same: only that this builds.
tsu part client (conn : served) -> done
  https.welcome
  repeat
    https.nextRequest idle=1 seconds=1
      | over => httpMetrics.refused; return done
    now
    httpMetrics.page
    https.reply seconds=1
      | over => elapsed; httpMetrics.answered route="/"; return done
    elapsed
    httpMetrics.answered route="/"
tsu part forPrometheus -> never
  address text="127.0.0.1:%d"
    | bad => exit status=3
  httpMetrics.keep
  reasonText
  print
  exit status=4
tsu main
  metrics.limitLabels most=20
  nasty
  shop.ordersTaken size=3
  shop.ordersTaken.add size=3 amount=41
  shop.busy value=5
  shop.busy.up
  shop.busy.down
  shop.busy.down
  shop.packing milliseconds=9
  shop.packing milliseconds=10
  shop.packing milliseconds=1500
  zero
  repeat
    next
      | done => break
    shop.many
  forPrometheus.spawn
  harden
    | err => exit status=1
  after seconds=1
  sleepUntil
  confine
    | err => print text="no confine\\n"; exit status=5
  print text="confined\\n"
  repeat
    after seconds=3600
    sleepUntil
"""
with tempfile.TemporaryDirectory() as d:
    ps = []
    def start(*a): p = subprocess.Popen(a, cwd=d, stderr=subprocess.PIPE); ps.append(p); return p
    try:
        ok, out = build.build(d, "own", PROGRAM % (PORT + 2), HEAD); check("it is built", ok, out[-3000:])
        p = start(EXE); check("it listens", build.listens(PORT, p) and build.listens(PORT + 1, p))
        h, m = page(PORT + 1); check("the type of the page", h["content-type"] == "text/plain; version=0.0.4; charset=utf-8", h["content-type"])
        check("counters are there from the beginning", m["shop_orders_taken_total", (("size", "small"),)] == 0 and m["shop_waiting", ()] == 0, m)
        check("when it began", abs(m["process_start_time_seconds", ()] - time.time()) < 20, m)
        # All that it has open, and the connection that asks.
        time.sleep(.1); n = len(os.listdir(f"/proc/{p.pid}/fd")); m = page(PORT + 1)[1]; check("how much is open", m["process_open_fds", ()] == n + 1, (m["process_open_fds", ()], n))
        rss = int(re.search(r"VmRSS:\s+(\d+)", open(f"/proc/{p.pid}/status").read())[1]) * 1024; check("memory", abs(m["process_resident_memory_bytes", ()] - rss) < rss / 10, (m["process_resident_memory_bytes", ()], rss))
        r = [post("/order", b"count=%d" % c) for c in (1, 5, 50, 500, 0)]; post("/pack"); post("/none/%d" % 7); raw(PORT, b"nonsense\r\n\r\n"); raw(PORT, b"BREW / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n")
        time.sleep(.1); m = page(PORT + 1)[1]; get = lambda n, **l: m.get((n, tuple(l.items())))
        check("what it counts itself", [get("shop_orders_taken_total", size=s) for s in ("small", "medium", "large")] == [2, 1, 1] and get("shop_waiting") == 3, (r, m))
        check("how long packing took", get("shop_packing_seconds_count") == 1 and .03 <= get("shop_packing_seconds_sum") < .5 and get("shop_packing_seconds_bucket", le="0.025") == 0, m)
        check("requests", get("http_requests_total", method="POST", route="/order", status="303") == 4 and get("http_requests_total", method="POST", route="/order", status="400") == 1 and get("http_requests_total", method="POST", route="other", status="404") == 1, m)
        check("a method of nobody's is no label", get("http_requests_total", method="other", route="other", status="404") == 1 and not any("BREW" in str(k) for k in m), m)
        check("what was no request", get("http_refused_total", status="400") == 1, m)
        b = [get("http_request_duration_seconds_bucket", method="POST", route="/order", le=x) for x in "0.001 0.002 0.005 0.01 0.025 0.05 0.1 0.25 0.5 1 2.5 5 10 +Inf".split()]; check("buckets only grow, and the last one has all", b == sorted(b) and b[-1] == 5 == get("http_request_duration_seconds_count", method="POST", route="/order"), b)
        c = [socket.create_connection(("127.0.0.1", PORT)) for _ in range(7)]; time.sleep(.1); m = page(PORT + 1)[1]; check("connections", get("tsunagi_connections") == 7, get("tsunagi_connections")); [x.close() for x in c]; time.sleep(.1); m = page(PORT + 1)[1]; check("and when they are gone", get("tsunagi_connections") == 0, get("tsunagi_connections"))
        used = lambda: sum(map(int, open(f"/proc/{p.pid}/stat").read().rsplit(")", 1)[1].split()[11:13])) / os.sysconf("SC_CLK_TCK")
        for _ in range(1500): post("/order", b"count=1")
        m = page(PORT + 1)[1]; check("processor time", .02 < get("process_cpu_seconds_total") and abs(get("process_cpu_seconds_total") - used()) < .05, (get("process_cpu_seconds_total"), used())); check("none is forgotten", get("shop_orders_taken_total", size="small") == 1502 and get("http_requests_total", method="POST", route="/order", status="303") == 1504, m)
        check("nothing else is there", b" 404 " in raw(PORT + 1, b"GET / HTTP/1.1\r\n\r\n") and b" 404 " in raw(PORT + 1, b"GET /metricsx HTTP/1.1\r\n\r\n") and b" 404 " in raw(PORT + 1, b"POST /metrics HTTP/1.1\r\n\r\n"))
        s = socket.create_connection(("127.0.0.1", PORT + 1)); t = time.time(); page(PORT + 1); check("a silent one is let go", 1 < time.time() - t < 5, time.time() - t); s.close()
        for _ in range(50): socket.create_connection(("127.0.0.1", PORT + 1)).close()
        opened = lambda: len(os.listdir(f"/proc/{p.pid}/fd")); end = time.time() + 3; page(PORT + 1)
        while opened() != n and time.time() < end: time.sleep(.05)
        check("nothing stays open", opened() == n, (opened(), n)); check("it still runs", p.poll() is None)

        q = start(d + "/own"); check("the other one listens", build.listens(PORT + 2, q)); m = page(PORT + 2)[1]
        check("a label with all that is odd", get("shop_orders_taken_total", kind='a"b\\\nc} 7\nü', size="3") == 42, m); check("a gauge", get("shop_busy") == 4, m)
        check("the bounds: nothing took longer than its bucket says", [get("shop_packing_seconds_bucket", le=x) for x in ("0.01", "1.5", "+Inf")] == [1, 2, 3] and get("shop_packing_seconds_sum") == 1.519, m)
        check("no more labels than allowed, and it says how many are missing", sum(k[0] == "shop_many_total" for k in m) == 20 and get("tsunagi_metrics_lost_total", metric="shop_many_total") == 30, m)
        check("confined", q.stderr.readline() == b"confined\n"); n, m = page(PORT + 2)[1], None; m = n
        check("memory and what is open, also after confine and harden", get("process_resident_memory_bytes") > 1e6 and get("process_open_fds") > 3, m)
        r = subprocess.run([d + "/own"], cwd=d, capture_output=True, timeout=10); check("an address that somebody has", r.returncode == 4 and r.stderr, r)
    except Exception as e: check("the test", False, repr(e))
    finally:
        for p in ps: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
