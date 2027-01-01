#!/usr/bin/env python3
"""real.py PORT [SECONDS]: the real Prometheus and Grafana in Docker, with the files of `programs/Measured`. Every chart must have something to show. PORT to PORT + 3 must be free. With SECONDS all stays for so long after the test, to look at it: Grafana is at PORT + 3.
Not part of `tests/all.sh`. Takes half a minute. All can only be reached from this computer, and is gone afterwards."""
import json, os, shutil, socket, subprocess, sys, tempfile, threading, time, urllib.error, urllib.parse, urllib.request
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE + "/.."]; import build
CPUS = ",".join(map(str, sorted(os.sched_getaffinity(0)))); PORT = int(sys.argv[1]); STAY = int(sys.argv[2]) if len(sys.argv) > 2 else 0; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
def ask(url, body=None):
    try:
        with urllib.request.urlopen(urllib.request.Request(url, data=body and json.dumps(body).encode(), headers={"Content-Type": "application/json"}), timeout=5) as r: return json.loads(r.read())
    except (OSError, ValueError) as e: return {"error": repr(e)}
def until(f, seconds):
    end = time.time() + seconds
    while time.time() < end:
        if x := f(): return x
        time.sleep(.3)
with tempfile.TemporaryDirectory() as d:
    files = d + "/files"; shutil.copytree(HERE + "/../../programs/Measured", files); source = open(files + "/Main.lean").read().replace("18095", str(PORT)).replace("18096", str(PORT + 1))
    f = open(files + "/prometheus.yml").read().replace("18096", str(PORT + 1)).replace("scrape_interval: 5s", "scrape_interval: 1s"); open(files + "/prometheus.yml", "w").write(f)
    f = open(files + "/grafana/provisioning/datasources/prometheus.yml").read().replace("timeInterval: 5s", "timeInterval: 1s"); open(files + "/grafana/provisioning/datasources/prometheus.yml", "w").write(f)
    open(files + "/cpus.yml", "w").write('services: {prometheus: {cpuset: "CPUS"}, grafana: {cpuset: "CPUS"}}\n'.replace("CPUS", CPUS))
    ok, out = build.build(d, "measured", source, ""); check("the program", ok, out)
    if not ok: sys.exit(1)
    compose = ["docker", "compose", "-p", f"tsunagi-metrics-{os.getpid()}", "-f", files + "/compose.yml", "-f", files + "/cpus.yml"]; env = {**os.environ, "PROMETHEUS_PORT": str(PORT + 2), "GRAFANA_PORT": str(PORT + 3)}
    p = subprocess.Popen([d + "/measured"], cwd=d); stop = False
    def load():
        n = 0
        while not stop:
            n += 1
            for path, body in (("/", None), ("/order", b"count=%d" % (n * 7 % 150)), ("/pack", b""), *([("/none", None)] if n % 9 == 0 else [])):
                try: urllib.request.urlopen(urllib.request.Request(f"http://127.0.0.1:{PORT}{path}", data=body), timeout=5).read()
                except OSError: pass
            if n % 20 == 0:
                with socket.create_connection(("127.0.0.1", PORT)) as s: s.sendall(b"nonsense\r\n\r\n"); s.recv(999)
            time.sleep(.01)
    try:
        build.listens(PORT + 1, p); page = urllib.request.urlopen(f"http://127.0.0.1:{PORT + 1}/metrics").read(); r = subprocess.run(["docker", "run", "--rm", "-i", "--cpuset-cpus", CPUS, "--pull", "never", "--network", "none", "--entrypoint", "promtool", "prom/prometheus:v3.5.0", "check", "metrics"], input=page, capture_output=True); check("promtool has nothing to say", r.returncode == 0 and not r.stdout + r.stderr, r)
        threads = [threading.Thread(target=load) for _ in range(4)]; [t.start() for t in threads]
        r = subprocess.run([*compose, "up", "-d", "--pull", "never"], env=env, capture_output=True, text=True); check("compose", r.returncode == 0, r.stderr)
        prometheus, grafana = (f"http://127.0.0.1:{PORT + i}" for i in (2, 3)); up = lambda: [t for t in ask(prometheus + "/api/v1/targets").get("data", {}).get("activeTargets", []) if t["health"] == "up"]
        check("Prometheus gets the numbers", until(up, 20), ask(prometheus + "/api/v1/targets")); check("Grafana is there", until(lambda: ask(grafana + "/api/health").get("database") == "ok", 40)); time.sleep(8)
        board = ask(grafana + "/api/dashboards/uid/tsunagi").get("dashboard", {}); check("it has the charts, for who has not logged in", len(board.get("panels", [])) == 16, board)
        def values(panel):
            q = [{"refId": t["refId"], "datasource": {"type": "prometheus", "uid": "prometheus"}, "expr": t["expr"].replace("$__rate_interval", "4s").replace("$job", ".*").replace("$instance", ".*"), "instant": True, "range": False} for t in panel["targets"]]
            r = ask(grafana + "/api/ds/query", {"queries": q, "from": "now-1m", "to": "now"}); return [v for x in r.get("results", {}).values() for g in x.get("frames", []) for v in (g["data"]["values"] or [[]])[-1]], r
        for panel in board.get("panels", []): v, r = values(panel); check(f"{panel['title']}: {[round(x, 4) for x in v[:4]]}", v and all(isinstance(x, (int, float)) for x in v) and "error" not in json.dumps(r).lower().replace("errors", ""), r)
        total = lambda q: float(ask(prometheus + "/api/v1/query?" + urllib.parse.urlencode({"query": q})).get("data", {}).get("result", [{}])[0].get("value", [0, -1])[1])
        check("orders of the program itself", total("sum(shop_orders_taken_total)") > 50 and total("sum(rate(shop_orders_taken_total[5s]))") > 1)
        if STAY: print(f"{grafana}/d/tsunagi", flush=True); time.sleep(STAY)
    except Exception as e: check("the test", False, repr(e))
    finally:
        stop = True; subprocess.run([*compose, "down", "-v", "-t", "2"], env=env, capture_output=True); p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
