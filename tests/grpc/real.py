#!/usr/bin/env python3
"""real.py: our gRPC with that of Go (grpc-go), in all combinations, in the clear and over TLS, and h2spec, which tries HTTP/2 itself. In Docker, with `summerwind/h2spec:2.6.0` and an image `tsunagi-grpc-peer`, which is made here if there is none.
Not part of `tests/all.sh`. It takes the ports 18279 to 18282, on this computer only."""
import concurrent.futures, os, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + "/.."); import build
IMAGE = "tsunagi-grpc-peer"; NAME = f"tsunagi-grpc-{os.getpid()}"; P = 18279; failed = 0
HEAD = "module\npublic import Tsunagi public import TsunagiGrpc.Tls public import Talk.Talk\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
def run(*l, seconds=100): r = subprocess.run(l, capture_output=True, text=True, timeout=seconds); return r.returncode, r.stdout + r.stderr
# On the same processors as this one, which `taskset` may have limited.
CPUS = ",".join(map(str, sorted(os.sched_getaffinity(0))))
def docker(*l): return ["docker", "run", "--rm", "--cpuset-cpus", CPUS, "--pull", "never", "--network", "host", *l]
def certificate(d):
    r = lambda *l: subprocess.run(["openssl", *l], cwd=d, check=True, capture_output=True); new = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
    r("req", "-x509", *new, "-days", "30", "-keyout", "ca.key", "-out", "ca.pem", "-subj", "/CN=ca"); r("req", *new, "-keyout", "k.pem", "-out", "r.csr", "-subj", "/CN=localhost")
    open(d + "/e", "w").write("subjectAltName=DNS:localhost,IP:127.0.0.1\n"); r("x509", "-req", "-in", "r.csr", "-CA", "ca.pem", "-CAkey", "ca.key", "-CAcreateserial", "-days", "30", "-extfile", "e", "-out", "c.pem")
with tempfile.TemporaryDirectory() as d:
    if run("docker", "image", "inspect", IMAGE)[0]:
        os.mkdir(d + "/image")
        for f in (HERE + "/peer.go", HERE + "/Dockerfile", build.ROOT + "/programs/Talk/talk.proto"): shutil.copy(f, d + "/image")
        code, out = run("docker", "build", "-q", "-t", IMAGE, d + "/image", seconds=900); check("the image", code == 0, out)
    os.chmod(d, 0o755); certificate(d)
    # One after the other: both take the same packages.
    for n, text, head in (("client", open(HERE + "/Client.lean").read(), HEAD), ("talk", open(build.ROOT + "/programs/Talk/Main.lean").read(), "")): check(n, *build.build(d, n, text, head))
    if failed: sys.exit(1)
    v = ["-v", d + ":/c:ro", "--user", str(os.getuid())]; ours = [subprocess.Popen([d + "/talk", str(P)]), subprocess.Popen([d + "/talk", str(P + 1), d + "/c.pem", d + "/k.pem"])]
    try:
        for i, more in enumerate(([], ["/c/c.pem", "/c/k.pem"])): check(f"server {i} of Go", *(lambda r: (r[0] == 0, r[1]))(run(*docker("-d", "--name", f"{NAME}-{i}", *v, IMAGE, "serve", str(P + 2 + i), *more))))
        time.sleep(1); jobs = {}
        with concurrent.futures.ThreadPoolExecutor(6) as pool:
            for t, tls in (("", 0), (" over TLS", 1)):
                jobs["Go asks us" + t] = 18, pool.submit(run, *docker(*v, IMAGE, "call", f"127.0.0.1:{P + tls}", *(["/c/ca.pem"] if tls else [])))
                jobs["we ask Go" + t] = 13, pool.submit(run, d + "/client", str(P + 2 + tls), *([d + "/ca.pem"] if tls else []))
                jobs["h2spec" + t] = 0, pool.submit(run, *docker("summerwind/h2spec:2.6.0", "-h", "127.0.0.1", "-p", str(P + tls), "-o", "2", *(["-t", "-k"] if tls else [])))
            for n, (count, j) in jobs.items():
                code, out = j.result(); check(n, code == 0 and (out.count("ok  ") == count if count else "146 passed" in out), "\n".join(l for l in out.split("\n") if not l.startswith("ok")))
        for p in ours: p.terminate(); check("our server ends", p.wait(15) == 0)
    finally:
        for p in ours: p.kill()
        for i in range(2): run("docker", "rm", "-f", f"{NAME}-{i}")
sys.exit(1 if failed else 0)
