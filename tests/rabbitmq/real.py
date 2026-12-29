#!/usr/bin/env python3
"""real.py [IMAGE]: the connection to the real RabbitMQ, in the clear and over TLS, in Docker, which must have the image already (`rabbitmq:4` if nothing is said).
Not part of `tests/all.sh`. The server can only be reached from this computer, and is gone afterwards."""
import concurrent.futures, os, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + "/.."); import build
IMAGE = sys.argv[1] if len(sys.argv) > 1 else "rabbitmq:4"; NAME = f"tsunagi-rabbitmq-{os.getpid()}"; PASSWORD = "pen cil,=ü"; failed = 0
HEAD = "module\npublic import Tsunagi public import TsunagiRabbitmq public import TsunagiRabbitmq.Tls\npublic section\nopen Tsunagi\n"
CPUS = ",".join(map(str, sorted(os.sched_getaffinity(0))))
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
def docker(*l): return subprocess.run(["docker", *l], capture_output=True, text=True, timeout=100)
# Not as root: before the server has begun, that would make a file which the server cannot read then.
def ctl(*l): r = docker("exec", "-u", "rabbitmq", NAME, "rabbitmqctl", "-q", *l); return r.stdout + r.stderr
def until(f, seconds=60):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        if f(): return True
        time.sleep(.1)
    return False
with tempfile.TemporaryDirectory() as d:
    os.chmod(d, 0o755); run = lambda *l: subprocess.run(["openssl", *l], cwd=d, check=True, capture_output=True); new = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=ca", "-keyout", "ca.key", "-out", "ca.pem")
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=leaf", "-CA", "ca.pem", "-CAkey", "ca.key", "-addext", "subjectAltName=IP:127.0.0.1", "-addext", "basicConstraints=critical,CA:FALSE", "-keyout", "leaf.key", "-out", "leaf.pem")
    # A key only for this test. The server there runs as another user, who must read it.
    os.chmod(d + "/leaf.key", 0o644)
    open(d + "/90.conf", "w").write("listeners.ssl.default = 5671\nssl_options.cacertfile = /c/ca.pem\nssl_options.certfile = /c/leaf.pem\nssl_options.keyfile = /c/leaf.key\nssl_options.verify = verify_none\nssl_options.fail_if_no_peer_cert = false\n")
    pem = open(d + "/ca.pem").read()
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        made = pool.submit(build.build, d, "visit", open(HERE + "/Visit.lean").read(), HEAD)
        r = docker("run", "-d", "--rm", "--pull", "never", "--cpuset-cpus", CPUS, "--name", NAME, "-e", "RABBITMQ_DEFAULT_USER=ann", "-e", "RABBITMQ_DEFAULT_PASS=first", "-p", "127.0.0.1::5672", "-p", "127.0.0.1::5671", "-v", d + ":/c:ro", "-v", d + "/90.conf:/etc/rabbitmq/conf.d/90-test.conf:ro", IMAGE)
        if r.returncode: print("FAIL no server:", r.stderr); sys.exit(1)
        try:
            ok, out = made.result(); check("the program", ok, out)
            check("the server", until(lambda: docker("exec", "-u", "rabbitmq", NAME, "rabbitmq-diagnostics", "-q", "check_port_listener", "5671").returncode == 0), docker("logs", NAME).stdout)
            if failed: sys.exit(1)
            # RabbitMQ itself takes one with an ü wrongly from the environment.
            check("the password", not ctl("change_password", "ann", PASSWORD))
            ports = [docker("port", NAME, p).stdout.split("\n")[0].split(":")[1] for p in ("5672", "5671")]; version = ctl("version").strip(); print("    RabbitMQ", version)
            def visit(tls, user="ann", password=PASSWORD, space="/", beat=10, stay=300, port=None): return subprocess.Popen([d + "/visit", "127.0.0.1", port or ports[tls], user, password, space, str(beat), str(stay)], env={"TRUST": pem, **build.names("127.0.0.1:1")} if tls else {}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            def end(p):
                try: out, _ = p.communicate(timeout=60); return out, p.returncode
                except subprocess.TimeoutExpired: p.kill(); return "it hangs", -1
            for tls, where in ((0, ""), (1, " over TLS")):
                l = [visit(tls), visit(tls, password="wrong"), visit(tls, space="/nowhere"), visit(tls, beat=1, stay=5000)]
                p = visit(tls, beat=7, stay=8000)
                check("what RabbitMQ knows of us" + where, until(lambda: "ann\t7" in ctl("list_connections", "user", "timeout"), 6), ctl("list_connections", "user", "timeout"))
                check("our name there" + where, '"visit"' in ctl("list_connections", "client_properties"), ctl("list_connections", "client_properties"))
                for n, p, want in zip(("there and back", "a wrong password", "no such virtual host", "five seconds with a heartbeat of one"), l, (("open " + version + "\nclosed\n", 0), "refused 403 ", "refused 530 ", ("open " + version + "\nclosed\n", 0))): got = end(p); check(n + where, got == want if type(want) is tuple else got[1] == 3 and got[0].startswith(want), got)
            check("TLS where there is none", (lambda r: r[1] == 4)(end(visit(1, port=ports[0]))))
            # The server is stopped from outside, and then it stands still without a word: no end comes, and only the silence shows it.
            log = docker("logs", NAME).stdout; check("nobody broke off", "client unexpectedly closed TCP connection" not in log and "missed heartbeats" not in log, log)
            l = [visit(0, beat=2, stay=60000), visit(1, beat=2, stay=60000)]; time.sleep(1); docker("pause", NAME); t = time.monotonic()
            got = [end(p) for p in l]; t = time.monotonic() - t; docker("unpause", NAME); check("it stands still", all(g == ("open " + version + "\nfailed the server has fallen silent\n", 4) for g in got) and 1.5 < t < 6, (got, t))
            l = [visit(0, stay=60000), visit(1, stay=60000)]; time.sleep(1); ctl("stop_app"); got = [end(p) for p in l]; check("it is stopped", all(g[1] == 3 and g[0].startswith("open " + version + "\nrefused 320 ") for g in got), got)
            ctl("start_app"); l = [visit(0, stay=60000), visit(1, stay=60000)]; time.sleep(1); docker("kill", NAME); got = [end(p) for p in l]; check("it is killed", all(g[1] == 4 and g[0].startswith("open " + version + "\nfailed ") for g in got), got)
        finally: docker("rm", "-f", NAME)
sys.exit(1 if failed else 0)
