"""The real RabbitMQ in Docker, for the tests here. The image must be there already: `rabbitmq:4`, or what the first argument says. The server can only be reached from this computer."""
import base64, json, os, socket, subprocess, sys, threading, time, urllib.parse, urllib.request
IMAGE = sys.argv[1] if len(sys.argv) > 1 else "rabbitmq:4"; NAME = f"tsunagi-rabbitmq-{os.getpid()}"; PASSWORD = "pen cil,=ü"
CPUS = ",".join(map(str, sorted(os.sched_getaffinity(0))))
def docker(*l): return subprocess.run(["docker", *l], capture_output=True, text=True, timeout=100)
# Not as root: before the server has begun, that would make a file which the server cannot read then.
def ctl(*l): r = docker("exec", "-u", "rabbitmq", NAME, "rabbitmqctl", "-q", *l); return r.stdout + r.stderr
def until(f, seconds=60):
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        if f(): return True
        time.sleep(.1)
    return False
def certificate(d):
    os.chmod(d, 0o755); run = lambda *l: subprocess.run(["openssl", *l], cwd=d, check=True, capture_output=True); new = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=ca", "-keyout", "ca.key", "-out", "ca.pem")
    run("req", "-x509", *new, "-days", "9", "-subj", "/CN=leaf", "-CA", "ca.pem", "-CAkey", "ca.key", "-addext", "subjectAltName=IP:127.0.0.1", "-addext", "basicConstraints=critical,CA:FALSE", "-keyout", "leaf.key", "-out", "leaf.pem")
    # A key only for this test. The server there runs as another user, who must read it.
    os.chmod(d + "/leaf.key", 0o644); return open(d + "/ca.pem").read()
def start(d):
    open(d + "/90.conf", "w").write("listeners.ssl.default = 5671\nssl_options.cacertfile = /c/ca.pem\nssl_options.certfile = /c/leaf.pem\nssl_options.keyfile = /c/leaf.key\nssl_options.verify = verify_none\nssl_options.fail_if_no_peer_cert = false\n"); open(d + "/plugins", "w").write("[rabbitmq_management].\n")
    ports = [x for p in (5672, 5671, 15672) for x in ("-p", f"127.0.0.1::{p}")]
    # Not `--rm`: a test may kill it and start it again.
    return docker("run", "-d", "--pull", "never", "--cpuset-cpus", CPUS, "--name", NAME, "--hostname", "rabbit", "-e", "RABBITMQ_DEFAULT_USER=ann", "-e", "RABBITMQ_DEFAULT_PASS=first", *ports, "-v", d + ":/c:ro", "-v", d + "/90.conf:/etc/rabbitmq/conf.d/90-test.conf:ro", "-v", d + "/plugins:/etc/rabbitmq/enabled_plugins:ro", IMAGE)
def ready():
    if not until(lambda: all(docker("exec", "-u", "rabbitmq", NAME, "rabbitmq-diagnostics", "-q", "check_port_listener", p).returncode == 0 for p in ("5671", "15672"))): return False
    # RabbitMQ itself takes one with an ü wrongly from the environment.
    return not ctl("change_password", "ann", PASSWORD)
def stop(): docker("rm", "-f", "-v", NAME)
def port(n, name=NAME): return docker("port", name, str(n)).stdout.split("\n")[0].split(":")[1]
def api(method, path, body=None):
    """`path` in parts. Gives the answer, or the status if there is none, and says what is wrong."""
    r = urllib.request.Request(f"http://127.0.0.1:{port(15672)}/api/" + "/".join(urllib.parse.quote(p, safe="") for p in path), None if body is None else json.dumps(body).encode(), {"Authorization": "Basic " + base64.b64encode(f"ann:{PASSWORD}".encode()).decode(), "Content-Type": "application/json"}, method=method)
    try:
        with urllib.request.urlopen(r, timeout=60) as a: b = a.read(); return json.loads(b) if b else a.status
    except urllib.error.HTTPError as e: print("   ", method, *path, e.code, e.read()[:300].decode()); return e.code
class Relay:
    """Docker gives another port after each start, so the programs come through here."""
    def __init__(self, inside, name=NAME): self.to = port(inside, name); self.l = socket.create_server(("127.0.0.1", 0)); self.port = self.l.getsockname()[1]; threading.Thread(target=self.run, daemon=True).start()
    def run(self):
        while True:
            a, _ = self.l.accept()
            try: b = socket.create_connection(("127.0.0.1", int(self.to)), 2); b.settimeout(None)
            except OSError: a.close(); continue
            # Without this it would wait 40 ms now and then, which the programs do not.
            for x in (a, b): x.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            for x, y in ((a, b), (b, a)): threading.Thread(target=self.pass_, args=(x, y), daemon=True).start()
    def pass_(self, x, y):
        try:
            while data := x.recv(65536): y.sendall(data)
        except OSError: pass
        for s in (x, y):
            try: s.shutdown(socket.SHUT_RDWR)
            except OSError: pass
