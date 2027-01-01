#!/usr/bin/env python3
"""docker.py: programs in a container with the usual filter for system calls (seccomp) of Docker, which Kubernetes has as well, and with a `/etc/resolv.conf` like that of a pod.
Needs Docker and the image `ubuntu:26.04`, but no network. The server for names is Python, with the `/usr` of this computer. Not in tests/all.sh."""
import build, os, subprocess, sys, tempfile, time
failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:600])
PROGRAM = '''
tsu function first (arguments : texts) -> run (program : text, arguments : texts) | names (how : text, host : text) | bad := match arguments with
  | "run" :: program :: rest => run program rest | [how, host] => names how host | _ => bad
tsu function closed (how : text) -> yes | no := if how == "closed" then yes else no
tsu function none_ -> ok (variables : texts, input : bytes) := ok [] .empty
tsu function shown (status : nat, output : bytes, errors : bytes) -> ok (data : bytes) := ok (s!"{status} ".toUTF8 ++ output ++ "|".toUTF8 ++ errors)
tsu function together (addresses : texts) -> ok (text : text) := ok (" ".intercalate addresses)
tsu main (outside : outside)
  arguments
    | err => exit status=2
  first
    | bad => exit status=2
    | run =>
      placeOf text=program path=program
        | bad => exit status=2
      none_
      command.run most=1000 seconds=1
        | late => print text="late"; exit status=4
        | tooMuch => exit status=5
        | missing => exit status=6
        | failed => reasonText; print; exit status=7
      shown
      write data=data
        | err => exit status=8
      exit status=0
  closed
    | yes => confine
        | err => reasonText; print; exit status=9
  dns.server
  dns.lookUpAll
    | missing => print; exit status=1
  together
  write text=text
    | err => exit status=8
  exit status=0
'''
# 127.0.0.2 is silent, and 127.0.0.3 has a problem. 127.0.0.1 knows, but one name only over TCP.
SERVER = r'''
import socket, struct, threading
NAMES = {"db.shop.svc.cluster.local": [1], "other.svc.cluster.local": [2], "example.com": [3], "db": [9], "both.shop.svc.cluster.local": [4, 6], "six.test": [6], "long.test": list(range(10, 90)), "pinned.test": [99]}
def answer(q, tcp):
    host = []; i = 12
    while q[i]: host.append(q[i + 1:i + 1 + q[i]].decode()); i += 1 + q[i]
    name = ".".join(host); kind = q[i + 2]; l = NAMES.get(name)
    ips = [bytes([10, 0, 0, n]) for n in l or [] if n != 6] if kind == 1 else [socket.inet_pton(socket.AF_INET6, "2001:db8::6") for n in l or [] if n == 6] if kind == 28 else []
    cut = len(ips) > 20 and not tcp; ips = ips[:5] if cut else ips
    return q[:2] + struct.pack(">HHHHH", 0x8180 | (0x200 if cut else 0) | (3 if l is None else 0), 1, len(ips), 0, 0) + q[12:i + 5] + b"".join(b"\xc0\x0c" + struct.pack(">HHIH", kind, 1, 60, len(x)) + x for x in ips)
def udp(ip, how):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.bind((ip, 53))
    while True:
        q, a = s.recvfrom(999); r = how(q)
        if r: s.sendto(r, a)
def tcp():
    t = socket.socket(); t.bind(("127.0.0.1", 53)); t.listen()
    while True:
        c, _ = t.accept(); q = b""
        # libc asks for both kinds over one connection.
        while x := c.recv(999):
            q += x
            while len(q) > 2 and len(q) >= 2 + q[0] * 256 + q[1]: n = 2 + q[0] * 256 + q[1]; b = answer(q[2:n], True); c.sendall(struct.pack(">H", len(b)) + b); q = q[n:]
        c.close()
def end(q):
    i = 12
    while q[i]: i += 1 + q[i]
    return i + 5
for f, *a in ((udp, "127.0.0.1", lambda q: answer(q, False)), (udp, "127.0.0.2", lambda q: None), (udp, "127.0.0.3", lambda q: q[:2] + struct.pack(">HHHHH", 0x8182, 1, 0, 0, 0) + q[12:end(q)]), (tcp,)): threading.Thread(target=f, args=a).start()
import time; time.sleep(.3); print("up", flush=True)
'''
# What libc says, with the same files and servers.
LIBC = '''
import socket, sys
for h in sys.argv[1:]:
    try: print(h, *sorted({x[4][0] for x in socket.getaddrinfo(h, None)}))
    except socket.gaierror: print(h)
'''
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "app", PROGRAM, build.HEAD.replace("public section", "public import Tsunagi.Command\npublic section")); check("builds", ok, out[-2000:])
    if not ok: sys.exit(1)
    open(d + "/resolv.conf", "w").write("search shop.svc.cluster.local svc.cluster.local cluster.local\nnameserver 127.0.0.2\nnameserver 127.0.0.3\nnameserver 127.0.0.1\noptions ndots:5 timeout:1 attempts:1\n"); open(d + "/libc.py", "w").write(LIBC); open(d + "/server.py", "w").write(SERVER)
    name = f"tsunagi-docker-{os.getpid()}"
    p = subprocess.Popen(["docker", "run", "--rm", "--name", name, "--network", "none", "--add-host", "pinned.test:10.9.9.9", "--add-host", "pinned.test:2001:db8::9", "--add-host", "Known:10.9.9.8", "--cpuset-cpus", ",".join(map(str, sorted(os.sched_getaffinity(0)))), "-v", f"{d}:/made:ro", "-v", f"{d}/resolv.conf:/etc/resolv.conf:ro", "-v", "/usr:/usr:ro", "-w", "/made",
      "ubuntu:26.04", "/usr/bin/python3", "-I", "/made/server.py"], stdout=subprocess.PIPE)
    def run(*a, env=()):
        r = subprocess.run(["docker", "exec", *[x for e in env for x in ("-e", e)], name, "/made/app", *a], capture_output=True, timeout=30, text=True); return r.returncode, r.stdout + r.stderr
    try:
        check("the server is there", p.stdout.readline() == b"up\n")
        r = subprocess.run(["docker", "exec", name, "/usr/bin/grep", "Seccomp:", "/proc/self/status"], capture_output=True); check("there is a filter", r.stdout.split() == [b"Seccomp:", b"2"], r)
        r = run("run", "/bin/sh", "-c", "echo out; echo err >&2; exit 7"); check("another program", r == (0, "7 out\n|err\n"), r)
        r = run("run", "/bin/sleep", "60"); check("too long", r == (4, "late"), r)
        for how in ("open", "closed"):
            for host, want in (("db", "10.0.0.1"), ("other", "10.0.0.2"), ("example.com", "10.0.0.3"), ("db.", "10.0.0.9"), ("other.svc.cluster.local", "10.0.0.2")): r = run(how, host); check(f"{how}: {host}", r == (0, want), r)
            r = run(how, "none"); check(f"{how}: no such name", r == (1, "none: there is no such name\n"), r)
        names = ["db", "db.", "both", "six.test", "long.test", "example.com", "pinned.test", "PINNED.test", "known", "known.", "localhost", "none", "none.test", "10.1.2.3", "::1", "ip6-localhost"]
        r = subprocess.run(["docker", "exec", name, "/usr/bin/python3", "-I", "/made/libc.py", *names], capture_output=True, timeout=60, text=True).stdout.splitlines()
        check("libc knows them", "db 10.0.0.1" in r and len(r) == len(names), r)
        for line in r:
            host, *want = line.split(); s = time.time(); got = run("closed", host); s = time.time() - s; check(f"like libc: {host}, {len(want)} addresses ({s:.1f} s)", got[0] == (0 if want else 1) and (not want or sorted(got[1].split()) == want), (got, want))
        r = run("open", "db", env=["DNS_SERVER=127.0.0.1:54"]); check("no variable of our own", r == (0, "10.0.0.1"), r)
    finally: subprocess.run(["docker", "kill", name], capture_output=True); p.wait()
sys.exit(failed > 0)
