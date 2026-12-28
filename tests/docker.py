#!/usr/bin/env python3
"""docker.py: programs in a container with the usual filter for system calls (seccomp) of Docker, which Kubernetes has as well, and with a `/etc/resolv.conf` like that of a pod.
Needs Docker and the image `ubuntu:26.04`, but no network. The server for names is Python, with the `/usr` of this computer. Not in tests/all.sh."""
import build, os, subprocess, sys, tempfile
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
    | bad => exit status=3
  dns.lookUpAll
    | missing => print; exit status=1
  together
  write text=text
    | err => exit status=8
  exit status=0
'''
SERVER = '''
import socket, struct
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.bind(("127.0.0.1", 53)); print("up", flush=True)
while True:
    q, a = s.recvfrom(999); host = []; i = 12
    while q[i]: host.append(q[i + 1:i + 1 + q[i]].decode()); i += 1 + q[i]
    ip = {"db.shop.svc.cluster.local": 1, "other.svc.cluster.local": 2, "example.com": 3, "db": 9}.get(".".join(host)); found = ip is not None and q[i + 2] == 1
    s.sendto(q[:2] + struct.pack(">HHHHH", 0x8180 | (0 if ip else 3), 1, int(found), 0, 0) + q[12:i + 5] + (b"\\xc0\\x0c" + struct.pack(">HHIH", 1, 1, 60, 4) + bytes([10, 0, 0, ip]) if found else b""), a)
'''
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "app", PROGRAM, build.HEAD.replace("public section", "public import Tsunagi.Command\npublic section")); check("builds", ok, out[-2000:])
    if not ok: sys.exit(1)
    open(d + "/resolv.conf", "w").write("search shop.svc.cluster.local svc.cluster.local cluster.local\nnameserver 127.0.0.1\noptions ndots:5\n"); open(d + "/server.py", "w").write(SERVER)
    name = f"tsunagi-docker-{os.getpid()}"
    p = subprocess.Popen(["docker", "run", "--rm", "--name", name, "--network", "none", "--cpuset-cpus", "0-15", "-v", f"{d}:/made:ro", "-v", f"{d}/resolv.conf:/etc/resolv.conf:ro", "-v", "/usr:/usr:ro", "-w", "/made",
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
        r = run("open", "db", env=["DNS_SERVER=127.0.0.1:54"]); check("another server by the variable", r == (1, "db: no answer\n"), r)
    finally: subprocess.run(["docker", "kill", name], capture_output=True); p.wait()
sys.exit(failed > 0)
