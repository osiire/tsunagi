#!/usr/bin/env python3
"""network.py PORT: IPv6, a port that programs share, options of connections, who the other side is, UDP as a server, and tasks that only wait."""
import build, os, shutil, socket, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); failed = 0
PROGRAM = '''tsu cell ticks : nat := 0
tsu function tick -> ok writes ticks := ok (ticks + 1)
tsu function report (address : address) -> ok (data : bytes) reads ticks := ok s!"{address.text} {ticks}\\n".toUTF8
tsu function reply (address : address, data : bytes) -> ok (data : bytes) := ok (s!"{address.text} {data.size} ".toUTF8 ++ data.extract 0 9)
tsu part ticker -> never
  repeat
    afterMilliseconds milliseconds=100
    sleepUntil
    tick
tsu part answerer -> never
  openUdp
    | err => exit status=1
  bindUdp port=PORT
    | err => close it=udp; exit status=1
  repeat
    after seconds=1000000
    waitRead conn=udp
      | timeout | err => close it=udp; exit status=1
    receiveFrom
      | again => continue
      | err => close it=udp; exit status=1
    reply
    sendTo
      | ok | again | err => continue
tsu part visit (conn : connection) -> done
  noDelay
    | err => close it=conn; return done
  keepAlive seconds=60
    | err => close it=conn; return done
  peerUser
    | err =>
      peerAddress
        | err => close it=conn; return done
      report
      net.sendAll seconds=5
        | failed => close it=conn; return done
      net.receiveSome seconds=5
        | got | eof => close it=conn; return done
        | failed => close it=conn; return done
    | ok => close it=conn; return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  ticker.spawn
  answerer.spawn
  socket
    | err => exit status=1
  reuse
    | err => close it=socket; exit status=1
  bindAll port=PORT
    | err => close it=socket; exit status=1
  listen queue=9
    | err => close it=socket; exit status=1
  repeat
    door.next most=9
      | over | failed => exit status=1
    guest.spawn
'''.replace("PORT", str(PORT))
# Its argument says where to listen, for TCP and UDP: an address, or `all`.
SIX = '''tsu function place (arguments : texts) -> all | one (text : text) := match arguments with | [a] => if a == "all" then all else one a | _ => all
tsu function reply (address : address, data : bytes) -> ok (data : bytes) := ok (s!"{address.text} ".toUTF8 ++ data)
tsu function begin -> ok (data : bytes) := ok .empty
tsu part sayWhy (why : reason) -> done
  reasonText
  print
  return done
tsu part hear (address : address) -> never
  udpAt
    | err => sayWhy; exit status=3
  repeat
    after seconds=1000000
    waitRead conn=udp
      | timeout | err => close it=udp; exit status=1
    receiveFrom
      | again => continue
      | err => close it=udp; exit status=1
    reply
    sendTo
      | ok | again => continue
      | err => sayWhy; continue
tsu part visit (conn : connection) -> done
  peerAddress
    | err => close it=conn; return done
  begin
  reply
  net.sendAll seconds=5
    | failed => close it=conn; return done
  close it=conn
  return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  arguments
    | err => exit status=2
  place
    | one =>
      address
        | bad => exit status=2
      hear.spawn
      net.listenAt
        | failed => sayWhy; exit status=1
    | all =>
      net.listenForAll port=PORT
        | failed => sayWhy; exit status=1
  repeat
    door.next most=9
      | over | failed => exit status=1
    guest.spawn
'''.replace("PORT", str(PORT))
# Its arguments are its name, which everybody hears who connects, how to listen, and where.
SHARED = '''tsu function place (arguments : texts) -> shared (name : text, text : text) | alone (name : text, text : text) | bad := match arguments with | [name, "shared", a] => shared name a | [name, _, a] => alone name a | _ => bad
tsu function bytesOf (name : text) -> ok (data : bytes) := ok name.toUTF8
tsu part visit (conn : connection, name : text) -> done
  bytesOf
  net.sendAll seconds=5
    | failed => close it=conn; return done
  close it=conn
  return done
tsu part guest (conn : connection, seat : door.seat, name : text) -> done
  visit
  door.leave
  return done

tsu main
  arguments
    | err => exit status=2
  place
    | bad => exit status=2
    | shared =>
      address
        | bad => exit status=2
      net.listenShared
        | failed => exit status=1
    | alone =>
      address
        | bad => exit status=2
      net.listenAt
        | failed => exit status=1
  repeat
    door.next most=99
      | over | failed => exit status=1
    guest.spawn
'''
def shared(d):
    def start(name, how, host): p = subprocess.Popen([d + "/shared", name, how, f"{host}:{PORT}"]); time.sleep(.3); return p
    def ask(host):
        with socket.create_connection((host.strip("[]"), PORT), 3) as s: return s.recv(9).decode()
    for host in ("127.0.0.1", "[::1]"):
        l = [start(n, "shared", host) for n in "ab"]
        try:
            # All who come at once have a place, also if the program is slow to take them.
            o = [x.split() for x in subprocess.run(["ss", "-Hltn", f"sport = :{PORT}"], capture_output=True, text=True).stdout.splitlines()]; most = min(1024, int(open("/proc/sys/net/core/somaxconn").read())); check("many may come at once", [x[2] for x in o] == [str(most)] * 2, o)
            got = [ask(host) for _ in range(200)]; check(f"two programs share a port at {host}", set(got) == {"a", "b"} and min(got.count("a"), got.count("b")) > 40, (got.count("a"), got.count("b"), [p.poll() for p in l]))
            c = start("c", "alone", host); check("nobody gets it who does not say so", c.poll() == 1, c.poll()); c.kill(); c.wait()
            l[0].kill(); l[0].wait(); got = {ask(host) for _ in range(50)}; check("when one has gone, the other has all", got == {"b"}, got)
        finally: [p.kill() for p in l]; [p.wait() for p in l]
        p = start("a", "alone", host); c = start("b", "shared", host); check("nor from one who does not share", p.poll() is None and c.poll() == 1, (p.poll(), c.poll())); [(x.kill(), x.wait()) for x in (p, c)]
def six(d):
    def run(place, talk, front=()):
        p = subprocess.Popen([*front, d + "/six", place], stderr=subprocess.PIPE, start_new_session=True)
        try: time.sleep(.3 if not front else .8); return talk()
        except OSError as e: return repr(e)
        # The whole group: strace does not pass a signal on.
        finally: os.killpg(p.pid, 9); p.wait(5)
    def tcp(host):
        try:
            with socket.create_connection((host, PORT), 3) as s:
                want = s.getsockname(); got = b""
                while x := s.recv(99): got += x
                return got.decode() == (f"[{want[0].partition('%')[0]}{'%' + str(want[3]) if want[3] else ''}]:{want[1]} " if ":" in host else "%s:%d " % want)
        except OSError as e: return repr(e)
    def udp(host):
        with socket.socket(socket.AF_INET6 if ":" in host else socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.settimeout(1); s.connect(socket.getaddrinfo(host, PORT, type=socket.SOCK_DGRAM)[0][4]); s.send(b"hi")
            try: got = s.recv(99).decode()
            except OSError as e: return repr(e)
            want = s.getsockname(); return got.split()[0].endswith(f":{want[1]}") and got.startswith("[" + want[0].partition("%")[0] if ":" in host else want[0] + ":") and got.endswith(" hi")
    def both(hosts): return lambda: [(tcp(h), udp(h)) for h in hosts]
    yes, no = (True, True), "ConnectionRefusedError(111, 'Connection refused')"
    r = run(f"[::1]:{PORT}", both(["::1", "127.0.0.1"])); check("at ::1", r == [yes, (no, no)], r)
    r = run(f"127.0.0.1:{PORT}", both(["127.0.0.1", "::1"])); check("at 127.0.0.1", r == [yes, (no, no)], r)
    r = run(f"[::]:{PORT}", both(["::1", "127.0.0.1"])); check("at :: with both kinds", r == [yes, yes], r)
    r = run(f"0.0.0.0:{PORT}", both(["127.0.0.1", "::1"])); check("at 0.0.0.0", r == [yes, (no, no)], r)
    r = run("all", lambda: [tcp("::1"), tcp("127.0.0.1")]); check("for all", r == [True, True], r)
    # An address that counts only in one network. Its zone must be there, or no answer can come back.
    near = [l.split() for l in open("/proc/net/if_inet6")]; near = [(socket.inet_ntop(socket.AF_INET6, bytes.fromhex(a)), int(i, 16)) for a, i, _, scope, flags, _ in near if scope == "20" and not int(flags, 16) & 0x48]
    if near: h, i = near[0]; r = run(f"[::]:{PORT}", both([f"{h}%{i}"])); check("an address with a zone", r == [yes], r); r = run(f"[{h}%{i}]:{PORT}", both([f"{h}%{i}"])); check("at an address with a zone", r == [yes], r)
    for place, code, want in (("[2001:db8::1]:%d" % PORT, 3, b"no way"), ("[fe80::1]:%d" % PORT, 3, b""), ("localhost:80", 2, b"")):
        r = subprocess.run([d + "/six", place], capture_output=True, timeout=5); check(f"not at {place}", r.returncode in (1, code) and want in r.stderr, r)
    # As if Linux ran without IPv6.
    if shutil.which("strace"):
        without = ["strace", "-f", "-qq", "-o", d + "/trace", "-e", "trace=socket", "-e", "inject=socket:error=EAFNOSUPPORT:when=1"]
        r = run("all", lambda: [tcp("127.0.0.1"), tcp("::1")], without); t = open(d + "/trace").read(); check("without IPv6", r == [True, no] and "AF_INET6" in t and "EAFNOSUPPORT" in t, (r, t))
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1500])
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "net", PROGRAM); check("builds", ok, out)
    if not ok: sys.exit(1)
    p = subprocess.Popen([d + "/net"])
    try:
        build.listens(PORT, p)
        def ask(host="127.0.0.1"):
            s = socket.create_connection((host, PORT), 5); return s, s.recv(99).decode()
        s, a = ask(); check("the address of the other side", a.split()[0] == "%s:%d" % s.getsockname(), a)
        o = subprocess.run(["ss", "-tnoi", f"sport = :{PORT}"], capture_output=True, text=True).stdout; check("Linux asks after silence", "timer:(keepalive,5" in o or "timer:(keepalive,60" in o or "timer:(keepalive,1min" in o, o)
        b = ask()[1]; time.sleep(1); c = ask()[1]; n = int(c.split()[1]) - int(b.split()[1]); check("a task that sleeps 0.1 seconds at a time", 7 <= n <= 11, n)
        out = subprocess.run(["hostname", "-I"], capture_output=True, text=True).stdout.split(); out = [x for x in out if "." in x]
        if out: check("from outside too", ask(out[0])[1].startswith(out[0] + ":"), out)
        check("UDP only from inside", f"127.0.0.1:{PORT}" in subprocess.run(["ss", "-uln"], capture_output=True, text=True).stdout)
        u = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); u.bind(("127.0.0.1", 0)); u.settimeout(2)
        for data in (b"hello", b"", b"x" * 65000):
            u.sendto(data, ("127.0.0.1", PORT)); got = u.recvfrom(99)[0]; check(f"a message of {len(data)}", got == b"127.0.0.1:%d %d " % (u.getsockname()[1], len(data)) + data[:9], got)
        cpu = open(f"/proc/{p.pid}/stat").read().split(); time.sleep(.5); check("no work while all wait", int(open(f"/proc/{p.pid}/stat").read().split()[13]) - int(cpu[13]) <= 2)
    finally: p.kill(); p.wait()
    ok, out = build.build(d, "six", SIX); check("builds", ok, out)
    if ok: six(d)
    ok, out = build.build(d, "shared", SHARED); check("builds", ok, out)
    if ok: shared(d)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
