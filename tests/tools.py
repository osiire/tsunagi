#!/usr/bin/env python3
"""tools.py DIRECTORY-OF-EXECUTABLES NAME PORT: the small programs. NAME is sizes, limited, names, watch, status, meter or mirror."""
import build, ctypes, fcntl, os, pty, random, resource, select, shutil, signal, socket, struct, subprocess, sys, tempfile, termios, threading, time
# A mistake here must not take all memory of the computer. In a release each cell reserves 64 GB of addresses, without using them.
if not os.environ.get("BOOST"): resource.setrlimit(resource.RLIMIT_AS, (12 << 30, resource.RLIM_INFINITY))
made, which, PORT = os.path.abspath(sys.argv[1]), sys.argv[2], int(sys.argv[3]); exe = f"{made}/{which}"; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:600])
t = tempfile.TemporaryDirectory(); d = t.name
def run(*a, **k):
    k.setdefault("stdin", subprocess.DEVNULL) if "input" not in k else None
    return subprocess.run([exe, *a], cwd=k.pop("cwd", d), capture_output=True, timeout=20, **k)
def until(f, seconds=5):
    end = time.time() + seconds
    while time.time() < end:
        x = f()
        if x: return x
        time.sleep(.01)
def file(name, data=b""):
    os.makedirs(os.path.dirname(f"{d}/{name}"), exist_ok=True); open(f"{d}/{name}", "wb").write(data)

def sizes():
    file("big/deep/er/a", b"x" * 100000); file("big/b", b"x" * 50000); file("small/c", b"x" * 10); file("top", b"x" * 2000); file(".hidden", b"x" * 9999)
    file("日本/ü", b"x" * 300); os.symlink("/etc", f"{d}/out"); os.symlink(".", f"{d}/round"); os.mkfifo(f"{d}/pipe"); os.mkdir(f"{d}/empty")
    r = run(); out = r.stdout.decode()
    lines = [l.split() for l in out.splitlines()]
    check("the names, the largest first", [l[-1] for l in lines[:5]] == ["big", ".hidden", "top", "日本", "small"], lines)
    r = run("small", "big/"); check("only these", b"small" in r.stdout and b"big" in r.stdout and b"top" not in r.stdout, r)
    for bad in ("missing", "", "/proc/self/fd/0/", "top"): r = run(bad); check(f"not {bad!r}", b"1 could not be read" in r.stdout and b"in 0 files" in r.stdout, r)
    os.mkdir(f"{d}/deep")
    for good in (f"{d}/big", "../big", f"/{d}/./big//"): r = run(good, cwd=f"{d}/deep"); check(f"anywhere: {good.replace(d, 'D')}", r.stdout.decode().splitlines()[0].split()[-1] == good and b"in 2 files" in r.stdout, r)
    open(os.fsencode(d) + b"/small/\xff\xfe", "wb").write(b"12345"); r = run("small"); check("a name that is no text", b"in 2 files" in r.stdout and b"15" in r.stdout, r); os.remove(os.fsencode(d) + b"/small/\xff\xfe")
    os.chmod(f"{d}/big/deep", 0); r = run(); os.chmod(f"{d}/big/deep", 0o755); check("a closed directory", os.getuid() == 0 or b"1 could not be read" in r.stdout, r)
    for i in range(40):
        os.makedirs(f"{d}/many/{i}")
        for j in range(100): open(f"{d}/many/{i}/{j}", "wb").write(b"12345")
    s = time.time(); r = run("many"); check("4000 files", b"in 4000 files" in r.stdout and b"20000" in r.stdout.replace(b"19.5 K", b"20000"), r); print(f"     {time.time() - s:.2f} s")
    p = subprocess.Popen([exe], cwd=d, stdout=subprocess.PIPE); p.stdout.close(); check("nobody reads", p.wait(10) == 1, p.returncode)

def no_clone3():
    """As in Docker and Kubernetes: a filter that answers clone3 (435) with ENOSYS and lets all else through."""
    code = b"".join(struct.pack("HBBI", *x) for x in [(0x20, 0, 0, 0), (0x15, 0, 1, 435), (6, 0, 0, 0x50000 | 38), (6, 0, 0, 0x7fff0000)]); b = ctypes.create_string_buffer(code, len(code))
    prog = ctypes.create_string_buffer(struct.pack("HxxxxxxQ", 4, ctypes.addressof(b)), 16); libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(38, 1, 0, 0, 0) or libc.prctl(22, 2, prog, 0, 0): raise OSError(ctypes.get_errno(), "seccomp")

def limited():
    r = run("5", "/bin/echo", "hi", preexec_fn=no_clone3); check("in a container, where there is no clone3", (r.returncode, r.stdout) == (0, b"hi\n"), r)
    r = run("5", "/usr/bin/sort", input=b"b\na\n"); check("a filter", (r.returncode, r.stdout) == (0, b"a\nb\n"), r)
    big = os.urandom(5000000); r = run("15", "/bin/cat", input=big); check("5 MB through it", r.stdout == big and r.returncode == 0, (r.returncode, len(r.stdout), r.stderr))
    # Short names. What lies where we run, or cannot be run, is not taken.
    with tempfile.TemporaryDirectory() as d:
        def put(n, mode): os.makedirs(os.path.dirname(f"{d}/{n}"), exist_ok=True); open(f"{d}/{n}", "w").write("#!/bin/sh\necho " + n); os.chmod(f"{d}/{n}", mode)
        def short(name, path): r = subprocess.run([exe, "5", name], cwd=d, input=b"b\na\n", capture_output=True, env={} if path is None else {"PATH": path}); return r.returncode, r.stdout
        put("sort", 0o755); put("one/sort", 0o644); os.makedirs(d + "/two/sort"); put("three/sort", 0o755); os.makedirs(d + "/four"); os.symlink("../three/sort", d + "/four/sort"); put("sub/x", 0o755); real = (0, b"a\nb\n")
        for what, name, path, want in (("a short name", "sort", "/usr/bin:/bin", real), ("without PATH", "sort", None, real), ("not from where we run", "sort", f".::{d}/no:/usr/bin", real),
          ("nor from a directory below", "x", "sub:/usr/bin", (127, b"")), ("a file that is no program, a directory", "sort", f"{d}/one:{d}/two:{d}/three:/usr/bin", (0, b"three/sort\n")), ("the first one", "sort", f"{d}/three:/usr/bin", (0, b"three/sort\n")),
          ("through a link", "sort", d + "/four", (0, b"three/sort\n")), ("with / it is a place", "./sort", "/usr/bin", (0, b"sort\n")), ("and below", "sub/x", "", (0, b"sub/x\n")),
          ("nowhere", "sort", "", (127, b"")), ("no name", "", "/usr/bin", (127, b"")), ("up", "..", "/usr/bin", (127, b"")), ("a long PATH", "sort", ":".join([d + "/no"] * 1500) + ":/usr/bin", real), ("a long name", "x" * 5000, "/usr/bin", (127, b""))):
            got = short(name, path); check(what, got == want, got)
    r = run("5", "/bin/sh", "-c", "exit 7"); check("its status", r.returncode == 7, r)
    r = run("5", "/bin/sh", "-c", "kill -9 $$"); check("a signal", r.returncode == 137, r)
    r = run("5", "/bin/sh", "-c", 'printf "%s|" "$@"', "x", "a b", "", "日本", "$HOME"); check("arguments", r.stdout.decode() == "a b||日本|$HOME|", r)
    s = time.time(); r = run("1", "/bin/sleep", "60"); check("too long", r.returncode == 124 and .9 < time.time() - s < 2, (r, time.time() - s))
    # Nothing keeps what it writes: that would be gigabytes.
    s = time.time(); p = subprocess.Popen([exe, "1", "/usr/bin/yes"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE); n = 0
    while x := os.read(p.stdout.fileno(), 65536): n += len(x)
    check("too long and loud", p.wait(5) == 124 and time.time() - s < 3 and n > 10**6, (p.returncode, n)); print(f"     {n // 10**6} MB passed on in a second")
    s = time.time(); r = run("1", "/bin/sh", "-c", "exec >&-; trap '' TERM; exec sleep 60"); check("its output is closed, but it goes on", r.returncode == 124 and time.time() - s < 3, r)
    r = run("5", "/missing"); check("missing", r.returncode == 127, r); r = run("5", "/etc/passwd"); check("not a program", r.returncode == 126 and b"denied" in r.stderr.lower() or r.returncode == 126, r)
    r = run("x"); check("bad arguments", r.returncode == 125, r)
    r = run("5", "/bin/sh", "-c", "exec <&-; sleep .2; echo done", input=b"x" * 3000000); check("it does not read its input", r.stdout == b"done\n" and r.returncode == 0, r)
    r = run("5", "/bin/ls", "-l", "/proc/self/fd"); check("the program gets nothing else that is open", r.stdout.count(b"\n") <= 5, r)
    r = run("5", "/bin/grep", "Sig[BI]", "/proc/self/status"); check("nor changed signals", all(int(l.split()[1], 16) == 0 for l in r.stdout.splitlines()), r)

def names():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.bind(("127.0.0.1", PORT)); seen = []; false = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    def rec(ip, name=b"\xc0\x0c", kind=1): return name + struct.pack(">HHIH", kind, 1, 60, len(ip)) + ip
    def serve():
        rnd = random.Random(1)
        while True:
            q, a = s.recvfrom(9999); host = []; i = 12
            while q[i]: host.append(q[i + 1:i + 1 + q[i]].decode()); i += 1 + q[i]
            host = ".".join(host); question = q[12:i + 5]; kind = question[-3]; seen.append(((host, kind), q[:2], a))
            def answer(rs, code=0, number=q[:2], question=question, n=None): return number + struct.pack(">HHHHH", 0x8180 | code, 1, len(rs) if n is None else n, 0, 0) + question + b"".join(rs)
            six = socket.inet_pton(socket.AF_INET6, "2001:db8::1")
            if kind == 28 and host in ("both.test", "six.test"): s.sendto(answer([rec(b"\x05cname\x00", kind=5), rec(six, kind=28), rec(b"\x01\x02\x03\x04"), rec(b"1234", kind=28), rec(b"\xff" * 16, kind=28)]), a)
            elif host == "both.test": s.sendto(answer([rec(b"\x01\x02\x03\x04"), rec(six, kind=28)]), a)
            elif host == "six.test": s.sendto(answer([]), a)
            elif kind == 28 and host not in ("none.test", "junk.test", "silent.test", "ill.test"): s.sendto(answer([]), a)
            elif host == "two.test": s.sendto(answer([rec(b"\x01\x02\x03\x04"), rec(b"\x05cname\x00", kind=5), rec(bytes([10, 0, 0, 255]))]), a)
            elif host in ("long.test", "cut.test"): s.sendto(q[:2] + struct.pack(">HHHHH", 0x8380, 1, 1, 0, 0) + question + rec(b"\x05\x05\x05\x05"), a)  # too long for UDP
            elif host == "ill.test": s.sendto(answer([], 2), a)
            elif host == "none.test": s.sendto(answer([], 3), a)
            elif host == "empty.test": s.sendto(answer([]), a)
            elif host == "lost.test":
                if sum(h == (host, 1) for h, *_ in seen) == 2: s.sendto(answer([rec(b"\x07\x07\x07\x07")]), a)
            elif host == "false.test":  # all but the last are false
                s.sendto(answer([rec(b"\x06\x06\x06\x06")], number=bytes([q[0] ^ 1, q[1]])), a); false.sendto(answer([rec(b"\x06\x06\x06\x06")]), a)
                s.sendto(answer([rec(b"\x06\x06\x06\x06")], question=question.replace(b"false", b"FALSE")), a); s.sendto(q, a); s.sendto(b"", a); s.sendto(b"x", a)
                s.sendto(answer([rec(b"\x08\x08\x08\x08")]), a)
            elif host == "junk.test":
                for _ in range(300): r = bytearray(answer([rec(b"\x09\x09\x09\x09")] * 3, n=rnd.choice([3, 65535]))); r[rnd.randrange(len(question) + 12, len(r))] = rnd.randrange(256); s.sendto(bytes(r[:rnd.randrange(12 + len(question), len(r) + 1)]), a)
    def long():
        # The rest over TCP, in two pieces. For cut.test nothing comes.
        t = socket.socket(); t.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1); t.bind(("127.0.0.1", PORT)); t.listen()
        while True:
            c, _ = t.accept(); q = c.recv(999)
            if b"\x04long" in q:
                b = q[2:4] + struct.pack(">HHHHH", 0x8180, 1, 60, 0, 0) + q[14:] + b"".join(rec(bytes([5, 5, 5, i])) for i in range(60)); b = struct.pack(">H", len(b)) + b
                c.sendall(b[:1]); time.sleep(.05); c.sendall(b[1:])
            c.close()
    threading.Thread(target=long, daemon=True).start()
    threading.Thread(target=serve, daemon=True).start(); env = build.names(f"127.0.0.1:{PORT}")
    r = run("two.test", "none.test", "empty.test", env=env); check("answers", r.stdout == b"two.test 1.2.3.4\ntwo.test 10.0.0.255\n" and r.stderr == b"none.test: there is no such name\nempty.test: it has no address\n" and r.returncode == 1, r)
    r = run("both.test", "six.test", env=env); check("IPv6 too", r.stdout == b"both.test 1.2.3.4\nboth.test 2001:db8::1\nboth.test ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff\nsix.test 2001:db8::1\nsix.test ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff\n" and r.returncode == 0, r)
    with socket.socket(socket.AF_INET6, socket.SOCK_DGRAM) as s6:
        s6.bind(("::1", PORT))
        def one(): q, a = s6.recvfrom(9999); s6.sendto(q[:2] + b"\x81\x80\0\1\0\1\0\0\0\0" + q[12:] + rec(b"\x05\x05\x05\x05"), a)
        threading.Thread(target=one, daemon=True).start(); r = run("x.test", env=build.names(f"[::1]:{PORT}")); check("a DNS server with IPv6", r.stdout == b"x.test 5.5.5.5\n", r)
    r = run("lost.test", env=env); check("a message was lost", r.stdout == b"lost.test 7.7.7.7\n" and r.returncode == 0, r)
    r = run("false.test", env=env); check("false answers do not count", r.stdout == b"false.test 8.8.8.8\n", r)
    r = run("junk.test", env=env); check("junk does no harm", r.returncode in (0, 1) and all(l.count(b".") == 4 or l.count(b":") >= 2 for l in r.stdout.splitlines()), r)
    b = time.time(); r = run("silent.test", env=env); check("no answer", r.stderr == b"silent.test: no answer\n" and 5.8 < time.time() - b < 8, (r, time.time() - b))
    for bad in ("x" * 64 + ".test", ".", ""): check(f"no name {bad[:5]!r}", run(bad, env=env).returncode == 1)
    check("other numbers and ports", len({n for _, n, _ in seen}) == len({h for h, *_ in seen}) and len({a for *_, a in seen}) > 5, seen)
    r = run("long.test", env=env); check("too long for UDP, so over TCP", r.stdout.split() == b" ".join(b"long.test 5.5.5.%d" % i for i in range(60)).split(), r)
    r = run("cut.test", env=env); check("no TCP: what is there", r.stdout == b"cut.test 5.5.5.5\n", r)
    n = len(seen); r = run("ill.test", env=env); check("a server with a problem", r.returncode == 1 and b"problem 2" in r.stderr, r)
    n = len(seen); r = run("localhost", "10.1.2.3", "::1", env=env); check("nobody is asked for these", len(seen) == n and b"localhost 127.0.0.1\n" in r.stdout and b"10.1.2.3 10.1.2.3\n::1 ::1\n" in r.stdout, r)

def watch():
    log = open(f"{t.name}.log", "wb+")
    p = subprocess.Popen([exe, "/bin/sh", "-c", "ls; sleep .2; echo end"], cwd=d, stdout=log, stderr=log, stdin=subprocess.DEVNULL)
    def text(): return open(log.name).read()
    def ran(n): return until(lambda: f"-- run {n}" in text() and text().split(f"-- run {n}")[1].count("end\n") == 1)
    try:
        check("at the start", ran(1), text()); time.sleep(.2)
        for i in range(20): file(f"f{i}", b"x"); time.sleep(.01)
        check("many changes, one run", ran(2) and '"f0"' in text() and '"f19"' in text(), text()); time.sleep(.3); check("only one", "-- run 3" not in text(), text())
        file("g"); until(lambda: "-- run 3" in text()); time.sleep(.05); file("h"); check("a change while it runs", ran(4) and '-- run 4: "h"' in text(), text())
        os.rename(f"{d}/g", f"{d}/i"); check("a new name", ran(5) and '"g" "i"' in text(), text()); os.remove(f"{d}/i"); check("gone", ran(6), text())
        s = subprocess.run(["ps", "--ppid", str(p.pid), "-o", "stat="], capture_output=True, text=True).stdout; check("no child is left", s == "", s)
        def burst(k):
            for i in range(6000): open(f"{d}/{k}_{i}_{'x' * 200}", "w").close()
        ts = [threading.Thread(target=burst, args=(k,)) for k in range(3)]; os.kill(p.pid, signal.SIGSTOP); [x.start() for x in ts]; [x.join() for x in ts]; os.kill(p.pid, signal.SIGCONT)
        check("more changes than Linux keeps", ran(7), text()[-300:])
    finally: p.kill(); p.wait(); os.remove(log.name)
    r = run("/missing"); check("missing", r.returncode == 1 and b"no such" in r.stderr, r)

def status():
    env = {"OWNER": str(os.getuid())}
    def start(**k): p = subprocess.Popen([exe], cwd=d, stderr=subprocess.PIPE, env=k.get("env", env)); until(lambda: ask() is not None); return p
    def ask():
        s = socket.socket(socket.AF_UNIX); s.settimeout(5)
        try: s.connect(f"{d}/.status")
        except OSError: return None
        try:
            out = b""
            while x := s.recv(9999): out += x
            return out.decode()
        except OSError: return ""
    p = start()
    try:
        a = ask(); check("an answer", a.startswith(f"for user {os.getuid()}, answer 2\nmemory ") and "disk " in a, a)
        real = os.statvfs(d); check("the disk", f" of {real.f_blocks * real.f_frsize // 1048576} MB" in a, a)
        s = open(f"/proc/{p.pid}/status").read(); check("name", "Name:\ttsunagi-status\n" in s, s[:99])
        s = [open(f"/proc/{p.pid}/task/{x}/status").read() for x in os.listdir(f"/proc/{p.pid}/task")]; check("no new privileges, in every thread", all("NoNewPrivs:\t1" in x for x in s), s)
        r = run(env=env); check("a second one gives up", r.returncode == 1 and b"there is one already" in r.stderr, r); check("and the first goes on", ask(), "")
        for _ in range(300): ask()
        got = []; ts = [threading.Thread(target=lambda: got.append(ask())) for _ in range(200)]; [x.start() for x in ts]; [x.join() for x in ts]; check("200 at once", all(got) and len(got) == 200, got[:3])
        try: n = len(os.listdir(f"/proc/{p.pid}/fd")); check("nobody can look into it", os.getuid() == 0, n)
        except PermissionError: check("nobody can look into it", True)
    finally: p.kill(); p.wait()
    if shutil.which("strace"):  # Linux before 7.0 can confine one thread only (7 of landlock): that is not enough
        q = subprocess.run(["strace", "-f", "-qq", "-o", "/dev/null", "-e", "trace=landlock_create_ruleset", "-e", "inject=landlock_create_ruleset:retval=7:when=1", exe], cwd=tempfile.mkdtemp(dir=d), env=env, capture_output=True, text=True, timeout=20); check("an older Linux", q.returncode == 1 and "cannot confine" in q.stderr, q)
    check("the file is still there", os.path.exists(f"{d}/.status")); p = start(); check("a new one takes its place", bool(ask())); p.kill(); p.wait()
    p = start(env={"OWNER": str(os.getuid() + 1)}); check("not for others", os.getuid() == 0 or ask() == "", ask()); p.kill(); p.wait()

def meter():
    def start():
        pid, fd = pty.fork()
        if pid == 0: os.chdir(d); os.execv(exe, [exe])
        fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0)); return pid, fd
    def read(fd, seconds, stop=b""):
        out = b""; end = time.time() + seconds
        while time.time() < end and not (stop and stop in out):
            if select.select([fd], [], [], .05)[0]:
                try: out += os.read(fd, 65536)
                except OSError: break
        return out
    for how in ("q", signal.SIGTERM, signal.SIGINT, signal.SIGHUP, "ctrl-c"):
        pid, fd = start(); before = termios.tcgetattr(fd); out = read(fd, 3, b"load"); during = termios.tcgetattr(fd)
        check(f"{how}: a picture", b"memory" in out and b"load" in out, out); check("keys come at once", not during[3] & (termios.ICANON | termios.ECHO), during[3])
        if how == "q": os.write(fd, b"abc"); read(fd, .1); fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack("HHHH", 3, 20, 0, 0)); read(fd, 1.2); last = read(fd, 1.2, b"\x1b[J"); check("a small window", last.count(b"\r\n") == 3, last); os.write(fd, b"q")
        elif how == "ctrl-c": os.write(fd, b"\x03")
        else: os.kill(pid, how)
        after = until(lambda: termios.tcgetattr(fd)[:4] == before[:4]); check("the terminal is as before", after, (before, termios.tcgetattr(fd)))
        _, s = os.waitpid(pid, 0); os.close(fd); check("its end", s == 0 if how == "q" else os.WIFSIGNALED(s), s)
    r = subprocess.run(["setsid", "-w", exe], capture_output=True, stdin=subprocess.DEVNULL, timeout=5); check("no terminal", r.returncode == 1 and b"no terminal" in r.stderr, r)

def mirror():
    def tree(top):
        out = {}
        for p, ds, fs in os.walk(os.fsencode(top)):
            for f in ds:
                if not os.path.islink(os.path.join(p, f)): out[os.path.relpath(os.path.join(p, f), os.fsencode(top))] = None
            for f in fs:
                f = os.path.join(p, f)
                if os.path.isfile(f) and not os.path.islink(f): out[os.path.relpath(f, os.fsencode(top))] = (open(f, "rb").read(), os.stat(f).st_mode & 0o7777)
        return out
    a, b = f"{d}/a", f"{d}/b"; r = random.Random(1)
    for i, n in enumerate([0, 1, 65535, 65536, 65537, 3000000]): file(f"a/s{i}", r.randbytes(n))
    file("a/.git/x/y", b"1"); file("a/run", b"#!/bin/sh"); os.chmod(f"{a}/run", 0o755); file("a/secret", b"s"); os.chmod(f"{a}/secret", 0o400); open(os.fsencode(a) + b"/\xff\n", "wb").write(b"odd"); os.symlink("/etc", f"{a}/link"); os.mkfifo(f"{a}/pipe")
    x = run(a, b, cwd="/"); check("a copy", x.returncode == 0 and tree(a) == tree(b) and b"10 copied, 0 as before, 2 links" in x.stdout, x)
    x = run("a/", "b//"); check("nothing to do", b"0 copied, 10 as before" in x.stdout, x)
    file("a/s1", b"another"); os.remove(f"{b}/s2"); os.utime(f"{a}/s0", (4e9, 4e9)); file("b/more", b"stays"); x = run("a", "b"); check("only what has changed", b"3 copied, 7 as before" in x.stdout and open(f"{b}/s1").read() == "another" and os.path.exists(f"{b}/more"), x)
    os.remove(f"{b}/more"); os.remove(f"{a}/s0"); os.remove(f"{b}/s0")
    x = run("a", "a/in"); check("not into itself", x.returncode == 2 and not os.path.exists(f"{a}/in"), x); os.symlink("a", f"{d}/way")
    for _ in range(2): x = run("a", "way/in"); check("also not without end behind a link", x.returncode == 0, x)
    import shutil; shutil.rmtree(f"{a}/in")
    x = run("missing", "c"); check("no source", x.returncode == 1 and b"it is gone" in x.stderr and not os.path.exists(f"{d}/c"), x); x = run("a"); check("bad arguments", x.returncode == 2, x)
    # What stands in the way.
    shutil.rmtree(b); os.makedirs(f"{b}/run"); file("b/s5", b"old"); os.symlink(f"{d}/victim", f"{b}/secret"); file("victim", b"mine"); os.mkdir(f"{b}/.git", 0o500); os.symlink(f"{d}/victim", f"{b}/.mirror-new")
    x = run("a", "b"); check("a directory in the way, a closed one, and links", x.returncode == 1 and b"run: " in x.stderr and (os.getuid() == 0 or b".git/x: " in x.stderr) and open(f"{d}/victim").read() == "mine" and not os.path.islink(f"{b}/secret"), x)
    os.chmod(f"{b}/.git", 0o700); check("nothing else is left", not os.path.lexists(f"{b}/.mirror-new"))
    # Whoever reads sees all of the old one or of the new one, also if it is killed.
    shutil.rmtree(a); shutil.rmtree(b); old, new = b"o" * 8000000, b"n" * 7000000; file("b/big", old); file("a/big", new); os.utime(f"{b}/big", (1, 1)); seen = set(); end = False
    def look():
        while not end: x = open(f"{b}/big", "rb").read(); seen.add((len(x), x[:1], len(set(x[::4096]))))
    t1 = threading.Thread(target=look); t1.start(); killed = 0
    for i in range(30):
        p = subprocess.Popen([exe, "a", "b"], cwd=d, stdout=subprocess.DEVNULL); time.sleep(.0008 + i * .0003); killed += p.poll() is None; p.kill(); p.wait()
        if open(f"{b}/big", "rb").read(1) == b"n": file("a/tmp", old); os.rename(f"{a}/tmp", f"{b}/big"); os.utime(f"{b}/big", (1, 1))
    x = run("a", "b"); end = True; t1.join()
    check("killed at any moment", seen <= {(len(old), b"o", 1), (len(new), b"n", 1)} and killed > 5 and x.returncode == 0 and tree(a) == tree(b), (seen, killed, x)); print(f"     killed {killed} times")
    for i in range(3000): file(f"a/{i % 50}/{i}", b"12345")
    s = time.time(); x = run("a", "b"); check("3000 files", b"3000 copied" in x.stdout and tree(a) == tree(b), x); print(f"     {time.time() - s:.2f} s")

try: globals()[which]()
finally: t.cleanup()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
