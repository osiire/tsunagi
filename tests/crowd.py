#!/usr/bin/env python3
"""crowd.py PORT: many who connect at once are taken many at a time, and neither they nor those who are there already wait for all of the others."""
import build, os, re, select, signal, socket, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); MOST = 100; failed = 0
# Each answer is a number, one more than the last. So the order can be seen, and the time does not count.
PROGRAM = '''tsu cell count : nat := 0
tsu function next (request : http.Request) -> ok (answer : http.Answer) writes count := ok (.text s!"<{count + 1}>") (count + 1)
tsu main
  net.listenOn port=%d
    | failed => exit status=1
  http.limitIdle most=1000
  serve most=%d
    | err => close it=socket; exit status=1
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => finish
    next
    http.reply seconds=10
      | over => finish
''' % (PORT, MOST)
ASK = b"GET / HTTP/1.1\r\nHost: x\r\n\r\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
def connect():
    for _ in range(100):
        try: return socket.create_connection(("127.0.0.1", PORT), 10)
        except ConnectionRefusedError: time.sleep(.05)
def numbers(s, n):
    b = b""
    while b.count(b">") < n:
        q = s.recv(65536)
        if not q: break
        b += q
    return [int(x) for x in re.findall(rb"<(\d+)>", b)]
def answered(l):
    """The numbers of those who have an answer, and who has none half a second after the last one."""
    got, none = [], list(l)
    while ready := select.select(none, [], [], .5 if len(got) >= MOST - 1 else 10)[0]:
        for s in ready: got += numbers(s, 1); none.remove(s)
    return got, none
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "p", PROGRAM); check("builds", ok, out[out.find("error"):])
    if not ok: sys.exit(1)
    p = subprocess.Popen([d + "/p"], cwd=d)
    try:
        old = connect(); old.sendall(ASK); numbers(old, 1)
        # All of them ask while the server stands still. The old one asks 200 times, and has its turn once in each round.
        os.kill(p.pid, signal.SIGSTOP); os.waitpid(p.pid, os.WUNTRACED)
        old.sendall(ASK * 200); new = [connect() for _ in range(150)]; [s.sendall(ASK) for s in new]
        os.kill(p.pid, signal.SIGCONT)
        mine = numbers(old, 200); got, none = answered(new)
        between = [x for x in mine if min(got) < x < max(got)]
        check("many are taken in one round", len(between) <= 10, (len(between), mine[:20]))
        gaps = [b - a for a, b in zip(mine, mine[1:])]; check("but not all of them, so that the others have their turn", max(gaps) <= 80, max(gaps))
        check("no more than there are places", len(got) == MOST - 1 and len(none) == 51, (len(got), len(none)))
        for s in new:
            if s not in none: s.close()
        check("the others have theirs when these have gone", all(len(numbers(s, 1)) == 1 for s in none))
        check("it goes on", p.poll() is None)
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
