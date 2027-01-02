#!/usr/bin/env python3
"""rest.py PORT: a task that waits has no thread. Three of four threads calculate, and nobody who waits for a connection, a time, a letter or a cell is late."""
import build, os, select, socket, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); failed = 0; EACH = 12
PROGRAM = '''/-- Takes about `n` tenths of a second. -/
def spin (n : Nat) : Nat := n.fold (init := 1) fun _ _ a => (30000000 : Nat).fold (init := a) fun i _ a => (a * 31 + i) % 1000003
/-- Goes as deep as `n`, and so needs some 100 bytes of the stack for each. -/
def deep : Nat → List Nat → Nat | 0, _ => 0 | n + 1, l => match l with | [] => 1 + deep n [n] | x :: _ => (x + deep n []) % 1000003
tsu threads 4
tsu queue letters of nat most 5
tsu queue clients of connection most 200
tsu cell news : nat := 0
tsu update more -> ok of news := ok (news + 1)
tsu updateWhen heard (seen : nat) -> ok (n : nat) reads news := if news > seen then ok news else wait
tsu function zero -> ok (n : nat) := ok 0
tsu function kind (data : bytes) -> echo | deep | slowly | round | ticks | letters | cell | hog | tell | other := match ((String.fromUTF8? data).getD "").trimAscii.toString with
  | "echo" => echo | "round" => round | "slowly" => slowly | "deep" => deep | "ticks" => ticks | "letters" => letters | "cell" => cell | "hog" => hog | "tell" => tell | _ => other
tsu function heavy (tenths : nat) -> ok (n : nat) := ok (spin tenths)
tsu function line (n : nat) -> ok (data : bytes) := ok s!"{n % 10}\\n".toUTF8
/-- With `data`, or Lean would calculate it before `main` begins, with another stack. -/
tsu function deepDown (data : bytes) -> ok (data : bytes) := ok s!"{deep (2000000 + data.size) []}".toUTF8
tsu part hog -> never
  heavy tenths=10
  finish
/-- Says what it gets. -/
tsu part echo (conn : connection) -> never
  repeat
    net.receiveSome seconds=30
      | eof => net.close; finish
      | failed => close it=conn; finish
    net.sendAll seconds=5
      | failed => close it=conn; finish
tsu part ticks (conn : connection) -> never
  zero
  repeat
    afterMilliseconds milliseconds=50
    sleepUntil
    line
    net.sendAll seconds=5
      | failed => close it=conn; finish
/-- Gives everything back, for ever. -/
tsu part back (inbox : letters, to : letters.to) -> never
  repeat
    letters.receive
    letters.send
      | ok | full | gone => continue
tsu function step (n : nat) -> more (n : nat) | enough := if n < 40 then more (n + 1) else enough
/-- 40 pairs, each with one letter, so there is always somebody who could go on. -/
tsu part round -> never
  zero
  repeat
    step
      | enough => finish
    letters.open inbox=one to=first
    letters.open inbox=two to=second
    letters.send to=first data=n
      | ok | full | gone => back.spawn inbox=one to=second; back.spawn inbox=two to=first
/-- Nobody writes to it. -/
tsu part lonely (conn : connection) -> never
  letters.open
  zero
  repeat
    afterMilliseconds milliseconds=50
    letters.receiveBy
      | got | late => line
    net.sendAll seconds=5
      | failed => close it=conn; letters.close; finish
/-- Says what it gets, and each change of the cell. -/
tsu part cell (conn : connection) -> never
  zero n=seen
  repeat
    heard.orRead n=seen
      | err => close it=conn; finish
      | ok => line n=seen; net.sendAll seconds=5
          | failed => close it=conn; finish
          | done => continue
      | ready => net.receiveSome seconds=5
          | eof => net.close; finish
          | failed => close it=conn; finish
          | got => net.sendAll seconds=5
              | failed => close it=conn; finish
              | done => continue
tsu part client (conn : connection) -> never
  net.receiveSome seconds=30
    | eof => net.close; finish
    | failed => close it=conn; finish
  kind
    | echo => echo
    | ticks => ticks
    | round => net.close; round
    | letters => lonely
    | cell => cell
    | hog => hog.spawn; hog.spawn; hog.spawn; net.close; finish
    | tell => more; net.close; finish
    | deep => deepDown; net.sendAll seconds=5
        | failed => close it=conn; finish
        | done => net.close; finish
    | slowly => net.close; more; hog
    | other => net.close; finish
/-- The listener too is in whichever thread has time. -/
tsu part door (socket : listener) -> never
  repeat
    after seconds=60
    waitRead conn=socket
      | timeout | err => close it=socket; finish
    accept
      | again => continue
      | err => close it=socket; finish
    client.spawn
tsu main
  net.listenOn port=PORT
    | failed => exit status=3
  door.spawn
  after seconds=60
  sleepUntil
  exit status=0
'''
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:3000])
def client(what):
    c = socket.create_connection(("127.0.0.1", PORT), 5); c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1); c.sendall(what); return c
def last(c):
    """What is there now."""
    c.setblocking(False); got = b""
    try:
        while (b := c.recv(65536)): got += b
    except BlockingIOError: pass
    c.setblocking(True); return got
def answers(cs, what=b"x"):
    """How long the slowest of them takes."""
    begun = time.monotonic(); waits = set(cs); [c.sendall(what) for c in cs]
    while waits and time.monotonic() < begun + 5:
        for c in select.select(list(waits), [], [], 1)[0]: c.recv(100); waits.discard(c)
    return time.monotonic() - begun
def told(cs, how=b"tell"):
    """How long it takes until the last of them has heard that the cell has changed."""
    client(how); begun = time.monotonic(); waits = set(cs)
    while waits and time.monotonic() < begun + 5:
        for c in select.select(list(waits), [], [], 1)[0]: c.recv(100); waits.discard(c)
    return time.monotonic() - begun
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "rest", PROGRAM.replace("PORT", str(PORT))); check("builds", ok, out)
    if not ok: sys.exit(1)
    p = subprocess.Popen([f"{d}/rest"])
    try:
        build.listens(PORT, p)
        def open_(): return len(os.listdir(f"/proc/{p.pid}/fd"))
        c = client(b"deep"); got = c.recv(99); c.close(); check("the stack is as large as that of `main`", got.isdigit(), (got, p.poll()))
        before = open_()
        echo, ticks, letters, cell = ([client(k) for _ in range(EACH)] for k in (b"echo", b"ticks", b"letters", b"cell"))
        time.sleep(.3)
        # Before the threads calculate, each of these has waited in many of them.
        for _ in range(20): answers(echo); answers(cell)
        def spent(): return sum(map(int, open(f"/proc/{p.pid}/stat").read().rsplit(")", 1)[1].split()[11:13])) / os.sysconf("SC_CLK_TCK")
        def each(): return {t: sum(map(int, open(f"/proc/{p.pid}/task/{t}/stat").read().rsplit(")", 1)[1].split()[11:13])) / os.sysconf("SC_CLK_TCK") for t in os.listdir(f"/proc/{p.pid}/task")}
        def busy(was): return sum(t - was.get(k, 0) > .15 for k, t in each().items())
        def calm():
            """Until nobody calculates any more. How long that takes depends on the core."""
            end = time.monotonic() + 8
            while time.monotonic() < end:
                used = spent(); time.sleep(.2)
                if spent() - used < .05: return
        for turn in range(2):
            [last(c) for c in ticks + letters]; used = each()
            client(b"hog"); begun = time.monotonic(); time.sleep(.05); slow = {"echo": 0, "cell": 0, "tell": 0}; gaps = {c: [time.monotonic()] for c in ticks + letters}
            while time.monotonic() < begun + .7:
                slow["echo"] = max(slow["echo"], answers(echo)); slow["cell"] = max(slow["cell"], answers(cell))
                slow["tell"] = max(slow["tell"], told(cell))
                for c in gaps:
                    if last(c): gaps[c].append(time.monotonic())
            took = time.monotonic() - begun
            for c in gaps: gaps[c].append(time.monotonic())
            slow["ticks"], slow["letters"] = (max(b - a for c in k for a, b in zip(gaps[c], gaps[c][1:])) for k in (ticks, letters))
            # Three threads were busy all the time, or this would show nothing.
            n = busy(used); check("three threads calculate", n == 3 and took < 1.2, (n, took))
            for k, t in slow.items(): check(f"{k} while three threads calculate", t < .3, t)
            calm()
        # Times are neither early nor left out: 20 in a second, or some less. On a busy computer the second is longer.
        [last(c) for c in ticks + letters]; begun = time.monotonic(); used = spent(); time.sleep(1); used = spent() - used; n = [len(last(c)) // 2 for c in ticks + letters]; most = int((time.monotonic() - begun) * 20) + 1
        check("the right number of times", all(14 <= k <= most for k in n), (n, most))
        check("who waits for times uses little", used < .3, used)
        for c in ticks + letters: c.close()
        time.sleep(.2)
        # Nobody else wakes the threads now.
        t = []
        for _ in range(10): t += [told(cell), answers(echo)]; time.sleep(.02)
        check("a cell and connections while all sleep", max(t) < .3, t)
        for _ in range(3): used = each(); client(b"hog"); time.sleep(.7); n = busy(used); check("three threads wake for three jobs", n == 3, n); calm()
        # Who has changed the cell does something else then, and does not wake the others by resting.
        t = told(cell, b"slowly"); check("who changes a cell wakes others at once", t < .3, t); calm()
        for c in cell: c.close()
        end = time.monotonic() + 3
        while open_() > before + EACH and time.monotonic() < end: time.sleep(.05)
        check("all is closed", open_() <= before + EACH, (before, open_()))
        used = spent(); time.sleep(1); check("who rests uses no time", spent() - used < .1, spent() - used)
        # There is always a job now, and epoll is asked all the same.
        client(b"round"); time.sleep(.2); used = spent(); t = max(answers(echo) for _ in range(30)); check("echo while the threads never rest", t < .3, t)
        end = time.monotonic() + 8
        # On a busy computer that takes longer. If they did rest, it would never be a second.
        while spent() - used <= 1 and time.monotonic() < end: time.sleep(.05)
        check("the threads never rest", spent() - used > 1, spent() - used)
        check("still there", p.poll() is None, p.poll())
    finally: p.kill()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
