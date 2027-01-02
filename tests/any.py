#!/usr/bin/env python3
"""any.py PORT: what concerns the whole process does not ask for a thread of its own: signals, the terminal and the end of the program, from any task, while others come and go. PORT must be free.
And `door.stop` from another thread than who lets people in: whoever is in is served to the end."""
import build, os, pty, signal, socket, subprocess, sys, tempfile, termios, threading, time
PORT = int(sys.argv[1]); failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
PROGRAM = '''THREADS
tsu function command (arguments : texts) -> leave | signals | again | raw | rawEnds | rawStays | none :=
  match arguments with | ["leave"] => leave | ["signals"] => signals | ["again"] => again | ["raw"] => raw | ["rawEnds"] => rawEnds | ["rawStays"] => rawStays | _ => none
tsu function which (ends : Bool) -> yes | no := if ends then yes else no
tsu function yes_ -> ok (ends : Bool) := ok true
tsu function no_ -> ok (ends : Bool) := ok false
/-- Some of these, and each task goes on in another thread all the time. -/
tsu part stir -> never
  repeat
    afterMilliseconds milliseconds=1
    sleepUntil
tsu part rest -> ok
  afterMilliseconds milliseconds=300
  sleepUntil
  return ok
tsu part leave -> never
  rest
  exit status=7
tsu part hears -> never
  rest
  openSignals
    | err => exit status=1
  nameProcess name="heard"
  repeat
    after seconds=60
    waitRead conn=signals
      | timeout | err => close it=signals; exit status=2
    nextSignal
      | again => continue
      | err => close it=signals; exit status=3
      | reload => print text="reload\\n"; continue
      | stop => close it=signals; exit status=5
/-- After that a signal ends the program again. -/
tsu part again -> never
  openSignals
    | err => exit status=1
  rest
  close it=signals
  print text="closed\\n"
  finish
tsu part raw (ends : Bool) -> never
  openTerminal
    | err => exit status=1
  rest
  rawOn
    | err => close it=terminal; exit status=2
  print text="raw\\n"
  rest
  which
    | yes => rawOff; close it=terminal; exit status=0
    | no =>
      rawOff
      close it=terminal
      print text="as before\\n"
      finish
tsu main
  arguments
    | err => exit status=9
  stir.spawn; stir.spawn; stir.spawn; stir.spawn; stir.spawn; stir.spawn
  command
    | none => exit status=9
    | leave => leave.spawn
    | signals => hears.spawn
    | again => again.spawn
    | raw => no_; raw.spawn
    | rawEnds => yes_; raw.spawn
    -- `main` is over first, while another task has the terminal.
    | rawStays =>
      yes_
      raw.spawn
      afterMilliseconds milliseconds=450
      sleepUntil
      exit status=4
  after seconds=60
  sleepUntil
  exit status=8
'''
# A terminal gives one line at a time, however much is asked for. So there may be more when less has come.
LINES = '''tsu main
  openInput
    | err => exit status=1
  repeat
    after seconds=1
    waitRead conn=input
      | timeout => close it=input; exit status=7
      | err => close it=input; exit status=8
    receive conn=input most=4096
      | again => continue
      | eof => close it=input; exit status=0
      | err => close it=input; exit status=9
    write
      | err => close it=input; exit status=6
'''
# Each guest counts when it is in, and when it has said all. So who was let in and not served is seen at the end.
DOOR = '''tsu cell in_ : nat := 0
tsu cell out_ : nat := 0
tsu update come -> ok of in_ := ok (in_ + 1)
tsu update go -> ok of out_ := ok (out_ + 1)
tsu function both -> ok (text : text) reads in_, out_ := ok s!"{in_} {out_}\\n"
tsu function hello -> ok (data : bytes) := ok "hello".toUTF8
tsu part guest (conn : connection, seat : door.seat) -> done
  come
  afterMilliseconds milliseconds=20
  sleepUntil
  hello
  net.sendAll seconds=5
    | failed => close it=conn; go; door.leave; return done
  close it=conn
  go
  door.leave
  return done
tsu part stopper -> never
  http.untilStopped
    | failed => exit status=9
  http.drain seconds=5
    | late => exit status=3
  both
  print
  exit status=0
tsu main
  net.listenOn port=PORT
    | failed => exit status=1
  stopper.spawn
  repeat
    door.next most=100
      | over => door.rest
      | failed => exit status=7
    guest.spawn
'''.replace("PORT", str(PORT))
with tempfile.TemporaryDirectory() as d:
    made = {}
    def make(name, text, *head): made[name] = build.build(d, name, text, *head)
    l = [threading.Thread(target=make, args=a) for a in (("four", PROGRAM.replace("THREADS", "tsu threads 4")), ("one", PROGRAM.replace("THREADS", "tsu threads 1")), ("lines", LINES),
        ("door", DOOR, "module\npublic import Tsunagi public import TsunagiHttp\npublic section\nopen Tsunagi\n"))]; [t.start() for t in l]; [t.join() for t in l]
    for name, (ok, out) in sorted(made.items()): check(f"builds: {name}", ok and "warning" not in out, out[-3000:])
    if failed: sys.exit(1)
    def start(name, mode, **more): return subprocess.Popen([f"{d}/{name}", mode], stderr=subprocess.PIPE, text=True, **more)
    for name in ("four", "one"):
        p = start(name, "leave"); check(f"a spawned task ends the program: {name}", p.wait(5) == 7, p.returncode)
        p = start(name, "signals"); time.sleep(.8); n = len(os.listdir(f"/proc/{p.pid}/task")); called = open(f"/proc/{p.pid}/comm").read().strip()
        check(f"it has its threads and its name: {name}", (n, called) == ((5 if name == "four" else 1 if build.BOOST else 2), "heard"), (n, called))
        for _ in range(3): p.send_signal(signal.SIGHUP); time.sleep(.1)
        p.send_signal(signal.SIGTERM); out = p.communicate(timeout=5)[1]; check(f"a spawned task hears the signals: {name}", (p.returncode, out) == (5, "reload\n" * 3), (p.returncode, out))
        p = start(name, "again"); time.sleep(.8); alive = p.poll() is None; p.send_signal(signal.SIGTERM); out = p.communicate(timeout=5)[1]; check(f"and after it is closed they end the program: {name}", alive and (p.returncode, out) == (-15, "closed\n"), (alive, p.returncode, out))
        for mode, status, says in (("raw", None, "raw\nas before\n"), ("rawEnds", 0, "raw\n"), ("rawStays", 4, "raw\n"), ("rawKilled", -15, "raw\n")):
            master, slave = pty.openpty(); flags = lambda: termios.tcgetattr(slave)[3] & (termios.ICANON | termios.ECHO); before = flags()
            p = subprocess.Popen([f"{d}/{name}", "raw" if mode == "rawKilled" else mode], stdin=slave, stdout=slave, stderr=subprocess.PIPE, text=True, start_new_session=True,
                preexec_fn=lambda: __import__("fcntl").ioctl(0, termios.TIOCSCTTY, 0))
            time.sleep(.4); during = flags()
            if mode == "rawKilled": p.send_signal(signal.SIGTERM)
            if mode == "raw": time.sleep(.5); alive = p.poll() is None; after = flags(); p.kill(); out = p.communicate()[1]; got = None if alive else p.returncode
            else: out = p.communicate(timeout=5)[1]; got = p.returncode; after = flags()
            check(f"a spawned task has the terminal, {mode}: {name}", before and not during and after == before and (got, out) == (status, says), (before, during, after, got, out)); os.close(master); os.close(slave)
    master, slave = pty.openpty(); p = subprocess.Popen([d + "/lines"], stdin=slave, stdout=subprocess.PIPE); time.sleep(.3)
    # It stands still, so that all three are there at once.
    os.kill(p.pid, signal.SIGSTOP); os.waitpid(p.pid, os.WUNTRACED); os.write(master, b"one\ntwo\nthree\n"); os.kill(p.pid, signal.SIGCONT)
    out = p.communicate(timeout=10)[0]; check("lines that were typed together all come", (out, p.returncode) == (b"one\ntwo\nthree\n", 7), (out, p.returncode)); os.close(master); os.close(slave)
    most = 0; bad = []
    for turn in range(12):
        p = subprocess.Popen([f"{d}/door"], stderr=subprocess.PIPE, text=True); build.listens(PORT, p); over = False; heard = [0] * 6; left = [0] * 6
        def come(i):
            while not over:
                try:
                    # Whom nobody has let in yet, Linux resets when the port is closed. So an end without a word is somebody who was in.
                    with socket.create_connection(("127.0.0.1", PORT), 2) as s: got = s.recv(99); heard[i] += got == b"hello"; left[i] += got == b""
                except OSError: pass
        l = [threading.Thread(target=come, args=(i,)) for i in range(6)]; [t.start() for t in l]; time.sleep(.15 + .003 * turn)
        p.send_signal(signal.SIGTERM); out = p.communicate(timeout=10)[1]; over = True; [t.join() for t in l]
        came, went = map(int, (out or "-1 -2").split()); most = max(most, came)
        # Who looked whether somebody listens had nobody to read for.
        if p.returncode or came != went or not came - 1 <= sum(heard) <= came or any(left): bad.append((p.returncode, out, heard, left))
    check("at the end whoever came in has been served", not bad and most > 20, (bad, most))
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
