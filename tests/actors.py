#!/usr/bin/env python3
"""actors.py PORT [functions]: actors. Each has an inbox of its own and goes on in whichever thread has time. With `functions` the program is made by `tsu functions`."""
import atexit, build, os, socket, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); failed = 0
PROGRAM = '''abbrev Ask := Nat × To
abbrev Note := Nat × List String
/-- Takes about `n` tenths of a second. -/
def spin (n : Nat) : Nat := n.fold (init := 1) fun _ _ a => (30000000 : Nat).fold (init := a) fun i _ a => (a * 31 + i) % 1000003
tsu threads 4
tsu queue answers of nat most 5000
tsu queue asks of Ask most 50
tsu queue notes of Note most 20
tsu queue addresses of asks.to most 3

namespace lib
tsu queue inner of text most 1
tsu part twice (to : inner.to) -> ok | full | gone
  inner.send data="a"
    | full => return full
    | gone => return gone
    | ok => inner.send data="b"
        | ok => return ok
        | full => return full
        | gone => return gone
end lib
tsu use lib as other

tsu function command (arguments : texts) -> total | order | many (n : nat) | full | gone | late | past | ring (n : nat) | busy | idle (port : nat) | session (port : nat) | libs | ended | waits | back | left | brief | served (port : nat) | bad := match arguments with
  | ["total"] => total | ["order"] => order | ["many", n] => many (n.toNat?.getD 0) | ["full"] => full | ["gone"] => gone | ["late"] => late | ["past"] => past | ["ring", n] => ring (n.toNat?.getD 0)
  | ["busy"] => busy | ["idle"] => idle PORT | ["session"] => session PORT | ["libs"] => libs | ["ended"] => ended | ["waits"] => waits | ["back"] => back | ["left"] => left | ["brief"] => brief | ["served"] => served PORT | _ => bad
tsu function zero -> ok (n : nat) := ok 0
tsu function say (n : nat) -> ok (text : text) := ok s!"{n}\\n"
tsu function step (n : nat, most : nat) -> more (n : nat) | last := if n < most then more (n + 1) else last
tsu function add (total : nat, n : nat) -> ok (total : nat) := ok (total + n)
/-- Another name for it. -/
tsu function copy (to : answers.to) -> ok (first : answers.to) := ok to
tsu function move (mine : answers.to) -> ok (to : answers.to) := ok mine
tsu cell known : answers.to := default
tsu function keep (to : answers.to) -> ok writes known := ok to
tsu function kept -> ok (to : answers.to) reads known := ok known
tsu function ask (n : nat, to : answers.to) -> ok (data : Ask) := ok (n, to)
tsu function asked (data : Ask) -> ok (n : nat, to : answers.to) := ok data.1 data.2
tsu function wants (n : nat) -> sum | more := if n == 0 then sum else more
tsu function heavy (tenths : nat) -> ok (n : nat) := ok (spin tenths)
tsu function note (who : nat, n : nat) -> ok (data : Note) := ok (4 * n + who, (List.range (n % 7)).map fun i => s!"{who} {n} {i}")
tsu function begins -> ok (nexts : texts) := ok ["1", "1", "1", "1"]
/-- Whether it is the next one of its sender. -/
tsu function check (data : Note, nexts : texts) -> right (nexts : texts) | wrong :=
  let who := data.1 % 4; let n := data.1 / 4
  if nexts[who]? == some (toString n) && data.2 == (List.range (n % 7)).map (fun i => s!"{who} {n} {i}") then right (nexts.set who (toString (n + 1))) else wrong
tsu function line (n : nat) -> ok (data : bytes) := ok s!"{n}\\n".toUTF8

/-- Adds up what comes, and tells the sum to whoever sends 0. -/
tsu part counter (inbox : asks.inbox, total : nat) -> never
  repeat
    asks.receive
    asked
    wants
      | sum => answers.send data=total
          | ok | full | gone => continue
      | more => add; continue
/-- Sends 1 again and again. -/
tsu part adder (to : asks.to, reply : answers.to, most : nat) -> never
  zero
  repeat
    step
      | last => answers.send to=reply data=1
          | ok | full | gone => finish
    ask n=1 to=reply
    repeat
      asks.send
        | ok => break
        | gone => finish
        | full => afterMilliseconds milliseconds=1; sleepUntil; continue
/-- Sends the same once more until there is room. -/
tsu part noter (to : notes.to, who : nat, most : nat) -> never
  zero
  repeat
    step
      | last => finish
    note
    repeat
      notes.send
        | ok => break
        | gone => finish
        | full => afterMilliseconds milliseconds=1; sleepUntil; continue
/-- Receives from four senders. -/
tsu part reader (inbox : notes.inbox, most : nat, reply : answers.to) -> never
  begins
  zero
  repeat
    step
      | last => notes.close; answers.send to=reply data=1
          | ok | full | gone => finish
    notes.receive
    check
      | right => continue
      | wrong => notes.close; answers.send to=reply data=2
          | ok | full | gone => finish
/-- Gives everything to the next one. -/
tsu part link (inbox : answers.inbox, to : answers.to) -> never
  repeat
    answers.receive
    add total=data n=1
    answers.send
      | ok | full | gone => continue
tsu part hog (reply : answers.to) -> never
  heavy tenths=10
  answers.send to=reply data=1000000
    | ok | full | gone => finish
/-- Ends after one. -/
tsu part once (inbox : answers.inbox, reply : answers.to) -> never
  answers.receive
  answers.close
  answers.send to=reply
    | ok | full | gone => finish
/-- Gives the address of an inbox that it makes itself. -/
tsu part maker (reply : addresses.to) -> never
  asks.open
  addresses.send to=reply data=to
    | full | gone => asks.close; finish
    | ok => counter total=0
tsu part patient (inbox : answers.inbox, reply : answers.to) -> never
  repeat
    afterMilliseconds milliseconds=30
    answers.receiveBy
      | late => answers.send to=reply data=1
          | full => continue
          | ok => continue
          | gone => answers.close; finish
      | got =>
        answers.close
        add total=data n=100
        answers.send to=reply
          | ok | full | gone => finish
/-- Has a connection, and says there what it gets. -/
tsu part session (inbox : answers.inbox, conn : connection) -> never
  repeat
    answers.receive
    line n=data data=text
    net.sendAll data=text seconds=5
      | failed => close it=conn; answers.close; finish
/-- Waits for a connection that says nothing. -/
tsu part quiet (conn : connection) -> never
  after seconds=9
  waitRead
    | ready | timeout | err => close it=conn; finish

/-- So many, one behind the other. Gives the first. -/
tsu part links (to : answers.to, n : nat) -> ok (to : answers.to)
  zero n=done
  repeat
    step n=done most=n
      | last => return ok
    answers.open to=mine
    link.spawn
    move

/-! Each of these is one thing to try. They are parts, as Lean takes very long to make functions of one that has some hundred lines. -/
tsu part total -> never
  asks.open inbox=asks to=counter
  counter.spawn inbox=asks total=0
  answers.open
  adder.spawn to=counter reply=to most=2000
  adder.spawn to=counter reply=to most=2000
  adder.spawn to=counter reply=to most=2000
  zero
  repeat
    step most=3
      | last => break
    answers.receive
  zero
  ask
  asks.send to=counter
    | full | gone => answers.close; exit status=9
  answers.receive
  say n=data; print; answers.close; exit status=0
tsu part order -> never
  notes.open to=reader
  answers.open inbox=mine
  reader.spawn most=8000 reply=to
  noter.spawn to=reader who=0 most=2000
  noter.spawn to=reader who=1 most=2000
  noter.spawn to=reader who=2 most=2000
  noter.spawn to=reader who=3 most=2000
  answers.receive inbox=mine
  say n=data; print; answers.close inbox=mine; exit status=0
tsu part many (n : nat) -> never
  -- Each has an inbox of its own.
  answers.open to=me
  zero n=done
  repeat
    step n=done most=n
      | last => break
    answers.open inbox=its
    once.spawn inbox=its reply=me
    answers.send data=1
      | full | gone => answers.close; exit status=9
  zero n=done
  zero n=total
  repeat
    step n=done most=n
      | last => break
    answers.receive
    add n=data
  say n=total; print; answers.close; exit status=0
tsu part full -> never
  addresses.open
  asks.open inbox=other to=data
  addresses.send
    | full | gone => addresses.close; asks.close inbox=other; exit status=9
    | ok => addresses.send
        | full | gone => addresses.close; asks.close inbox=other; exit status=8
        | ok => addresses.send
            | full | gone => addresses.close; asks.close inbox=other; exit status=7
            | ok => addresses.send
                | ok | gone => addresses.close; asks.close inbox=other; exit status=6
                | full =>
                  addresses.receive
                  addresses.send
                    | ok => addresses.close; asks.close inbox=other; exit status=0
                    | full | gone => addresses.close; asks.close inbox=other; exit status=5
tsu part gone -> never
  answers.open
  answers.send data=1
    | full | gone => answers.close; exit status=9
  answers.close
  -- Another one may lie at the same place now. What was for the old one does not get there.
  answers.open to=new
  answers.send data=2
    | ok | full => answers.close; exit status=8
    | gone => afterMilliseconds milliseconds=20; answers.receiveBy
        | got => answers.close; exit status=7
        | late => answers.close; exit status=0
tsu part late -> never
  answers.open inbox=its to=patient
  answers.open
  patient.spawn inbox=its reply=to
  answers.receive
  answers.receive
  answers.send to=patient data=7
    | full | gone => answers.close; exit status=9
  repeat
    answers.receive
    step n=data most=2
      | more => continue
      | last => break
  say n=data; print; answers.close; exit status=0
tsu part past -> never
  -- What is there is taken, however late it is.
  answers.open
  answers.send data=5
    | full | gone => answers.close; exit status=9
  afterMilliseconds milliseconds=0; sleepUntil
  answers.receiveBy
    | late => answers.close; exit status=8
    | got => say n=data; print; answers.close; exit status=0
tsu part ring (n : nat) -> never
  answers.open to=first
  links to=first
  answers.send to=first data=0
    | full | gone => answers.close; exit status=9
  answers.receive
  say n=data; print; answers.close; exit status=0
tsu part busy -> never
  -- Those that wait are not held up by those that calculate, wherever they were before.
  answers.open
  copy
  links to=first n=40
  zero n=round
  repeat
    step n=round most=20
      | last => break
    answers.send to=first data=0
      | full | gone => answers.close; exit status=9
    answers.receive
  hog.spawn reply=to; hog.spawn reply=to; hog.spawn reply=to
  afterMilliseconds milliseconds=100; sleepUntil
  answers.send to=first data=0
    | full | gone => answers.close; exit status=8
  answers.receive
  say n=data; print; answers.close; exit status=0
tsu part idle (port : nat) -> never
  -- More that wait for a connection than there are threads.
  net.listenOn socket=listener
    | failed => exit status=1
  zero
  repeat
    step most=12
      | last => break
    after seconds=9
    waitRead conn=listener
      | timeout | err => close it=listener; exit status=7
    accept socket=listener
      | again => continue
      | err => close it=listener; exit status=6
    quiet.spawn
  close it=listener
  answers.open to=first
  links to=first n=40
  answers.send to=first data=0
    | full | gone => answers.close; exit status=9
  answers.receive
  say n=data; print; answers.close; exit status=0
tsu part talk (port : nat) -> never
  net.listenOn socket=listener
    | failed => exit status=1
  repeat
    after seconds=9
    waitRead conn=listener
      | timeout | err => close it=listener; exit status=7
    accept socket=listener
      | again => continue
      | err => close it=listener; exit status=6
    break
  close it=listener
  answers.open
  session.spawn
  zero
  repeat
    step most=200
      | last => break
    answers.send data=n
      | full | gone => exit status=5
    afterMilliseconds milliseconds=1; sleepUntil
  afterMilliseconds milliseconds=200; sleepUntil
  exit status=0
tsu part libs -> never
  lib.inner.open
  lib.twice
    | ok | gone => lib.inner.close; exit status=9
    | full =>
      lib.inner.receive
      print text=data
      lib.inner.close
      lib.twice
        | ok | full => exit status=8
        | gone =>
          other.inner.open
          other.twice
            | ok | gone => other.inner.close; exit status=7
            | full => other.inner.receive; print text=data; other.inner.close; exit status=0
tsu part ended -> never
  -- Actors that wait do not keep the program.
  asks.open
  counter.spawn total=0
  finish
-- `nameProcess` is only in the first thread, so these stay there.
tsu part sleeper -> never
  nameProcess name="here"
  repeat
    after seconds=60
    sleepUntil
tsu part short (n : nat) -> done
  nameProcess name="here"
  say
  print
  return done
-- What is left when `main` is over does not hold up the end, also if it is in the same thread.
tsu part left -> never
  sleeper.spawn
  sleeper.spawn
  afterMilliseconds milliseconds=50
  sleepUntil
  finish
-- But `main` itself does, however many have begun and ended before.
tsu part brief -> never
  short.spawn n=1
  short.spawn n=1
  short.spawn n=1
  afterMilliseconds milliseconds=300
  sleepUntil
  print text="end\\n"
  finish
-- Also who serves, and the clients, are over with `main`.
tsu part guest (conn : connection) -> done
  after seconds=60
  sleepUntil
  close it=conn
  return done
tsu part server (port : nat) -> never
  net.listenOn
    | failed => exit status=3
  -- Not with `door`, which `tsu functions` cannot make yet.
  repeat
    after seconds=60
    waitRead conn=socket
      | timeout | err => close it=socket; exit status=4
    accept
      | again => continue
      | err => close it=socket; exit status=4
    guest.spawn
tsu part served (port : nat) -> never
  server.spawn
  afterMilliseconds milliseconds=600
  sleepUntil
  finish
-- Two tasks of the first thread: what ends the program stays there.
tsu part waiter -> never
  answers.open; keep; answers.receive; say n=data; print; answers.receive; say n=data; print; answers.close; exit status=0
tsu part waits -> never
  waiter.spawn
  afterMilliseconds milliseconds=50; sleepUntil; kept; answers.send data=1
    | full | gone => exit status=9
    | ok => afterMilliseconds milliseconds=50; sleepUntil; answers.send data=2
        | full | gone => exit status=8
        | ok => afterMilliseconds milliseconds=5000; sleepUntil; exit status=7
tsu part back -> never
  addresses.open
  maker.spawn reply=to
  addresses.receive data=counter
  addresses.close
  answers.open to=me
  ask n=5 to=me
  asks.send to=counter
    | full | gone => answers.close; exit status=9
  ask n=0 to=me
  asks.send to=counter
    | full | gone => answers.close; exit status=8
  answers.receive
  say n=data; print; answers.close; exit status=0

tsu main
  arguments
    | err => exit status=1
  command
    | bad => exit status=2
    | total => total
    | order => order
    | many => many
    | full => full
    | gone => gone
    | late => late
    | past => past
    | ring => ring
    | busy => busy
    | idle => idle
    | session => talk
    | libs => libs
    | ended => ended
    | waits => waits
    | left => left
    | brief => brief
    | served => served
    | back => back
'''
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:3000])
if sys.argv[2:] == ["functions"]: build.FUNCTIONS = True
# Letters need no part that is `apart`.
ALONE = '''tsu queue words of text most 2
tsu main
  words.open
  words.send data="one\\n"
    | full | gone => words.close; exit status=9
  words.receive
  print text=data
  afterMilliseconds milliseconds=50
  words.receiveBy
    | got => words.close; exit status=8
    | late => words.close; exit status=0
'''
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "alone", ALONE); check("builds alone", ok, out)
    if ok:
        p = subprocess.run([f"{d}/alone"], capture_output=True, timeout=9); check("alone", (p.returncode, p.stderr) == (0, b"one\n"), p)
    ok, out = build.build(d, "queue", PROGRAM.replace("PORT", str(PORT))); check("builds", ok, out)
    if ok:
        # Whatever goes wrong, nobody keeps the port.
        def begin(*mode): p = subprocess.Popen([f"{d}/queue", *mode], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE); atexit.register(p.kill); return p
        def ends(name, p, begun, says="", least=0, most=8):
            try: code = p.wait(20)
            except subprocess.TimeoutExpired: p.kill(); code = "no end"
            took = time.monotonic() - begun; said = p.stderr.read().decode()
            check(name, code == 0 and said == says and least <= took < most, (code, said, took))
        def run(mode, says="", **more):
            begun = time.monotonic(); ends(mode, begin(*mode.split()), begun, says, **more)
        for _ in range(3): run("total", "6000\n"); run("order", "1\n"); run("many 2000", "2000\n")
        run("full"); run("gone"); run("late", "107\n", least=.06); run("past", "5\n"); run("ring 1", "1\n"); run("ring 1000", "1000\n")
        for _ in range(5): run("busy", "40\n")
        run("libs", "aa"); run("ended"); run("left", most=2); run("brief", "1\n1\n1\nend\n", least=.3); run("waits", "1\n2\n", least=.1); run("back", "5\n")
        def connect():
            for _ in range(500):
                try: return socket.create_connection(("127.0.0.1", PORT), 5)
                except ConnectionRefusedError: time.sleep(.01)
        begun = time.monotonic(); p = begin("idle"); conns = [connect() for _ in range(12)]; ends("idle", p, begun, "40\n", most=5)
        for c in conns: c.close()
        begun = time.monotonic(); p = begin("served"); c = connect(); got = c.recv(99); ends("served", p, begun, least=.5, most=3); check("who serves is over with `main`", got == b"", got); c.close()
        begun = time.monotonic(); p = begin("session"); c = connect(); got = b""
        while x := c.recv(65536): got += x
        check("a connection goes along", got == b"".join(b"%d\n" % n for n in range(1, 201)), got); ends("session", p, begun)
sys.exit(failed > 0)
