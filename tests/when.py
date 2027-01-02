#!/usr/bin/env python3
"""when.py [PORT]: tasks that sleep until a cell allows what they want to do. Nobody sleeps on when it does, in whichever thread they are, and nobody takes what is not there."""
import build, os, resource, socket, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]) if sys.argv[1:] else 18308
failed = 0
def check(name, good, got=""):
    global failed
    failed += not good; print("ok  " if good else "FAIL", name, "" if good else repr(got)[:600])
CELLS = '''
/-- What there is for each one at a time, and how many have one. -/
tsu cell free : nat := 3
tsu cell holding : nat := 0
tsu cell wrong : nat := 0
tsu cell finished : nat := 0
/-- Whose turn it is. -/
tsu cell turn : nat := 0
abbrev Table := Array Nat
tsu cell table : Table := Array.replicate 200000 0
/-- Nobody waits for it, but it lies where the others do, as another thread uses it. -/
tsu cell busy : nat := 0
tsu cell slow : nat := 0
tsu cell letters : texts := []

/-- The cell has another name inside. What `wait` gives back is the cell all the same. -/
tsu updateWhen takeOne -> ok of free := match free, 7 with
  | free + 1, _ => ok free
  | _, free => wait
tsu updateWhenBy takeOneBy -> ok of free := if free > 0 then ok (free - 1) else wait
/-- Not used, but it has a need beside the deadline. -/
tsu updateWhenBy takeSomeBy (n : nat) -> ok of free := if free ≥ n then ok (free - n) else wait
/-- What the README says of the Lean function. -/
private theorem waits : takeOneBy.run 0 = (none, (0, ()), ()) := rfl
private theorem goes (n : Nat) : takeOneBy.run (n + 1) = (some (), (n, ()), ()) := rfl
tsu update giveBack -> ok of free := ok (free + 1)
tsu function isFree -> ok (n : nat) reads free := ok free
tsu update enter -> ok of holding, wrong := ok (holding + 1) (if holding + 1 > 3 then wrong + 1 else wrong)
tsu update leave -> ok of holding := ok (holding - 1)
tsu update finish_ -> ok of finished := ok (finished + 1)
/-- It changes nothing, and only waits. -/
tsu updateWhen allDone (n : nat) -> ok reads finished := if finished ≥ n then ok else wait
tsu updateWhenBy allDoneBy (n : nat) -> ok (n : nat) reads finished := if finished ≥ n then ok finished else wait
tsu updateWhen myTurn (me : nat, all : nat) -> ok of turn := if turn % all = me then ok (turn + 1) else wait
/-- It waits for one and changes two, one of them large. -/
tsu updateWhen markOne (me : nat) -> ok of turn, table := if turn % 2 = me then ok (turn + 1) (table.modify (turn % 200000) (· + 1)) else wait
tsu function marks -> ok (n : nat) reads table := ok (table.foldl (· + ·) 0)
tsu update more -> ok of busy := ok (busy + 1)
/-- To look takes long. So one would see it if somebody looked each time that another cell changes. -/
tsu updateWhen slowly -> ok of slow := if (List.range 2000000).foldl (fun n i => (n * 7 + i) % 1000003) slow = 0 || slow > 0 then ok 0 else wait
tsu update now_ -> ok of slow := ok 1
/-- Who gives something and who takes it. -/
tsu update put (text : text) -> ok of letters := ok (letters ++ [text])
tsu updateWhen get (length : nat) -> short (text : text) | long (text : text) of letters := match letters with
  | [] => wait
  | a :: rest => if a.length ≤ length then short a rest else long a rest
tsu function sums -> ok (text : text) reads free, holding, wrong, finished := ok s!"{free} {holding} {wrong} {finished}\\n"
tsu function show_ (n : nat) -> ok (text : text) := ok s!"{n}\\n"
tsu function zero -> ok (n : nat) := ok 0
tsu function step (n : nat, most : nat) -> more (n : nat) | last := if n < most then more (n + 1) else last
tsu function command (arguments : texts) -> ok (mode : text, most : nat) := match arguments with
  | [mode, n] => ok mode (n.toNat?.getD 0) | _ => ok "" 0
tsu function which (mode : text) -> permits | turns | table | fight | other | late | letters | none := match mode with
  | "permits" => permits | "turns" => turns | "table" => table | "fight" => fight | "other" => other | "late" => late | "letters" => letters | _ => none

/-- Takes one, has it for a moment, and gives it back, so many times. -/
tsu part worker (most : nat) -> done
  zero
  repeat
    step
      | last => finish_; return done
    takeOne
    enter
    afterMilliseconds milliseconds=0
    sleepUntil
    leave
    giveBack
tsu part player (me : nat, all : nat, most : nat) -> done
  zero
  repeat
    step
      | last => finish_; return done
    myTurn
tsu part marker (me : nat, most : nat) -> done
  zero
  repeat
    step
      | last => finish_; return done
    markOne
tsu part taker (length : nat, most : nat) -> done
  zero
  repeat
    step
      | last => finish_; return done
    get
      | short | long =>
'''
FOUR = "tsu threads 4\n" + CELLS + '''
tsu part workers (most : nat) -> done
  worker
  return done
tsu part players (me : nat, all : nat, most : nat) -> done
  player
  return done
tsu part markers (me : nat, most : nat) -> done
  marker
  return done
tsu part takers (most : nat) -> done
  taker length=2
  return done
/-- Empties `free`, and then two want the only one that comes. -/
tsu part fighter -> done
  afterMilliseconds milliseconds=300
  takeOneBy
    | ok => print text="got\\n"
    | late => print text="late\\n"
  finish_
  return done
tsu part here_ -> done
  slowly
  finish_
  return done
tsu part sleeper -> done
  more
  slowly
  finish_
  return done
tsu main
  arguments
    | err => exit status=1
  command
  which
    | permits =>
      zero n=i
      repeat
        step n=i most=40
          | last => break
        workers.spawn
      worker.spawn
      worker
      allDone n=42
      sums
      print
      exit status=0
    | turns =>
      -- `main` is one of them, so that each side must wake the other.
      players.spawn me=0 all=3
      players.spawn me=1 all=3
      player me=2 all=3
      allDone n=3
      sums
      print
      exit status=0
    | table =>
      markers.spawn me=0
      marker me=1
      allDone n=2
      marks
      show_
      print
      exit status=0
    | fight =>
      takeOne
      takeOne
      takeOne
      fighter.spawn
      fighter.spawn
      afterMilliseconds milliseconds=100
      sleepUntil
      giveBack
      allDone n=2
      isFree
      show_
      print
      exit status=0
    | other =>
      sleeper.spawn
      here_.spawn
      -- Both have looked by then, and wait.
      afterMilliseconds milliseconds=200
      sleepUntil
      zero n=i
      repeat
        step n=i
          | last => break
        more
        afterMilliseconds milliseconds=1
        sleepUntil
      now_
      allDone n=1
      now_
      allDone n=2
      exit status=0
    | late =>
      -- There is one, so it is not too late.
      afterMilliseconds milliseconds=0
      sleepUntil
      takeOneBy
        | ok =>
        | late => print text="wrong\\n"
      takeOne
      takeOne
      afterMilliseconds milliseconds=200
      takeOneBy
        | late => print text="late\\n"
        | ok => print text="wrong\\n"
      -- What has waited once and was late does not take anything afterwards.
      giveBack
      afterMilliseconds milliseconds=50
      allDoneBy n=1
        | late =>
        | ok => print text="wrong\\n"
      isFree
      show_
      print
      exit status=0
    | letters =>
      takers.spawn
      takers.spawn
      zero n=i
      repeat
        step n=i most=3000
          | last => break
        put text="a"
        put text="long"
      allDone n=2
      sums
      print
      exit status=0
    | none => exit status=1
'''
# The same with one thread, which waits for all in its own epoll.
ALONE = "tsu threads 1\n" + CELLS + '''
tsu part workerHere (most : nat) -> never
  worker
  finish
tsu part playerHere (me : nat, all : nat, most : nat) -> never
  player
  finish
tsu main
  arguments
    | err => exit status=1
  command
  which
    | turns =>
      playerHere.spawn me=0 all=3
      playerHere.spawn me=1 all=3
      player me=2 all=3
      allDone n=3
      sums
      print
      exit status=0
    | permits =>
      zero n=i
      repeat
        step n=i most=40
          | last => break
        workerHere.spawn
      allDone n=40
      sums
      print
      exit status=0
    | late =>
      takeOne
      takeOne
      takeOne
      afterMilliseconds milliseconds=200
      takeOneBy
        | late => print text="late\\n"
        | ok => print text="wrong\\n"
      exit status=0
    | none | table | fight | other | letters => exit status=1
'''
# A wait for a cell and for a connection at once. Each client is a task, and with `away` another one goes on with it.
READS = '''
tsu threads 4
tsu cell news : nat := 0
tsu update more -> ok of news := ok (news + 1)
tsu updateWhen heard (seen : nat) -> ok (n : nat) reads news := if news = seen then wait else ok news
tsu updateWhenBy heardBy (seen : nat) -> ok (n : nat) reads news := if news = seen then wait else ok news
tsu function nowSeen -> ok (n : nat) reads news := ok news
tsu function says (n : nat) -> ok (data : bytes) := ok s!"{n}\\n".toUTF8
tsu function slept -> ok (data : bytes) := ok "slept\\n".toUTF8
tsu function tooLate -> ok (data : bytes) := ok "late\\n".toUTF8
tsu function what (data : bytes) -> more | away | pause | late | kept | other := match data[0]?.map (Char.ofNat ·.toNat) with
  | some 'm' => more | some 'a' => away | some 'p' => pause | some 'l' => late | some 'k' => kept | _ => other
namespace lib
/-- It stays closed while one waits for it. -/
tsu state held of connection with n : nat
tsu part hold (conn : connection, n : nat) -> ok (conn : held)
  held.make it=conn
  return ok
tsu part free (conn : held) -> ok (conn : connection)
  held.open it=conn
  return ok
end lib
tsu part answer (conn : connection, data : bytes) -> done (conn : connection) | gone
  net.sendAll seconds=5
    | failed => close it=conn; return gone
  return done
tsu part talk (conn : connection, seen : nat) -> away (conn : connection, seen : nat) | over
  repeat
    heard.orRead n=seen
      | err => close it=conn; return over
      | ok =>
        says n=seen
        answer
          | gone => return over
        continue
      | ready =>
    net.receiveSome seconds=5
      | eof => net.close; return over
      | failed => close it=conn; return over
    what
      | other =>
      | away => return away
      | more => more
      | kept =>
        lib.hold n=seen
        heard.orRead n=seen
          | err => lib.free; close it=conn; return over
          | ready => lib.free; tooLate
          | ok => lib.free; says n=seen
        answer
          | gone => return over
      | late =>
        afterMilliseconds milliseconds=200
        heardBy.orRead n=seen
          | err => close it=conn; return over
          | ok | ready => says n=seen
          | late => tooLate
        answer
          | gone => return over
      | pause =>
        -- Until then there is something to read too, and the cells count.
        afterMilliseconds milliseconds=100
        sleepUntil
        more
        heard.orRead n=seen
          | err => close it=conn; return over
          | ready => tooLate
          | ok => slept
        -- What epoll says of the connection is not for this wait any more.
        afterMilliseconds milliseconds=300
        sleepUntil
        answer
          | gone => return over
tsu part elsewhere (conn : connection, seen : nat) -> never
  says n=seen
  answer
    | gone => finish
  talk
    | over => finish
    | away => close it=conn; finish
tsu part visit (conn : connection) -> done
  nowSeen n=seen
  talk
    | over => return done
    | away => elsewhere.spawn; return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=PORT
    | failed => exit status=3
  repeat
    door.next most=300
      | over | failed => exit status=4
    guest.spawn
'''
# The time is over, and at the same moment what was waited for is there: a long calculation keeps the only thread until both have happened. Who gives begins before or after the ones who wait, as either may have its turn first.
BOTH = '''
tsu threads 1
tsu cell gift : nat := 0
tsu cell next : nat := 0
tsu cell sum : nat := 0
tsu queue post of nat most 9
tsu updateWhenBy takeGift -> ok of gift := if gift > 0 then ok 0 else wait
tsu updateWhenBy takeNext -> ok of next := if next > 0 then ok 0 else wait
tsu update giveGift -> ok of gift := ok 1
tsu update giveNext -> ok of next := ok 1
tsu function one -> ok (data : nat) := ok 1
tsu update calculate -> ok of sum := ok ((List.range 8000000).foldl (fun n i => (n * 7 + i) % 1000003) sum)
tsu part giver (to : post.to) -> done
  afterMilliseconds milliseconds=15
  sleepUntil
  giveGift
  one
  post.send
    | full | gone => return done
  afterMilliseconds milliseconds=100
  sleepUntil
  giveNext
  one
  post.send
    | full | gone => return done
  return done
tsu part cells -> done
  afterMilliseconds milliseconds=20
  takeGift
    | late => print text="nothing"; return done
  print text="got"
  after seconds=5
  takeNext
    | late => print text="late at once"; return done
  print text="got"
  return done
tsu part letters (inbox : post) -> done
  afterMilliseconds milliseconds=20
  post.receiveBy
    | late => print text="nothing"; post.close; return done
  print text="got"
  after seconds=5
  post.receiveBy
    | late => print text="late at once"; post.close; return done
  print text="got"
  post.close
  return done
tsu function first (arguments : texts) -> before | after_ := if arguments.head? = some "before" then before else after_
tsu main
  arguments
    | err => exit status=3
  post.open
  first
    | before =>
      giver.spawn
      cells.spawn
      letters.spawn
    | after_ =>
      cells.spawn
      letters.spawn
      giver.spawn
  afterMilliseconds milliseconds=5
  sleepUntil
  calculate
  after seconds=1
  sleepUntil
  exit status=0
'''
with tempfile.TemporaryDirectory() as d:
    made = {}
    def make(name, text): made[name] = build.build(d, name, text)
    l = [threading.Thread(target=make, args=a) for a in (("four", FOUR), ("alone", ALONE), ("both", BOTH), ("reads", READS.replace("PORT", str(PORT))))]; [t.start() for t in l]; [t.join() for t in l]
    for name, (ok, out) in sorted(made.items()): check(f"builds: {name}", ok and "warning" not in out, out[-3000:])
    if failed: sys.exit(1)
    def run(name, mode, n=0):
        t = time.time()
        try: r = subprocess.run([f"{d}/{name}", mode, str(n)], capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired: return None, "somebody sleeps on", 30
        return r.returncode, r.stderr, time.time() - t
    for i in range(5):
        c, out, _ = run("four", "permits", 50); check("three at a time, and nobody sleeps on", (c, out) == (0, "3 0 0 42\n"), (c, out))
        c, out, t = run("four", "turns", 5000); check("one after the other, in three threads", (c, out) == (0, "3 0 0 3\n"), (c, out, t))
        c, out, _ = run("four", "letters", 3000); check("two outcomes, and all that was given is taken", (c, out) == (0, "3 0 0 2\n"), (c, out))
    for name in ("four", "alone"):
        c, out, t = run(name, "late"); check(f"the deadline: {name}", (c, out) == (0, "late\n" + "1\n" * (name == "four")) and .19 < t < 1.5, (c, out, t))
    used = lambda: sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2])
    before = used(); c, out, _ = run("four", "fight"); check("one of two gets it, and the other one is late", (c, out) == (0, "got\nlate\n0\n"), (c, out))
    check("who waits needs no processor", used() - before < .05, used() - before)
    # If the table were copied each time, also by who only looks and waits, that would be 1.6 MB for each, so 64 GB in all.
    c, out, t = run("four", "table", 20000); check("a large table is changed in its place", (c, out) == (0, "40000\n") and t < 15, (c, out, t))
    # Each look takes some milliseconds, and there are 300 changes that do not concern those who wait.
    short = run("four", "other", 0)[2]; c, out, t = run("four", "other", 300); check("another cell wakes nobody", c == 0 and t < short + 2, (c, out, short, t))
    c, out, _ = run("alone", "turns", 5000); check("one after the other, in one thread", (c, out) == (0, "3 0 0 3\n"), (c, out))
    c, out, _ = run("alone", "permits", 50); check("three at a time, in one thread", (c, out) == (0, "3 0 0 40\n"), (c, out))
    # Whoever has its turn after the time was over and before the gift came is late, and that is right. So it is either, but nobody is late at once. With the runtime of a release both must have met here once.
    seen = [run("both", how)[:2] for how in ("before", "after")]; check("what comes at the last moment counts, and the next wait has all its time", all(c == 0 and "at once" not in o and o.count("nothing") * 2 + o.count("got") == 4 for c, o in seen) and (any(o.count("got") == 4 for _, o in seen) or not build.BOOST), seen)
    p = subprocess.Popen([f"{d}/reads"]); build.listens(PORT, p)
    def client(away=False):
        c = socket.create_connection(("127.0.0.1", PORT), 5); f = c.makefile("rb"); f.say = lambda b: c.sendall(b); f.end = lambda: (f.close(), c.close())
        if away: f.say(b"a"); f.n = int(f.readline())
        return f
    def told(f, least):
        """Reads numbers until one is large enough."""
        last = 0
        while last < least: last = int(f.readline() or b"999999")
        return last
    def spent(): return sum(map(int, open(f"/proc/{p.pid}/stat").read().rsplit(")", 1)[1].split()[11:13]))
    def open_(): return len(os.listdir(f"/proc/{p.pid}/fd"))
    try:
        first = open_()
        for away in (False, True):
            where = "in another task" if away else "in the first task"
            a, b = client(away), client(away); time.sleep(.1)
            a.say(b"m"); x = a.readline(); y = b.readline(); check(f"who waits for both hears of the cell, {where}", x == y and x.strip().isdigit(), (x, y)); n = int(x)
            a.say(b"o"); time.sleep(.05); a.say(b"m"); got = told(b, n + 1), told(a, n + 1); check(f"and what comes over the connection, {where}", got == (n + 1, n + 1), got)
            t = time.time(); b.say(b"l"); got = b.readline(); t = time.time() - t; check(f"and is late after its time, {where}", got == b"late\n" and .19 < t < 1.5, (got, t))
            t = time.time(); b.say(b"p"); time.sleep(.03); b.say(b"o"); got = b.readline(); t = time.time() - t; check(f"what the cells say counts, and then it sleeps as long as it wants, {where}", got == b"slept\n" and .39 < t < 1.5, (got, t))
            l = [client(away) for _ in range(100)]; time.sleep(.2); told(a, n + 2)
            def many(f):
                for _ in range(50): f.say(b"m"); time.sleep(.001)
            ts = [threading.Thread(target=many, args=(f,)) for f in l[:4]]; [t.start() for t in ts]; [t.join() for t in ts]
            # Two that come together are one piece, so nobody knows how many there were. But all end with the same.
            time.sleep(.5); a.say(b"m"); last = told(a, n + 3); time.sleep(.3)
            def rest(f):
                f.say(b"l"); got = 0
                while (x := f.readline()) not in (b"late\n", b""): got = int(x)
                return got
            last = rest(a); got = {rest(f) for f in l}; check(f"a hundred that wait for both miss nothing, {where}", got == {last}, (got, last))
            # A state of a library stays closed while one waits for it.
            c = client(away); rest(c); c.say(b"k"); time.sleep(.05); a.say(b"m"); x = c.readline(); c.say(b"k"); time.sleep(.05); c.say(b"o"); y = c.readline(); check(f"the same with a state of a library, {where}", x.strip().isdigit() and y == b"late\n", (x, y))
            [f.end() for f in l + [a, b, c]]
        l = [client(i % 2) for i in range(20)]; time.sleep(.2); before = spent(); time.sleep(1); used_by = spent() - before; check("who waits for both needs no processor", used_by < 10, used_by)
        [f.end() for f in l]; time.sleep(.3); check("nothing is left open", open_() == first, (open_(), first)); check("it still runs", p.poll() is None, p.poll())
    except Exception as e: check("the clients", False, e)
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
