#!/usr/bin/env python3
"""when.py [functions]: tasks that sleep until a cell allows what they want to do. Nobody sleeps on when it does, in whichever thread they are, and nobody takes what is not there.
With `functions` the programs are made by `tsu functions`."""
import build, resource, subprocess, sys, tempfile, threading, time
if sys.argv[1:] == ["functions"]: build.FUNCTIONS = True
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
APART = "tsu threads 4\n" + CELLS + '''
tsu part workers (most : nat) -> done apart
  worker
  return done
tsu part players (me : nat, all : nat, most : nat) -> done apart
  player
  return done
tsu part markers (me : nat, most : nat) -> done apart
  marker
  return done
tsu part takers (most : nat) -> done apart
  taker length=2
  return done
/-- Empties `free`, and then two want the only one that comes. -/
tsu part fighter -> done apart
  afterMilliseconds milliseconds=300
  takeOneBy
    | ok => print text="got\\n"
    | late => print text="late\\n"
  finish_
  return done
-- `serving` is only in the first thread, so these stay there.
tsu part here_ -> done
  serving
  slowly
  finish_
  return done
tsu part sleeper -> done apart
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
      -- One in this thread, so that each side must wake the other.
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
# No other thread does anything for it: with `serving` the tasks stay in the first one.
ALONE = CELLS + '''
tsu part workerHere (most : nat) -> never
  serving
  worker
  finish
tsu part playerHere (me : nat, all : nat, most : nat) -> never
  serving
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
with tempfile.TemporaryDirectory() as d:
    made = {}
    def make(name, text): made[name] = build.build(d, name, text)
    l = [threading.Thread(target=make, args=a) for a in (("apart", APART), ("alone", ALONE))]; [t.start() for t in l]; [t.join() for t in l]
    for name, (ok, out) in sorted(made.items()): check(f"builds: {name}", ok and "warning" not in out, out[-3000:])
    if failed: sys.exit(1)
    def run(name, mode, n=0):
        t = time.time()
        try: r = subprocess.run([f"{d}/{name}", mode, str(n)], capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired: return None, "somebody sleeps on", 30
        return r.returncode, r.stderr, time.time() - t
    for i in range(5):
        c, out, _ = run("apart", "permits", 50); check("three at a time, and nobody sleeps on", (c, out) == (0, "3 0 0 42\n"), (c, out))
        c, out, t = run("apart", "turns", 5000); check("one after the other, in three threads", (c, out) == (0, "3 0 0 3\n"), (c, out, t))
        c, out, _ = run("apart", "letters", 3000); check("two outcomes, and all that was given is taken", (c, out) == (0, "3 0 0 2\n"), (c, out))
    for name in ("apart", "alone"):
        c, out, t = run(name, "late"); check(f"the deadline: {name}", (c, out) == (0, "late\n" + "1\n" * (name == "apart")) and .19 < t < 1.5, (c, out, t))
    used = lambda: sum(resource.getrusage(resource.RUSAGE_CHILDREN)[:2])
    before = used(); c, out, _ = run("apart", "fight"); check("one of two gets it, and the other one is late", (c, out) == (0, "got\nlate\n0\n"), (c, out))
    check("who waits needs no processor", used() - before < .05, used() - before)
    # If the table were copied each time, also by who only looks and waits, that would be 1.6 MB for each, so 64 GB in all.
    c, out, t = run("apart", "table", 20000); check("a large table is changed in its place", (c, out) == (0, "40000\n") and t < 15, (c, out, t))
    # Each look takes some milliseconds, and there are 300 changes that do not concern those who wait.
    short = run("apart", "other", 0)[2]; c, out, t = run("apart", "other", 300); check("another cell wakes nobody", c == 0 and t < short + 2, (c, out, short, t))
    c, out, _ = run("alone", "turns", 5000); check("one after the other, in one thread", (c, out) == (0, "3 0 0 3\n"), (c, out))
    c, out, _ = run("alone", "permits", 50); check("three at a time, in one thread", (c, out) == (0, "3 0 0 40\n"), (c, out))
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
