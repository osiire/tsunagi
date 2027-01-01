#!/usr/bin/env python3
"""cells.py [functions]: cells that several threads use at once: nothing is lost, and cells that are changed together are never seen apart. With `functions` the program is made by `tsu functions`."""
import build, subprocess, sys, tempfile, time
if sys.argv[1:] == ["functions"]: build.FUNCTIONS = True
failed = 0
def check(name, good, got=""):
    global failed
    failed += not good; print("ok  " if good else "FAIL", name, "" if good else repr(got)[:600])
PROGRAM = '''tsu threads 4
tsu queue ends of nat most 100
/-- How often something was added, and twice that. -/
tsu cell count : nat := 0
tsu cell double : nat := 0
/-- How often the two did not fit. -/
tsu cell wrong : nat := 0
/-- Only the first thread uses it. -/
tsu cell alone : nat := 0
/-- Only the first thread uses it, but in one function with `count`. So it lies where that does. -/
tsu cell linked : nat := 5
abbrev Table := Array Nat
tsu cell table : Table := Array.replicate 200000 0
tsu cell words : texts := []

tsu update add -> ok of count, double := ok (count + 1) (double + 2)
tsu function look -> ok (a : nat, b : nat) reads count, double := ok count double
tsu update compare (a : nat, b : nat) -> ok of wrong := ok (if b == 2 * a then wrong else wrong + 1)
/-- Changes one place of a large table. -/
tsu update mark (n : nat) -> ok of table := ok (table.modify (n % 200000) (· + 1))
tsu function marks -> ok (n : nat) reads table := ok (table.foldl (· + ·) 0)
tsu update say (word : text) -> ok of words := ok ((word ++ "!") :: words)
tsu function said -> ok (words : texts) reads words := ok words
tsu update both -> ok of count, double, linked := ok (count + 1) (double + 2) (linked + 1)
tsu function links -> ok (n : nat) reads linked := ok linked
tsu update onlyHere -> ok (n : nat) of alone := ok alone (alone + 1)
tsu function sums -> ok (text : text) reads count, double, wrong := ok s!"{count} {double} {wrong}\\n"
tsu update down -> more | last of alone := if alone = 0 then last alone else more (alone - 1)
tsu function show_ (n : nat) -> ok (text : text) := ok s!"{n}\\n"
tsu function letters (words : texts) -> ok (n : nat) := ok (words.foldl (fun n w => n + w.length) 0)
tsu cell budget : nat := 100
/-- Three outcomes of its own and a limit. -/
tsu update spend (n : nat) -> left (n : nat) | empty | short (n : nat, text : text) of budget steps 50 := do
  Work.spend n
  return if n < budget then left (budget - n) (budget - n) else if n = budget then empty 0 else short (n - budget) "short\\n" budget
tsu function zero -> ok (n : nat) := ok 0
tsu function step (n : nat, most : nat) -> more (n : nat) | last := if n < most then more (n + 1) else last
tsu function command (arguments : texts) -> sums (most : nat) | table (most : nat) | words (most : nat) | limits | here (most : nat) := match arguments with
  | ["sums", n] => sums (n.toNat?.getD 0) | ["table", n] => table (n.toNat?.getD 0) | ["words", n] => words (n.toNat?.getD 0) | ["limits"] => limits | _ => here 1000

tsu part adder (to : ends.to, most : nat) -> never apart
  zero
  repeat
    step
      | last => ends.send data=1
          | ok | full | gone => finish
    add
    look
    compare
/-- Below a part that is `apart`, but not `apart` itself. Nothing else shows that `table` is shared. -/
tsu part deeper (n : nat) -> done
  mark
  return done
tsu part marker (to : ends.to, most : nat) -> never apart
  zero
  repeat
    step
      | last => ends.send data=1
          | ok | full | gone => finish
    deeper
tsu part talker (to : ends.to, most : nat) -> never apart
  zero
  repeat
    step
      | last => ends.send data=1
          | ok | full | gone => finish
    say word="one"
    said
    letters n=long
/-- The same as an ordinary call. -/
tsu part once (n : nat) -> done apart
  deeper
  return done
tsu part pay (much : nat) -> done
  spend n=much
    | left =>
      show_ n=much
      print
      return done
    | empty =>
      print text="empty\\n"
      return done
    | short =>
      print
      show_ n=much
      print
      return done
    | tooLong =>
      print text="too long\\n"
      return done
/-- Waits for four. -/
tsu part all (inbox : ends.inbox) -> done
  zero
  repeat
    step most=4
      | last => ends.close; return done
    ends.receive data=one

tsu main
  arguments
    | err => exit status=1
  command
    | sums =>
      ends.open
      adder.spawn
      adder.spawn
      adder.spawn
      adder.spawn
      both
      all
      both
      links
      show_
      print
      sums
      print
      exit status=0
    | table =>
      ends.open
      marker.spawn
      marker.spawn
      marker.spawn
      marker.spawn
      all
      once n=7
      marks
      show_
      print
      exit status=0
    | words =>
      ends.open
      talker.spawn
      talker.spawn
      talker.spawn
      talker.spawn
      all
      said
      letters
      show_
      print
      exit status=0
    | limits =>
      pay much=40
      pay much=51
      pay much=45
      pay much=20
      pay much=15
      exit status=0
    | here =>
      zero
      repeat
        step
          | last =>
            onlyHere
            show_
            print
            repeat
              down
                | last => exit status=0
        onlyHere n=other
'''
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "cells", PROGRAM); check("builds", ok and "warning" not in out, out[-3000:])
    if not ok: sys.exit(1)
    def run(*a):
        t = time.time(); r = subprocess.run([d + "/cells", *a], capture_output=True, text=True, timeout=60); return r.returncode, r.stderr, time.time() - t
    for i in range(5):
        c, out, _ = run("sums", "20000"); check("nothing is lost, and two cells always fit", (c, out) == (0, "7\n80002 160004 0\n"), (c, out))
        c, out, _ = run("words", "300"); check("texts that several threads have", (c, out) == (0, "4800\n"), (c, out))
    # If the table were copied each time, that would be 1.6 MB for each change, so 320 GB in all.
    c, out, t = run("table", "50000"); check("a large table is changed in its place", (c, out) == (0, "200001\n") and t < 5, (c, out, t))
    c, out, _ = run("here"); check("what only the first thread uses", (c, out) == (0, "1000\n"), (c, out))
    c, out, _ = run("limits"); check("a limit with three other outcomes, and nothing is changed when it is too long", (c, out) == (0, "60\ntoo long\n15\nshort\n5\nempty\n"), (c, out))
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
