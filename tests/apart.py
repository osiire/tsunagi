#!/usr/bin/env python3
"""apart.py PORT: what other threads do while the first one goes on, and what a task asks of them at once. Uses PORT and PORT + 1."""
import build, os, re, signal, socket, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); failed = 0
PROGRAM = '''/-- Takes about `n` tenths of a second. -/
def spin (n : Nat) : Nat := n.fold (init := 1) fun _ _ a => (30000000 : Nat).fold (init := a) fun i _ a => (a * 31 + i) % 1000003
/-- Makes and drops many values, some of which come from the first thread. -/
def shuffle (n : Nat) (l : List String) : Nat := Id.run do
  let mut m : Std.HashMap String (List String) := {}
  for i in [0:n] do m := m.alter (toString (i % 97)) fun x => some ((toString i :: l ++ x.getD []).take 9)
  return m.fold (fun a k v => a + k.length + (v.map String.length).sum) 0
THREADS
tsu cell served : nat := 0
tsu cell words : texts := (List.range 200).map fun i => s!"word {i}"
tsu function another -> ok (served : nat) writes served := ok (served + 1) (served + 1)
tsu function allWords -> ok (words : texts) reads words := ok words
tsu function command (data : bytes) -> fast | heavy | mix (n : nat) | save (n : nat) | child | ask (port : nat) | odd | limited | harden | pair | swap | drop | early | inside | reads | bad :=
  match (((String.fromUTF8? data).getD "").trimAscii.toString.splitOn " ") with
  | ["fast"] => fast | ["heavy"] => heavy | ["mix", n] => mix (n.toNat?.getD 0) | ["child"] => child | ["ask"] => ask PORT
  | ["save", n] => save (n.toNat?.getD 0) | ["odd"] => odd | ["limited"] => limited | ["harden"] => harden | ["pair"] => pair | ["swap"] => swap | ["drop"] => drop | ["early"] => early | ["inside"] => inside | ["reads"] => reads | _ => bad
tsu function here (port : nat) -> ok (address : address) := ok ⟨.here, port.toUInt16⟩
tsu function heavy (tenths : nat) -> ok (n : nat) apart := ok (spin tenths)
tsu function mix (n : nat, words : texts) -> even (n : nat) | odd (n : nat) apart := let r := shuffle (1000 + n) words; if n % 2 == 0 then even r else odd r
tsu function limited -> ok apart steps 1000 := do
  for _ in List.range 100000 do Work.spend 1
  return ok
tsu function numbers (n : nat, served : nat) -> ok (data : bytes) := ok s!"{n} {served}\\n".toUTF8
tsu function say (text : text) -> ok (data : bytes) := ok text.toUTF8
-- Not by a shell, which would take the signals back itself.
tsu function shell -> ok (program : text, arguments : texts) := ok "/bin/grep" ["-E", "SigBlk|NoNewPrivs", "/proc/self/status"]
tsu function bytesOf (all : bytes) -> ok (data : bytes) := ok all
tsu function nothing -> ok (all : bytes) := ok .empty
tsu function lost -> ok (why : reason) := ok .timeout
tsu function fill (n : nat) -> ok (data : bytes) := ok ⟨Array.replicate 3000000 (UInt8.ofNat n)⟩
/-- Waits for a disk, for which epoll cannot wait. -/
tsu part store (n : nat) -> done | failed (why : reason) apart
  -- Made here, so that the threads really save at the same time.
  fill
  saveFile name=".same"
    | err => return failed
  loadFile name=".same"
    | missing => lost; return failed
    | err => return failed
  return done
tsu part run (outside : outside) -> done (all : bytes) | failed apart
  shell
  placeOf text=program path=program
    | bad => return failed
  start
    | missing | err => return failed
  close it=toChild
  nothing
  repeat
    after seconds=9
    waitRead conn=fromChild
      | timeout | err => close it=fromChild; break
    receive conn=fromChild most=65536
      | again => continue
      | eof | err => close it=fromChild; break
    join first=all second=data data=all
  repeat
    after seconds=9
    waitRead conn=child
      | ready | timeout | err => childEnded
          | running => continue
          | err => return failed
          | ended => return done
/-- A thread can have connections of its own, also to this same server. -/
tsu part ask (port : nat) -> done (data : bytes) | failed apart
  here
  net.connectTo seconds=5
    | failed => return failed
  say text="fast"
  net.sendAll seconds=5
    | failed => close it=conn; return failed
  net.receiveSome seconds=5
    | eof | failed => close it=conn; return failed
  close it=conn
  return done
/-- Calls others that are done apart. It is in another thread already, so that is an ordinary call. -/
tsu part both -> ok (n : nat) apart
  heavy tenths=1
  limited
    | ok => return ok
    | tooLong => return ok
tsu function second (n : nat, m : nat) -> ok (n : nat) := ok (if n == m then n else 0)
/-- As a task of its own. Nobody has to wait for it. -/
tsu queue results of nat most 5
tsu part heavily (tenths : nat, to : results.to) -> done
  heavy
  results.send data=n
    | ok | full | gone => return done
tsu part mixing (n : nat, words : texts, to : results.to) -> done
  mix
    | even | odd => results.send data=n
        | ok | full | gone => return done
/-- Two at the same time. -/
tsu part pair -> ok (n : nat)
  results.open
  heavily.spawn tenths=5
  heavily.spawn tenths=5
  results.receive data=m
  results.receive data=n
  results.close
  second
  return ok
tsu function few -> ok (words : texts) := ok []
/-- Each has an inbox of its own, and the answers are not mixed up. -/
tsu part swap -> ok (n : nat)
  few
  results.open inbox=one to=first
  results.open inbox=two to=last
  mixing.spawn n=1 to=first
  mixing.spawn n=2 to=last
  heavy tenths=1
  results.receive inbox=two data=m
  results.receive inbox=one data=n
  results.close inbox=two
  results.close inbox=one
  return ok
/-- What was not wanted any more, both before and after it is done. -/
tsu part drop -> ok
  results.open
  heavily.spawn tenths=2
  heavily.spawn tenths=1
  results.close
  heavy tenths=3
  return ok
/-- It is there already when somebody asks. -/
tsu part early -> ok (n : nat)
  results.open
  heavily.spawn tenths=1
  after seconds=1
  sleepUntil
  results.receive data=n
  results.close
  return ok
tsu queue answers of bytes most 5
tsu part asking (port : nat, to : answers.to) -> done
  ask
    | failed => say text="nobody"; answers.send
        | ok | full | gone => return done
    | done => answers.send
        | ok | full | gone => return done
tsu function same (one : bytes, two : bytes) -> ok | no := if one == two && one == "now ".toUTF8 then ok else no
/-- A part that another thread does begins tasks too, and waits for what they say. -/
tsu part inside -> ok (n : nat) | no apart
  answers.open inbox=mine to=me
  asking.spawn port=PORT to=me
  asking.spawn port=PORT to=me
  results.open
  heavily.spawn tenths=1
  answers.receive inbox=mine data=one
  answers.receive inbox=mine data=two
  answers.close inbox=mine
  results.receive data=n
  results.close
  same
    | ok => return ok
    | no => return no
tsu part visit (conn : connection, outside : outside) -> done
  net.receiveSome seconds=5
    | eof => close it=conn; return done
    | failed => close it=conn; return done
  another
  command
    | fast => say text="now "
    | heavy => heavy tenths=5; numbers
    | odd => both; numbers
    | limited => limited
        | ok => say text="ok "
        | tooLong => say text="too long "
    | mix =>
      allWords
      mix
        | even | odd => numbers
    | save => store
        | done => say text="saved "
        | failed => say text="not saved "
    | child => run
        | done => bytesOf
        | failed => say text="no child "
    | ask => ask
        | failed => say text="nobody "
    | harden => harden
        | ok => say text="hard "
        | err => say text="not hard "
    | pair => pair; numbers
    | swap => swap; numbers
    | drop => drop; say text="dropped "
    | early => early; numbers
    | inside => inside
        | ok => numbers
        | no => say text="nobody "
    | reads =>
      few
      results.open
      mixing.spawn n=3
      receive most=9
        | got | again => results.receive data=n; results.close; numbers
        | eof | err => results.close; close it=conn; return done
    | bad => say text="what? "
  net.sendAll seconds=20
    | failed => close it=conn; return done
  close it=conn
  return done
tsu part guest (conn : connection, seat : door.seat, outside : outside) -> done
  visit
  door.leave
  return done

tsu main (outside : outside)
  openSignals
    | err => exit status=1
  net.listenOn port=PORT
    | failed => close it=signals; exit status=1
  close it=signals
  repeat
    door.next most=900
      | over | failed => exit status=1
    guest.spawn
'''
def program(threads, port):
    text = PROGRAM.replace("THREADS\n", threads).replace("PORT", str(port))
    return text
def talk(port, text):
    with socket.create_connection(("127.0.0.1", port), timeout=30) as s:
        s.sendall(text.encode()); all = b""
        while part := s.recv(65536): all += part
        return all.decode()
def say(ok, what):
    global failed
    print("ok  " if ok else "FAIL", what); failed += not ok
def many(jobs):
    """All at the same time. Gives the answers, each with how long it took."""
    out = [None] * len(jobs)
    def one(i):
        t = time.time()
        try: out[i] = (jobs[i](), time.time() - t)
        except OSError as e: out[i] = (repr(e), time.time() - t)
    l = [threading.Thread(target=one, args=(i,)) for i in range(len(jobs))]
    for t in l: t.start()
    for t in l: t.join()
    return out
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        made = {}
        def make(name, threads, port): made[name] = build.build(d, name, program(threads, port))
        make("four", "", PORT); make("one", "tsu threads 1\n", PORT + 1)
        for n, (ok, text) in made.items():
            if not ok: print("FAIL", n, text); sys.exit(1)
        os.makedirs(d + "/w4"); os.makedirs(d + "/w1")
        ps = [subprocess.Popen([d + "/four"], cwd=d + "/w4", stderr=subprocess.PIPE), subprocess.Popen([d + "/one"], cwd=d + "/w1", stderr=subprocess.PIPE)]
        try:
            time.sleep(.5); ask = lambda t, p=PORT: talk(p, t)
            alone = many([lambda: ask("heavy")])[0]; want = alone[0].split()[0]
            say(want.isdigit(), f"a calculation in another thread: {alone[0].strip()}, {alone[1]:.2f} s")
            r = many([lambda: ask("heavy")] * 4 + [lambda: (time.sleep(.1), ask("fast"))[1]] * 20)
            slow, fast = max(x[1] for x in r[:4]), max(x[1] for x in r[4:]) - .1
            say(all(x[0].split()[0] == want for x in r[:4]) and all(x[0] == "now " for x in r[4:]) and fast < alone[1] / 3, f"others are served meanwhile: {fast * 1000:.0f} ms at most, during {slow:.2f} s")
            say(slow < 2.8 * alone[1] or os.cpu_count() < 8, f"four at the same time: {slow:.2f} s")
            r = many([lambda: ask("heavy", PORT + 1)] * 3 + [lambda: (time.sleep(.1), ask("fast", PORT + 1))[1]])
            t = sorted(x[1] for x in r[:3])
            say(t[1] > 1.4 * t[0] and t[2] > 1.8 * t[0] and r[3][0] == "now " and r[3][1] - .1 < t[0] / 2, f"`tsu threads 1`: one after the other, {max(x[1] for x in r[:3]):.2f} s, and the first thread goes on")
            tasks = f"/proc/{ps[0].pid}/task"; n4, n1 = len(os.listdir(tasks)), len(os.listdir(f"/proc/{ps[1].pid}/task"))
            say(n4 - n1 == 3, f"4 threads and 1: {n4} and {n1} in all")
            r = many([lambda i=i: ask(f"mix {i}") for i in range(300)]); again = many([lambda i=i: ask(f"mix {i}", PORT + 1) for i in range(300)])
            say(all(a[0].split()[0] == b[0].split()[0] and a[0].split()[0].isdigit() for a, b in zip(r, again)), "300 at once that use the same values, each with its own answer")
            r = many([lambda i=i: ask(f"save {i}") for i in range(80)])
            left = open(d + "/w4/.same", "rb").read()
            say(all(x[0] == "saved " for x in r) and len(left) == 3000000 and len(set(left)) == 1 and os.listdir(d + "/w4") == [".same"], "80 save the same file at once: it is whole, and nothing else is left")
            r = many([lambda: ask("ask")] * 8)
            say(all(x[0] == "now " for x in r), "threads with connections of their own")
            out = ask("child"); before = re.search(r"SigBlk:\s*(\w+)", out)
            say(bool(before) and int(before[1], 16) == 0, f"a program that a thread starts has its signals: {out.split()}")
            say("NoNewPrivs:\t0" in out and ask("harden") == "hard " and all("NoNewPrivs:\t1" in x[0] for x in many([lambda: ask("child")] * 8)), "`harden` holds for the other threads")
            say(ask("odd").split()[0].isdigit() and ask("limited") == "too long ", "one apart within another, and one with a limit")
            # The computer may have other things to do, and that changes. So the shortest times are compared, and it is tried again if these do not fit.
            def times(port, fits):
                one, two = [], []
                for _ in range(3):
                    a = many([lambda: ask("heavy", port)])[0]; b = many([lambda: ask("pair", port)])[0]
                    one.append(a[1]); two.append(b[1])
                    if b[0].split()[0] != want: return False, min(one), min(two)
                    if fits(min(one), min(two)): return True, min(one), min(two)
                return False, min(one), min(two)
            ok, one, two = times(PORT, lambda one, two: two < 1.6 * one); say(ok, f"two at once from one task: {two:.2f} s, and one alone {one:.2f} s")
            ok, one, two = times(PORT + 1, lambda one, two: two > 1.4 * one); say(ok, f"with one thread, one after the other: {two:.2f} s, and one alone {one:.2f} s")
            r = many([lambda i=i: ask(["swap", "drop", "early", "inside", "reads"][i % 5], PORT + i % 2) for i in range(100)]); same = [set(x[0].split()[0] for x in r[i::5]) for i in range(5)]
            say(all(len(x) == 1 for x in same) and all(x.isdigit() and x != "0" for i in (0, 2, 3, 4) for x in same[i]) and same[1] == {"dropped"} and int(min(same[0])) + 2 == int(min(same[4])), f"tasks whose answers come to an inbox: two inboxes, one that is closed, ready early, and from within a thread: {same}")
            fds = lambda: len(os.listdir(f"/proc/{ps[1].pid}/fd")); n = fds()
            many([lambda i=i: ask(["ask", "child", "save 1", "mix 5"][i % 4], PORT + 1) for i in range(40)])
            say(fds() == n, f"nothing is left open: {n}")
            t = threading.Thread(target=lambda: many([lambda: ask("heavy")])); t.start(); time.sleep(.1)
            for p in ps: p.send_signal(signal.SIGTERM)
            say([p.wait(5) for p in ps] == [-15, -15], "a signal ends all, also while a thread works"); t.join()
        finally:
            for p in ps: p.kill()
        # Nobody waits for it, and it is done all the same.
        ok, text = build.build(d, "end", """tsu function fill -> ok (data : bytes) := ok ⟨Array.replicate 3000000 7⟩
tsu part store -> done apart
  after seconds=1
  sleepUntil
  fill
  saveFile name=".end"
    | ok | err => return done
tsu main
  store.spawn
  after seconds=4
  sleepUntil
  finish
""")
        if ok: subprocess.run([d + "/end"], cwd=d, timeout=20)
        say(ok and os.path.getsize(d + "/.end") == 3000000, "a task for which nobody waits is done" + ("" if ok else text[-600:]))
    sys.exit(failed > 0)
