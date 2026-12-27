#!/usr/bin/env python3
"""apart.py PORT: what other threads do while the first one goes on. Uses PORT and PORT + 1."""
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
tsu function command (data : bytes) -> fast | heavy | mix (n : nat) | save (n : nat) | child | ask (port : nat) | odd | limited | harden | bad :=
  match (((String.fromUTF8? data).getD "").trimAscii.toString.splitOn " ") with
  | ["fast"] => fast | ["heavy"] => heavy | ["mix", n] => mix (n.toNat?.getD 0) | ["child"] => child | ["ask"] => ask PORT
  | ["save", n] => save (n.toNat?.getD 0) | ["odd"] => odd | ["limited"] => limited | ["harden"] => harden | _ => bad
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
tsu main (outside : outside)
  openSignals
    | err => exit status=1
  net.listenOn port=PORT
    | failed => close it=signals; exit status=1
  close it=signals
  serve most=900
    | err => close it=socket; exit status=1
  net.receiveSome seconds=5
    | eof => close it=conn; finish
    | failed => close it=conn; finish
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
    | bad => say text="what? "
  net.sendAll seconds=20
    | failed => close it=conn; finish
  close it=conn
  finish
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
            say(slow < 2.5 * alone[1] or os.cpu_count() < 8, f"four at the same time: {slow:.2f} s")
            r = many([lambda: ask("heavy", PORT + 1)] * 3 + [lambda: (time.sleep(.1), ask("fast", PORT + 1))[1]])
            say(max(x[1] for x in r[:3]) > 2.2 * alone[1] and r[3][0] == "now " and r[3][1] < alone[1], f"`tsu threads 1`: one after the other, {max(x[1] for x in r[:3]):.2f} s, and the first thread goes on")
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
            fds = lambda: len(os.listdir(f"/proc/{ps[1].pid}/fd")); n = fds()
            many([lambda i=i: ask(["ask", "child", "save 1", "mix 5"][i % 4], PORT + 1) for i in range(40)])
            say(fds() == n, f"nothing is left open: {n}")
            t = threading.Thread(target=lambda: many([lambda: ask("heavy")])); t.start(); time.sleep(.1)
            for p in ps: p.send_signal(signal.SIGTERM)
            say([p.wait(5) for p in ps] == [-15, -15], "a signal ends all, also while a thread works"); t.join()
        finally:
            for p in ps: p.kill()
    sys.exit(failed > 0)
