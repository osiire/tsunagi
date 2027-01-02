#!/usr/bin/env python3
"""`command.run`: what another program writes, as output and as errors, with the variables that we choose and with limits."""
import build, os, subprocess, sys, tempfile, time
failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1000])
PROGRAM = '''
tsu function asked (arguments : texts) -> ok (names : texts, size : nat, most : nat, seconds : nat, program : text, arguments : texts) | many | bad := match arguments with
  | ["many"] => many
  | names :: size :: most :: seconds :: program :: rest => ok ((names.splitOn ",").filter (· != "")) (size.toNat?.getD 0) (most.toNat?.getD 0) (seconds.toNat?.getD 0) program rest
  | _ => bad
tsu function filled (size : nat) -> ok (input : bytes) := ok ⟨Array.replicate size 97⟩
tsu function shown (status : nat, output : bytes, errors : bytes) -> ok (data : bytes) := ok (s!"ended {status} {output.size} {errors.size}\\n".toUTF8 ++ output ++ "|".toUTF8 ++ errors)
tsu function partly (output : bytes, errors : bytes) -> ok (data : bytes) := ok (output ++ "|".toUTF8 ++ errors)
tsu function sleeping -> ok (arguments : texts, variables : texts, input : bytes, most : nat, seconds : nat) := ok ["1"] [] .empty 10 10
tsu queue overs of nat most 9
tsu function one -> ok (data : nat) := ok 1
tsu part sleeper (path : place, to : overs.to) -> done
  sleeping
  command.run program=path
    | ended | late | tooMuch | missing | failed => one
  overs.send
    | ok | full | gone => return done

tsu main (outside : outside)
  arguments
    | err => exit status=2
  asked
    | bad => exit status=2
    | many =>
      -- More than there are threads, each with tasks of its own.
      placeOf text="/bin/sleep"
        | bad => exit status=2
      overs.open
      sleeper.spawn; sleeper.spawn; sleeper.spawn; sleeper.spawn; sleeper.spawn
      overs.receive; overs.receive; overs.receive; overs.receive; overs.receive
      overs.close
      exit status=0
  findProgram name=program
    | missing => print text="not found"; exit status=3
  command.keep
  filled
  command.run
    | late =>
      partly
      write data=data
        | ok | err => exit status=4
    | tooMuch =>
      partly
      write data=data
        | ok | err => exit status=5
    | missing => print text="missing"; exit status=6
    | failed => reasonText; print; exit status=7
  shown
  write data=data
    | err => exit status=8
  exit status=0
'''
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "app", PROGRAM, build.HEAD.replace("public section", "public import Tsunagi.Command\npublic section")); check("builds", ok and "warning" not in out, out[-2500:])
    if not ok: sys.exit(1)
    def run(*a, names="", size=0, most=10**7, seconds=10, env={}):
        return subprocess.run([d + "/app", names, str(size), str(most), str(seconds), *a], env={"PATH": "/usr/bin:/bin", **env}, stdin=subprocess.DEVNULL, capture_output=True, timeout=30)
    sh = lambda text, **k: run("sh", "-c", text, **k)
    r = sh("echo out; echo err >&2; exit 7"); check("output, errors and status", r.stdout == b"ended 7 4 4\nout\n|err\n" and r.stderr == b"", r)
    r = sh("kill -9 $$"); check("a signal", r.stdout.startswith(b"ended 265 "), r)
    both = "head -c 3000000 /dev/zero >&2; head -c 3000000 /dev/zero"
    r = sh(both); check("much, first the errors", r.stdout.startswith(b"ended 0 3000000 3000000\n"), (r.returncode, r.stdout[:50]))
    r = run("cat", size=3000000); check("3 MB through it", r.stdout.startswith(b"ended 0 3000000 0\naaa"), (r.returncode, r.stdout[:50]))
    r = sh("exec <&-; echo done", size=3000000); check("it does not read its input", r.stdout == b"ended 0 5 0\ndone\n|", r)
    r = run("env", env={"SECRET": "x", "HOME": "/h"}); check("no variables", r.stdout == b"ended 0 0 0\n|", r)
    r = run("env", names="HOME,NOT,PATH", env={"SECRET": "x", "HOME": "/h=1"}); check("two of them", r.stdout == b"ended 0 32 0\nHOME=/h=1\nPATH=/usr/bin:/bin\n|".replace(b"32", str(len("HOME=/h=1\nPATH=/usr/bin:/bin\n")).encode()), r)
    r = sh("ls /proc/self/fd | wc -l"); check("it gets nothing else that is open", r.stdout.startswith(b"ended 0 2 0\n4"), r)
    for what, text in (("too long", "exec sleep 60"), ("its output is closed", "exec >&- 2>&-; exec sleep 60"), ("only the errors are open", "exec >&-; exec sleep 60"), ("what it has started holds the output", "sleep 5 & exit 0"), ("without a pause", "while :; do echo x; done")):
        s = time.time(); r = sh(text, seconds=1); s = time.time() - s; check(f"late: {what}", r.returncode == 4 and .9 < s < 2.5, (r, s))
    for what, text in (("output", "exec yes"), ("errors", "exec yes >&2")): r = sh(text, most=100000); check(f"too much {what}", r.returncode == 5, r.returncode)
    r = sh("echo one; echo step 1 >&2; printf half; printf 'step 2' >&2; exec sleep 60", seconds=1); check("late: what it wrote until then", r.returncode == 4 and r.stdout == b"one\nhalf|step 1\nstep 2", r)
    r = sh("echo step 1 >&2; exec >&-; exec sleep 60", seconds=1); check("late: the output was closed before", r.returncode == 4 and r.stdout == b"|step 1\n", r)
    r = sh("echo out; exec 2>&- >&-; exec sleep 60", seconds=1); check("late: both were closed before", r.returncode == 4 and r.stdout == b"out\n|", r)
    r = sh("echo step 1 >&2; exec yes", most=100000); check("too much output: as much as there may be, and the errors", r.returncode == 5 and r.stdout == b"y\n" * 50000 + b"|step 1\n", (r.returncode, len(r.stdout), r.stdout[-20:]))
    r = sh("echo out; exec yes >&2", most=100000); check("too many errors: as many as there may be, and the output", r.returncode == 5 and r.stdout == b"out\n|" + b"y\n" * 50000, (r.returncode, len(r.stdout), r.stdout[:20]))
    s = time.time(); r = sh("sleep 9 > /dev/null & echo step 1 >&2; exec yes", most=100000); s = time.time() - s; check("too much, and another holds the errors: no long wait", r.returncode == 5 and len(r.stdout) == 100001 and 2.5 < s < 5, (r.returncode, len(r.stdout), s))
    r = sh("printf 12345", most=5); check("just as much", r.stdout == b"ended 0 5 0\n12345|", r); r = sh("printf 123456", most=5); check("one more", r.returncode == 5, r)
    r = run("/missing"); check("missing", r.returncode == 6, r); r = run("/etc/passwd"); check("not a program", r.returncode == 7 and b"not allowed" in r.stderr, r)
    s = time.time(); r = subprocess.run([d + "/app", "many"], timeout=30, capture_output=True); s = time.time() - s; check("five at once with four threads: to wait for a program keeps none of them busy", r.returncode == 0 and .9 < s < 1.9, (r, s))
sys.exit(failed > 0)
