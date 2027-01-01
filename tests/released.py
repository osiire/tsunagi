#!/usr/bin/env python3
"""released.py PORT: the same program made both ways, `tsu graph` and `tsu functions`, as `Tsunagi/README.md` says. Both must do what `tests/tools.py` asks of `names`, and the proofs must use only the three usual axioms."""
import os, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import build
PORT = sys.argv[1]; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
with tempfile.TemporaryDirectory() as d:
    def put(name, text): open(f"{d}/{name}", "w").write(text)
    def lake(*l): r = subprocess.run(["nice", "-n", "19", "lake", *l], cwd=d, env=build.ENV, capture_output=True, text=True); return r.returncode == 0, r.stdout + r.stderr
    put("lakefile.toml", f'name = "t"\n[[require]]\nname = "tsunagi"\npath = "{build.ROOT}"\n[[lean_lib]]\nname = "parts"\nroots = ["App", "Once", "Two", "Small", "Has", "SmallOnce", "Begins", "BeginsGraph", "Whole", "WholeGraph", "Bare", "Side1", "Side2", "Side3", "Sides", "None"]\n' + "".join(f'[[lean_exe]]\nname = "{n}"\nroot = "{r}"\n' for n, r in (("daily", "Main"), ("released", "Released"), ("small", "SmallReleased"), ("sided", "Sided"))))
    shutil.copy(build.ROOT + "/lean-toolchain", d); app = open(build.ROOT + "/programs/Names/Main.lean").read(); assert app.count("\ntsu main\n") == 1
    # These are also names of what `tsu functions` writes, and of what it uses.
    own = "".join(f"def {n} : Nat := 0\n" for n in ("P", "W", "N", "T", "start", "runs", "sig_0", "part_0", "Does", "Same", "callAt", "live", "Needs_0", "Prog", "Env", "Released"))
    put("App.lean", app.replace("\ntsu main\n", "\n" + own + "tsu without main\ntsu main\n"))
    put("Main.lean", "module\npublic import App\ntsu graph\n")
    put("Once.lean", "module\npublic import Tsunagi\npublic import Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu once Tsunagi.net Tsunagi.dns\n")
    put("Released.lean", "module\npublic import App\npublic import Once\nimport Tsunagi.Functions\ntsu functions\n")
    put("Two.lean", "module\npublic import App\npublic import Once\nimport Tsunagi.Functions\ntsu graph\ntsu functions\n")
    # The same in three files that do not take each other. Nobody has made the parts of the libraries for them, so they are divided too.
    for i in (1, 2, 3): put(f"Side{i}.lean", f"module\npublic import App\npublic import Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu once {i} of 3\n")
    put("Sided.lean", "module\npublic import App\npublic import Side1\npublic import Side2\npublic import Side3\nimport Tsunagi.Functions\ntsu functions\n")
    put("Sides.lean", "import Side1\nimport Side2\nimport Side3\nimport Tsunagi.Functions\nopen Lean in\nrun_cmd for m in Tsunagi.Fun.madeOnce.getState (← getEnv) do if m.space.startsWith \"Once_of_\" then for (n, _) in m.parts do IO.println s!\"{m.space} has {n}\"\n")
    put("None.lean", "module\npublic import App\npublic import Once\npublic import Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu once 4 of 3\n")
    # How parts are divided that call each other: `both` needs those of two groups, so it is in none.
    put("Calls.lean", "module\npublic import Tsunagi\nimport Tsunagi.Functions\npublic section\nopen Tsunagi\n" + "".join(f"tsu part {n} -> ok\n" + "".join(f"  {c}\n" for c in calls) + "  return ok\n" for n, calls in
        (("a", []), ("b", ["a"]), ("c", ["a", "b"]), ("p", []), ("q", ["p"]), ("both", ["c", "q"]))) + "open Lean in\nrun_cmd IO.println (repr ((Tsunagi.Fun.groupsOf 2 ((← Tsunagi.Core.known).filter fun i => !i.name.startsWith \"Tsunagi.\") fun _ => false).map (·.mergeSort)))\n")
    # More outcomes than there are functions for, a library with a name of Tsunagi itself, a loop that would need 150 MB of the stack if C did not go round, and a queue of a library that only a part has which nobody uses.
    many = 27; put("Small.lean", "module\npublic import Tsunagi\npublic section\nopen Tsunagi\nnamespace file\ntsu function start -> ok (left : nat) := ok 5000000\ntsu part load -> ok (left : nat)\n  start\n  return ok\ntsu queue box of nat most 1\ntsu part unused -> done\n  box.open\n  box.close\n  return done\nend file\n"
        "tsu function less (left : nat) -> more (left : nat) | done := match left with | 0 => done | n + 1 => more n\n"
        f"tsu function way (n : nat) -> {' | '.join(f'o{i}' for i in range(many))} := match n with {' '.join(f'| {i} => o{i}' for i in range(many - 1))} | _ => o{many - 1}\n"
        "tsu without main\ntsu main\n  file.load\n  repeat\n    less\n      | done => break\n  way n=25\n" + "".join(f"    | o{i} => exit status={i}\n" for i in range(many)))
    put("SmallOnce.lean", "module\npublic import Small\npublic import Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu once file\n")
    put("SmallReleased.lean", "module\npublic import SmallOnce\nimport Tsunagi.Functions\ntsu functions\n")
    put("Has.lean", 'module\npublic import Tsunagi\ninitialize IO.println "early"\n')
    put("Begins.lean", "module\npublic import Small\npublic import Has\npublic import Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu functions\n"); put("BeginsGraph.lean", "module\npublic import Small\npublic import Has\ntsu graph\n")
    put("Whole.lean", "import Small\nimport Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu functions\n"); put("WholeGraph.lean", "import Small\ntsu graph\n")
    put("Bare.lean", "module\npublic import Small\nimport Tsunagi.Functions\ntsu functions\n")
    ok, out = lake("build", "daily", "released", "sided"); check("all are built, and Lean says nothing", ok and "warning" not in out and "ℹ" not in out, out)
    if ok:
        for n in ("daily", "released", "sided"):
            os.mkdir(f"{d}/{n}"); shutil.copy(f"{d}/.lake/build/bin/{n}", f"{d}/{n}/names")
            r = subprocess.run([sys.executable, "-B", build.ROOT + "/tests/tools.py", f"{d}/{n}", "names", PORT], capture_output=True, text=True); check(f"{n}: does what it should", r.returncode == 0 and "ok  " in r.stdout, r.stdout + r.stderr)
        # In a file without `module`, so that all of `Released` can be seen.
        put("Axioms.lean", "import Released\n#print axioms Tsunagi.Core.Released.start_at\n#print axioms main\n"); ok, out = lake("env", "lean", "Axioms.lean")
        used = re.findall(r"depends on axioms: \[(.*?)\]", out, re.S); check("only the usual axioms", ok and len(used) == 2 and all(set(re.split(r",\s*", u)) <= {"propext", "Classical.choice", "Quot.sound"} for u in used), out)
        ok, out = lake("env", "lean", "Sides.lean"); has = re.findall(r"^(Once_of_Side\d) has (\S+)$", out, re.M); names = [n for _, n in has]
        check("three files have parts each, and none has one of another", ok and len({s for s, _ in has}) == 3 and len(names) == len(set(names)) and "main" not in names, out)
    ok, out = lake("env", "lean", "Calls.lean"); check("parts that call each other stay together", ok and '#[["a", "b", "c"], ["p", "q"]]' in out, out)
    ok, out = lake("build", "small"); check("many outcomes, and a library named `file`", ok and "warning" not in out, out)
    if ok:
        r = subprocess.run([f"{d}/.lake/build/bin/small"], capture_output=True, text=True)
        pid = os.posix_spawn(f"{d}/.lake/build/bin/small", ["small"], os.environ); _, status, used = os.wait4(pid, 0); most = used.ru_maxrss
        check("a long loop needs no memory", r.returncode == 25 and os.waitstatus_to_exitcode(status) == 25 and most < 60000, f"{r.returncode} {r.stderr} {most} KB")
    for n, name, words in (("Two", "with a `main` already it says what to do", "`tsu without main`"), ("Begins", "an `initialize` beside the program", "the file Has has an `initialize`"), ("BeginsGraph", "the same with `tsu graph`", "the file Has has an `initialize`"),
                           ("Whole", "without `module`", "write `module`"), ("WholeGraph", "the same with `tsu graph`", "write `module`"), ("None", "a group that there is not", "write a number from 1 to 3"), ("Bare", "without `Tsunagi.Run.Once`", "write `public import Tsunagi.Run.Once`")):
        ok, out = lake("build", n); check(name, not ok and words in out, out)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
