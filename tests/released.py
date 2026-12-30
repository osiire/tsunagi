#!/usr/bin/env python3
"""released.py PORT: the same program made both ways, `tsuMain` and `tsu functions`, as `Tsunagi/README.md` says. Both must do what `tests/tools.py` asks of `names`, and the proofs must use only the three usual axioms."""
import os, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import build
PORT = sys.argv[1]; failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[-1500:], flush=True)
with tempfile.TemporaryDirectory() as d:
    def put(name, text): open(f"{d}/{name}", "w").write(text)
    def lake(*l): r = subprocess.run(["nice", "-n", "19", "lake", *l], cwd=d, env=build.ENV, capture_output=True, text=True); return r.returncode == 0, r.stdout + r.stderr
    put("lakefile.toml", f'name = "t"\n[[require]]\nname = "tsunagi"\npath = "{build.ROOT}"\n[[lean_lib]]\nname = "parts"\nroots = ["App", "Once", "Early"]\n' + "".join(f'[[lean_exe]]\nname = "{n}"\nroot = "{r}"\n' for n, r in (("daily", "Main"), ("released", "Released"))))
    shutil.copy(build.ROOT + "/lean-toolchain", d); app = open(build.ROOT + "/programs/Names/Main.lean").read(); assert app.count("\ntsu main\n") == 1
    # These are also names of what `tsu functions` writes, and of what it uses.
    own = "".join(f"def {n} : Nat := 0\n" for n in ("P", "W", "N", "T", "start", "runs", "sig_0", "part_0", "Does", "Same", "callAt", "live", "Needs_0", "Prog", "Env", "Released"))
    put("App.lean", app.replace("\ntsu main\n", "\n" + own + "tsu without main\ntsu main\n"))
    put("Main.lean", "module\npublic import App\npublic def main : IO UInt32 := tsuMain\n")
    put("Once.lean", "module\npublic import Tsunagi\npublic import Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu once Tsunagi.net Tsunagi.dns\n")
    put("Released.lean", "module\npublic import App\npublic import Once\nimport Tsunagi.Functions\ntsu functions\n")
    put("Early.lean", "module\npublic import App\npublic import Once\nimport Tsunagi.Functions\npublic def main : IO UInt32 := tsuMain\ntsu functions\n")
    ok, out = lake("build", "daily", "released"); check("both are built, and Lean says nothing", ok and "warning" not in out and "ℹ" not in out, out)
    if ok:
        for n in ("daily", "released"):
            os.mkdir(f"{d}/{n}"); shutil.copy(f"{d}/.lake/build/bin/{n}", f"{d}/{n}/names")
            r = subprocess.run([sys.executable, "-B", build.ROOT + "/tests/tools.py", f"{d}/{n}", "names", PORT], capture_output=True, text=True); check(f"{n}: does what it should", r.returncode == 0 and "ok  " in r.stdout, r.stdout + r.stderr)
        # In a file without `module`, so that all of `Released` can be seen.
        put("Axioms.lean", "import Released\n#print axioms Tsunagi.Core.Released.start_at\n#print axioms main\n"); ok, out = lake("env", "lean", "Axioms.lean")
        used = re.findall(r"depends on axioms: \[(.*?)\]", out, re.S); check("only the usual axioms", ok and len(used) == 2 and all(set(re.split(r",\s*", u)) <= {"propext", "Classical.choice", "Quot.sound"} for u in used), out)
    ok, out = lake("build", "Early"); check("with a `main` already it says what to do", not ok and "`tsu without main`" in out, out)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
