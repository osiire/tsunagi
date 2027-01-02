"""Builds small programs for the tests. Each gets a project of its own, which takes Tsunagi and `http` from this folder, and also
the libraries in `programs`."""
import contextlib, fcntl, os, re, shutil, subprocess, tempfile, threading, time
ROOT = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/..")
HEAD = "module\npublic import Tsunagi public import TsunagiHttp\npublic section\nopen Tsunagi\n"
ENV = {**os.environ, "PATH": f"{ROOT}/.toolchain/lean-{open(ROOT + "/lean-toolchain").read().split(":v")[1].strip()}-linux/bin:" + os.environ["PATH"], "LEAN_NUM_THREADS": "1"}
def functions(parts, text, more=""):
    """The program in two files: its parts, and `main` made of functions."""
    lines = text.split("\n"); last = max(i for i, l in enumerate(lines) if l.startswith(("import ", "public import "))) + 1
    if lines[last:last + 1] and lines[last].startswith("/-!"):
        while "-/" not in lines[last]: last += 1
        last += 1
    lines.insert(last, "tsu without main")
    return "\n".join(lines), f"module\npublic import {parts}\n{more}public import Tsunagi.Run.Once\nimport Tsunagi.Functions\ntsu functions\n"
@contextlib.contextmanager
def slot():
    """To make functions takes much memory, so only three programs at a time, of all tests together."""
    if not FUNCTIONS: yield; return
    files = [open(f"{ROOT}/.lake/slot{i}", "w") for i in range(3)]
    while True:
        for f in files:
            try: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError: continue
            try: yield
            finally: [f.close() for f in files]
            return
        time.sleep(.2)
MAIN = r"^tsu (logged )?main\b"
FUNCTIONS = bool(os.environ.get("FUNCTIONS"))
# Where the generator is, built: then all programs are made by it, with its runtime in place of that of Lean.
BOOST = os.environ.get("BOOST"); BOOST_FLAGS = os.environ.get("BOOST_FLAGS", "-O1").split()
def boost(p, to):
    open(p + "/Go.lean", "w").write(f'import Steps\nimport Main\n#eval Own.steps "{p}/main.c" "{p}/Main.lean"\n')
    path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=p, env=ENV, capture_output=True, text=True).stdout.strip()
    r = subprocess.run(["nice", "-n", "19", "lean", "Go.lean"], cwd=p, env={**ENV, "LEAN_PATH": f"{path}:{BOOST}/.lake/build/lib/lean"}, capture_output=True, text=True)
    if r.returncode or not os.path.exists(p + "/main.c"): return False, "boost: " + "\n".join(l for l in (r.stdout + r.stderr).split("\n") if not l.startswith("p_"))
    r = subprocess.run(["nice", "-n", "19", BOOST + "/cc", *BOOST_FLAGS, "-fno-strict-aliasing", "-w", "-pthread", "-o", to, p + "/main.c"], capture_output=True, text=True)
    return r.returncode == 0, "boost: " + r.stderr
def build(d, name, text, head=HEAD):
    """Makes d/NAME. Gives whether it worked, and what Lean said."""
    p = f"{d}/{name}.project"; os.makedirs(p, exist_ok=True)
    if FUNCTIONS and re.search(MAIN, text, re.M):
        parts, main = functions("Parts", head + text); open(p + "/Parts.lean", "w").write(parts); open(p + "/Main.lean", "w").write(main)
    else: open(p + "/Main.lean", "w").write(head + text)
    shutil.copy(ROOT + "/lean-toolchain", p)
    open(p + "/lakefile.toml", "w").write(f'name = "t"\n[[require]]\nname = "programs"\npath = "{ROOT}/programs"\n[[lean_lib]]\nname = "Parts"\n[[lean_exe]]\nname = "main"\nroot = "Main"\n')
    with slot(): r = subprocess.run(["nice", "-n", "19", "lake", "build", "main"], cwd=p, env=ENV, capture_output=True, text=True)
    if r.returncode == 0 and BOOST and re.search(MAIN, text, re.M): return boost(p, f"{d}/{name}")
    if r.returncode == 0: shutil.copy(p + "/.lake/build/bin/main", f"{d}/{name}")
    return r.returncode == 0, r.stdout + r.stderr
def check(d, name, text, head=HEAD):
    """Only what Lean says."""
    open(f"{d}/{name}.lean", "w").write(head + text)
    r = subprocess.run(["nice", "-n", "19", "lake", "env", "lean", f"{d}/{name}.lean"], cwd=ROOT + "/programs", env=ENV, capture_output=True, text=True)
    return r.returncode == 0, r.stdout + r.stderr
def listens(port, program, seconds=10):
    """Waits until somebody listens at `port`, without a connection, which the program would notice. Gives up if `program` has ended."""
    end = time.monotonic() + seconds; port = f":{port:04X}"
    while program.poll() is None and time.monotonic() < end:
        for f in ("/proc/net/tcp", "/proc/net/tcp6"):
            if any(l.split()[1].endswith(port) and l.split()[3] == "0A" for l in open(f).readlines()[1:]): return True
        time.sleep(.01)
    return False
made = None; lock = threading.Lock()
def names(server):
    """The variables with which a program asks the server for names at `server`, such as `127.0.0.1:5300` or `[::1]:5300`, as if `/etc/resolv.conf` said so. See names.c."""
    global made
    ip, _, port = server.rpartition(":"); ip = ip.strip("[]")
    with lock:  # many ask at once
        if not made:
            made = tempfile.TemporaryDirectory(); subprocess.run(["cc", "-shared", "-fPIC", "-O1", "-Wall", "-Werror", "-o", made.name + "/names.so", ROOT + "/tests/names.c"], check=True)
        file = f"{made.name}/{ip}"
        if not os.path.exists(file):
            with open(file, "w") as f: f.write(f"nameserver {ip}\n")
    return {"LD_PRELOAD": made.name + "/names.so", "TEST_NAMES_FILE": file, "TEST_NAMES_PORT": port}
