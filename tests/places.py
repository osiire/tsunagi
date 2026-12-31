#!/usr/bin/env python3
"""places.py: files anywhere, as whole files and at any place in them. What is replaced, who may read it, and what is refused."""
import build, os, socket, subprocess, sys, tempfile, threading
failed = 0
PROGRAM = '''tsu function readArguments (arguments : texts) -> ok (what : text, text : text, second : text, data : text) | bad :=
  match arguments with | [a, b, c, d] => ok a b c d | _ => bad
tsu function choose (what : text) -> load | save | disk | move | over | mode | in_ | connect | info | list | make | remove | rmdir | watch | space | other :=
  if what == "load" then load else
  if what == "save" then save else
  if what == "disk" then disk else
  if what == "move" then move else
  if what == "over" then over else
  if what == "mode" then mode else
  if what == "in" then in_ else
  if what == "connect" then connect else
  if what == "info" then info else
  if what == "list" then list else
  if what == "make" then make else
  if what == "remove" then remove else
  if what == "rmdir" then rmdir else
  if what == "watch" then watch else
  if what == "space" then space else other
tsu function bytesOf (data : text) -> ok (data : bytes) := ok data.toUTF8
tsu function number (data : text) -> ok (mode : nat) := ok (data.toNat?.getD 0)
tsu function count (entries : entries) -> ok (text : text) := ok (toString entries.length)
tsu function infoText (size : nat, mode : nat) -> ok (text : text) := ok s!"file {size} {mode}"
tsu main (outside : outside)
  arguments
    | err => exit status=9
  readArguments
    | bad => exit status=9
  placeOf
    | bad => write text="bad"
        | ok | err => exit status=1
  placeOf text=second path=new
    | bad => write text="bad"
        | ok | err => exit status=1
  bytesOf data=data
  choose
    | other => exit status=9
    | load =>
      loadFile
        | missing => write text="missing"
            | ok | err => exit status=1
      write data=data
        | ok | err => exit status=0
    | save =>
      saveFile
      write text="ok"
        | ok | err => exit status=0
    | disk =>
      saveToDisk
      write text="ok"
        | ok | err => exit status=0
    | move =>
      moveFile
        | taken => write text="taken"
            | ok | err => exit status=1
        | missing => write text="missing"
            | ok | err => exit status=1
    | over =>
      moveOver
        | missing => write text="missing"
            | ok | err => exit status=1
    | mode =>
      number data=second
      openData data=file
      setMode data=file
    | in_ =>
      placeIn within=path name=second
        | bad => write text="bad"
            | ok | err => exit status=1
      placeText
      write text=text
        | ok | err => exit status=0
    | connect =>
      connectLocal
    | info =>
      fileInfo
        | directory => write text="directory"
            | ok | err => exit status=0
        | other => write text="other"
            | ok | err => exit status=0
        | missing => write text="missing"
            | ok | err => exit status=1
      infoText
      write text=text
        | ok | err => exit status=0
    | list =>
      listDirectory
        | missing => write text="missing"
            | ok | err => exit status=1
      count
      write text=text
        | ok | err => exit status=0
    | make =>
      makeDirectory
        | taken => write text="taken"
            | ok | err => exit status=1
        | missing => write text="missing"
            | ok | err => exit status=1
    | remove =>
      removeFile
        | missing => write text="missing"
            | ok | err => exit status=1
    | rmdir =>
      removeDirectory
        | notEmpty => write text="notEmpty"
            | ok | err => exit status=1
        | missing => write text="missing"
            | ok | err => exit status=1
    | watch =>
      watchDirectory
        | missing => write text="missing"
            | ok | err => exit status=1
      close it=notices
    | space =>
      diskSpace
        | missing => write text="missing"
            | ok | err => exit status=1
  write text="ok"
    | ok | err => exit status=0
'''
# Each `err` says why.
wrap = "saveFile saveToDisk moveFile moveOver openData setMode connectLocal fileInfo listDirectory makeDirectory removeFile removeDirectory watchDirectory diskSpace loadFile".split(); out = []
for l in PROGRAM.split("\n"):
    out.append(l); pad = l[:len(l) - len(l.lstrip())]; op = (l.split() or [""])[0]
    if op in wrap: out += [f"{pad}  | err => {'close it=file; ' if op == 'setMode' else ''}reasonText; write text=text", f"{pad}      | ok | err => exit status=1"]
    if op == "setMode": out.append(pad + "close it=file")
    if op == "connectLocal": out.append(pad + "close it=conn")
PROGRAM = "\n".join(out)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:1500])
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "places", PROGRAM); check("builds", ok, out)
    if not ok: sys.exit(1)
    w = d + "/w"; os.makedirs(w + "/in"); os.umask(0o022); root = os.getuid() == 0
    def run(*a, cwd=w + "/in"): r = subprocess.run([d + "/places", *(list(a) + ["x"] * 4)[:4]], cwd=cwd, capture_output=True, timeout=10); return r.stdout.decode()
    def put(n, b, mode=0o644): open(f"{w}/{n}", "wb").write(b); os.chmod(f"{w}/{n}", mode)
    def mode(n): return os.stat(f"{w}/{n}").st_mode & 0o7777
    def get(n): return open(f"{w}/{n}", "rb").read()
    check("a new file is like any other", run("save", f"{w}/new", "x", "one") == "ok" and get("new") == b"one" and mode("new") == 0o644, mode("new"))
    for m in (0o755, 0o600, 0o664, 0o444):
        put("old", b"old", m); check(f"it stays {m:o}", run("disk" if m == 0o600 else "save", "../old", "x", "two") == "ok" and get("old") == b"two" and mode("old") == m, mode("old")); os.remove(w + "/old")
    put("target", b"mine"); os.symlink("target", w + "/link"); got = run("save", f"{w}/link", "x", "two"); check("a link stays one", got != "ok" and os.path.islink(w + "/link") and get("target") == b"mine", got)
    check("but is read", run("load", f"{w}/link") == "mine"); check("a directory", run("save", w + "/in", "x", "two") != "ok" and os.path.isdir(w + "/in")); check("no directory", run("save", w + "/no/x", "x", "y") != "ok")
    os.mkdir(w + "/closed", 0o500); check("a closed directory", root or "not allowed" in run("save", w + "/closed/x", "x", "y"), run("save", w + "/closed/x", "x", "y"))
    check("nothing is left behind", not [n for p, _, f in os.walk(w) for n in f if "tsunagi" in n], os.listdir(w))
    # Many at once, and somebody who reads: never a mixture.
    put("busy", b"a" * 100000); seen = set(); end = False
    def look():
        while not end: x = get("busy"); seen.add((len(x), len(set(x))))
    t = threading.Thread(target=look); t.start(); ts = [threading.Thread(target=lambda c=c: [run("save", w + "/busy", "x", c * 100000) for _ in range(20)]) for c in "bcde"]; [x.start() for x in ts]; [x.join() for x in ts]; end = True; t.join()
    check("four write the same file", seen == {(100000, 1)}, seen); check("nothing is left behind by them", not [n for n in os.listdir(w) if "tsunagi" in n], os.listdir(w))
    check("load", run("load", "../target") == "mine" and run("load", ".hidden") == "missing"); put("in/.hidden", b"h"); check("hidden", run("load", ".hidden") == "h"); check("a file of Linux", "MemTotal" in run("load", "/proc/meminfo"))
    check("what we have open is not reached", run("load", "/proc/self/fd/0") not in ("", "ok"), run("load", "/proc/self/fd/0")); check("a device", run("load", "/dev/zero") != "", ""); os.mkfifo(w + "/pipe"); check("a pipe does not stop us", run("load", w + "/pipe") != "" and run("save", w + "/pipe", "x", "y") != "ok")
    put("a", b"a"); put("b", b"b"); check("move", (run("move", "../a", "../b"), run("over", "../a", "../b"), get("b"), run("move", "../a", "../b"), run("move", "../b", f"{w}/in/c")) == ("taken", "ok", b"a", "missing", "ok") and get("in/c") == b"a")
    check("mode", run("mode", "../target", str(0o711)) == "ok" and mode("target") == 0o711 and run("mode", "/etc/passwd", "0") != "ok", oct(mode("target")))
    for n, want in (("x", "/etc/x"), ("..", "bad"), (".", "bad"), ("", "bad"), ("a/b", "bad"), (".x", "/etc/.x")): got = run("in", "/etc/", n); check(f"in a directory: {n!r}", got == want, got)
    check("in /", run("in", "/", "x") == "/x"); check("no place", run("info", "") == "bad" and run("info", "x" * 5000) == "bad")
    for n in ("/", ".", "..", "/etc", "/etc/", "../in//", "../../w/."): got = run("info", n); check(f"directory {n}", got == "directory", got)
    put("i", b"12345", 0o640); check("info", run("info", "../i") == f"file 5 {0o640}" and run("info", "../link") == "other" and run("info", "/no") == "missing" and run("info", "/dev/null") == "other", run("info", "../i"))
    check("list", run("list", "/no") == "missing" and run("list", "..") == str(len(os.listdir(w))) and int(run("list", "/")) == len(os.listdir("/")), run("list", ".."))
    check("directories", (run("make", w + "/n/"), mode("n"), run("make", w + "/n"), run("make", w + "/no/n"), run("rmdir", w), run("rmdir", w + "/n"), run("rmdir", w + "/n")) == ("ok", 0o700, "taken", "missing", "notEmpty", "ok", "missing"))
    check("remove", (run("remove", w + "/link"), os.path.exists(w + "/target"), run("remove", w + "/link"), run("remove", w + "/in")[:2] != "ok") == ("ok", True, "missing", True))
    check("watch and space", (run("watch", "/tmp"), run("watch", "/no"), run("space", "/"), run("space", "/no")) == ("ok", "missing", "ok", "missing"))
    s = socket.socket(socket.AF_UNIX); s.bind(w + "/s"); s.listen(); check("connect", run("connect", w + "/s") == "ok" and run("connect", w + "/no") != "ok" and run("connect", "/" + "x" * 200) != "ok")
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
