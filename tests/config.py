#!/usr/bin/env python3
"""config.py: what `Tsunagi.Config` makes of a file, of the environment and of what the `structure` says, and what it says of mistakes. Needs no port."""
import build, os, subprocess, sys, tempfile
HEAD = "module\npublic import Tsunagi public import Tsunagi.Config\n@[expose] public section\nopen Tsunagi\n"
PROGRAM = r'''
inductive Mode | fast | safe
  deriving DecidableEq
instance : config.Setting Mode := config.oneOf [("fast", .fast), ("safe", .safe)]
structure Database where
  /-- Who we are. -/
  user : String
  password : Secret
  most : Nat := 10
  /-- Hangs on another one. -/
  spare : Nat := most * 2
structure Big extends Database where
  most := 60
structure Config where
  /-- Where we listen.
  Two lines. -/
  port : Port := 8080
  timeout : Duration := .seconds 10
  mostBytes : Size := .mega 16
  mode : Mode := .safe
  tags : List String := ["a", "b"]
  proxy : Option Address := none
  below : Int := -5
  price : Decimal := 1.50
  on : Bool := true
  database : Database
  -- What the outer one says counts before what the inner one does.
  other : Big := { user := "x", password := ⟨"inside"⟩, most := 7 }
def wrong (c : Config) : List String := if c.database.most > 100 then ["too many", "far too many"] else []
tsu config settings of Config file ".shop.conf" environment "SHOP" check wrong
def shown (c : Config) : String := "\n".intercalate [s!"port={c.port.number}", s!"timeout={c.timeout.milliseconds}", s!"seconds={c.timeout.wholeSeconds}", s!"mostBytes={c.mostBytes.bytes}", s!"mode={if c.mode = .fast then "fast" else "safe"}", s!"tags={"|".intercalate c.tags}",
  s!"proxy={(c.proxy.map (·.text)).getD "none"}", s!"below={c.below}", s!"price={c.price.text}", s!"on={c.on}", s!"user={c.database.user}", s!"password={c.database.password.reveal}", s!"most={c.database.most}", s!"spare={c.database.spare}",
  s!"other={c.other.user} {c.other.password.reveal} {c.other.most} {c.other.spare}"] ++ "\n"
tsu function show_ (config : Config) -> ok (text : text) := ok (shown config)
tsu function lines (why : text) -> ok (text : text) := ok (why.replace "; " "\n" ++ "\n")
tsu function mode (arguments : texts) -> sample | own | at_ (text : text) := match arguments with | ["sample"] => sample | [s] => at_ s | _ => own
tsu part tell_ (config : Config) -> never
  show_
  print
  exit status=0
tsu part fail (why : text) -> never
  lines
  print
  exit status=2
tsu main (outside : outside)
  arguments
    | err => exit status=9
  mode
    | sample => settings.sample; print; exit status=0
    | at_ =>
      placeOf
        | bad => exit status=9
      settings.loadFrom
        | bad => fail
      tell_
  settings.load
    | bad => fail
  tell_
'''
SAMPLE = """# Where we listen.
# Two lines.
#port = 8080
#timeout = 10s
#mostBytes = 16MB
#mode = safe
#tags = a, b
#proxy =
#below = -5
#price = 1.50
#on = true

# Who we are.
database.user =
database.password =
#database.most = 10

# Hangs on another one.
#database.spare = 20

"""
failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500])
NEEDED = "database.user = ann\ndatabase.password = hunter2\n"
PLAIN = dict(port="8080", timeout="10000", seconds="10", mostBytes="16000000", mode="safe", tags="a|b", proxy="none", below="-5", price="1.50", on="true", user="ann", password="hunter2", most="10", spare="20", other="x inside 7 14")
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "config", PROGRAM, HEAD)
    if not ok: print("FAIL it builds", out); sys.exit(1)
    def run(file=None, *arguments, name=".shop.conf", **env):
        p = f"{d}/{name}"
        if os.path.exists(p): os.remove(p)
        if file is not None: open(p, "wb").write(file if isinstance(file, bytes) else file.encode())
        r = subprocess.run([d + "/config", *arguments], cwd=d, env=env, capture_output=True, text=True, timeout=10); return r.returncode, r.stderr
    def good(what, file, change={}, **env):
        code, out = run(file, **env); got = dict(l.split("=", 1) for l in out.splitlines() if "=" in l); check(what, code == 0 and got == {**PLAIN, **change}, out)
    def bad(what, file, *lines, **env):
        code, out = run(file, **env); check(what, code == 2 and out.splitlines() == list(lines), out)
    good("only what is needed", NEEDED)
    good("all from the environment, and no file", None, SHOP_DATABASE_USER="ann", SHOP_DATABASE_PASSWORD="hunter2")
    good("the environment before the file", NEEDED + "port = 81\n", dict(port="82"), SHOP_PORT="82")
    good("the file before the structure", NEEDED + "port = 81\n", dict(port="81"))
    good("a capital letter in a name", NEEDED, dict(mostBytes="5"), SHOP_MOST_BYTES="5B")
    good("each type", NEEDED + "timeout=1500ms\nmostBytes = 3 MiB\nmode=fast\ntags = x , y z\nproxy = [::1]:90\nbelow=7\nprice=-2.250\non=false\n",
        dict(timeout="1500", seconds="2", mostBytes="3145728", mode="fast", tags="x|y z", proxy="[::1]:90", below="7", price="-2.250", on="false"))
    for text, n in dict(ms=1, s=1000, m=60000, h=3600000, d=86400000).items(): good("a time in " + text, NEEDED + f"timeout = 2{text}", dict(timeout=str(2 * n), seconds=str((2 * n + 999) // 1000)))
    for text, n in dict(B=1, kB=1000, MB=10**6, GB=10**9, KiB=1024, MiB=1024**2, GiB=1024**3).items(): good("a size in " + text, NEEDED + f"mostBytes = 2{text}", dict(mostBytes=str(2 * n)))
    good("one that hangs on another", NEEDED + "database.most = 4", dict(most="4", spare="8"))
    good("one that no longer hangs on it", NEEDED + "database.most = 4\ndatabase.spare = 1", dict(most="4", spare="1"))
    good("a part of an inner structure", NEEDED + "other.user = y", dict(other="y inside 7 14"))
    good("signs in a value, comments, spaces, and lines from Windows", "# a = b\r\n\r\n  database.user=ann  \r\ndatabase.password = a=b#c; d\r\n", dict(password="a=b#c; d"))
    bad("nothing at all", None, *[f"'database.{n}' is missing. Write it into .shop.conf, or set SHOP_DATABASE_{n.upper()}" for n in ("user", "password")])
    bad("all mistakes at once", NEEDED + "port = 65536\nprt = 3\nhunter2\ntimeout = 10\nport=1\nmode=x\ntags = a,,b\nproxy=\nuser = 3\nelsewhere = 1\ndatabase.most = q",
        ".shop.conf line 5: this is not like `name = value`", ".shop.conf line 7: 'port' is there already, in .shop.conf line 3", ".shop.conf line 4: there is no setting 'prt'. Is it 'port'?",
        ".shop.conf line 11: there is no setting 'user'. Is it 'database.user' or 'other.user'?",
        ".shop.conf line 12: there is no setting 'elsewhere'. There are port, timeout, mostBytes, mode, tags, proxy, below, price, on, database.user, database.password, database.most, database.spare, other.user, other.password, other.most, other.spare",
        ".shop.conf line 3: 'port': '65536' is not a port, which is from 1 to 65535", ".shop.conf line 6: 'timeout': '10' needs a unit behind the number: ms, s, m, h, d", ".shop.conf line 8: 'mode': there is no 'x' here. There are fast, safe",
        ".shop.conf line 9: 'tags': there is nothing between two `,`", ".shop.conf line 10: 'proxy' has no value", ".shop.conf line 13: 'database.most': 'q' is not a number")
    bad("a mistake in the environment", NEEDED, "SHOP_PORT: '0' is not a port, which is from 1 to 65535", "SHOP_MODE has no value", SHOP_PORT="0", SHOP_MODE="")
    for value, what in (("port=8_0", "'8_0' is not a port, which is from 1 to 65535"), ("on=yes", "there is no 'yes' here. There are true, false"), ("below=--1", "'--1' is not a whole number"), ("mostBytes=16mb", "'16mb' needs a unit behind the number: B, kB, MB, GB, KiB, MiB, GiB"), ("timeout=s", "'s' is not a time such as 10s"), ("proxy=here:1", "'here:1' is not an address such as 127.0.0.1:80 or [::1]:80"), ("price=1,5", "'1,5' is not a number")):
        bad("not " + value, NEEDED + value, f".shop.conf line 3: '{value.split('=')[0]}': {what}")
    bad("what `check` says", NEEDED + "database.most = 101", "too many", "far too many")
    bad("no text", NEEDED.encode() + b"port = \xff", ".shop.conf is not UTF-8", *[f"'database.{n}' is missing. Write it into .shop.conf, or set SHOP_DATABASE_{n.upper()}" for n in ("user", "password")])
    code, out = run("hunter2\nhunter2 x = 1\nhunter2/+==\ndatabase.password=hunter2\ndatabase.password=hunter2\n"); check("a secret is in no mistake", code == 2 and "hunter2" not in out and len(out.splitlines()) == 5, out)
    code, out = run(None, "sample"); check("the sample", code == 0 and out.startswith(SAMPLE) and "#other.most = 7\n" in out and "inside" not in out, out)
    # What is a comment in it is what holds without it.
    good("the sample as a file", out.replace("database.user =", "database.user = ann").replace("database.password =", "database.password = hunter2", 1))
    code, all_ = run("\n".join(l[1:] if l.startswith("#") and l[1:2] != " " and not l.endswith("=") else l for l in out.replace("database.user =", "database.user = ann").replace("database.password =", "database.password = hunter2", 1).splitlines()))
    check("the sample without the `#`", code == 0 and dict(l.split("=", 1) for l in all_.splitlines()) == PLAIN, all_)
    code, out = run(NEEDED + "port = 83", d + "/shop.conf", name="shop.conf"); check("a file at another place", code == 0 and "port=83\n" in out, out)
    code, out = run(None, d + "/none.conf"); check("a file that was named and is not there", code == 2 and out == f"there is no {d}/none.conf\n", out)
    os.mkdir(d + "/dir"); code, out = run(None, d + "/dir"); check("a directory in its place", code == 2 and "cannot be read" in out, out)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
