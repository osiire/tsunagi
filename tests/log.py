#!/usr/bin/env python3
"""log.py [NAME...]: what `Tsunagi.Log` writes: the order of the lines, slow readers and none, levels, `.log.conf`, and what a line looks like. Needs no port. With NAMEs, only these of its functions."""
import build, concurrent.futures, datetime, fcntl, json, os, re, select, signal, subprocess, sys, tempfile, time
HEAD = "module\npublic import Tsunagi public import Tsunagi.Log public import Tsunagi.Metrics public import Tsunagi.Data.Decimal\npublic section\nopen Tsunagi\n"
PROGRAM = r'''
tsu threads 4
tsu queue ends of nat most 100
tsu log spoke info "spoke" (who : nat, id : nat)
tsu counter spoken "lines of actors"
structure Order where
  number : Nat
instance : log.Shown Order := ⟨fun o => .object [("number", o.number), ("tags", .list ["a", "b\"c", .null, true])]⟩
namespace shop.order
tsu log accepted info "order accepted" (id : nat)
-- Names that the parts of `tsu log` use inside.
tsu log names info "names" (event : text, milliseconds : text, key : text, state : text, data : text)
tsu log looked debug "somebody \"looked\"" (id : nat)
tsu log odd warn "odd" (order : Order, what : text, price : Decimal, why : reason, words : texts, below : Int, address : address)
end shop.order
namespace shopping
tsu log begun debug "begun"
tsu log broken error "broken"
end shopping
-- Made twice by `tsu use`, but it is one log.
namespace shelf
tsu log empty info "empty"
tsu part look -> ok
  empty
  return ok
end shelf
tsu use shelf as cellar
tsu function first -> ok (id : nat) := ok 0
tsu function count (id : nat, total : nat) -> more (id : nat) | over := if id == total then over else more (id + 1)
tsu function pause (id : nat) -> yes | no := if id % 100 == 0 then yes else no
tsu function mode (arguments : texts) -> many (total : nat, seconds : nat) | burst (total : nat) | alone (total : nat) | odd (what : text) | levels (levels : text) | names | wait | two (total : nat) | actors (total : nat) | late :=
  let n (i : Nat) := ((arguments[i]?).bind String.toNat?).getD 0
  match arguments[0]?.getD "" with
  | "many" => many (n 1) (n 2) | "burst" => burst (n 1) | "alone" => alone (n 1) | "odd" => odd (arguments[1]?.getD "") | "levels" => levels (arguments[1]?.getD "") | "two" => two (n 1) | "names" => names | "actors" => actors (n 1) | "late" => late | _ => wait
tsu function strange -> ok (order : Order, price : Decimal, why : reason, words : texts, below : Int, address : address) := ok ⟨7⟩ 12.50 .refused ["x", "y z"] (-5) ⟨.four 0x7f000001, 80⟩
tsu function endOf (why : text) -> ok (text : text) := ok (why ++ "\n")
tsu function third (id : nat, total : nat) -> ok (id : nat) := ok ((List.range (id % 50 * 1000)).foldl (fun a _ => a) id)
tsu part actor (to : ends.to, who : nat, total : nat) -> never
  first
  repeat
    count
      | over => ends.send data=1
          | ok | full | gone => finish
    spoke
    spoken
    -- So that often nothing waits, and who writes goes to sleep just when the next line comes.
    pause
      | yes => afterMilliseconds milliseconds=1; sleepUntil
-- Logs one line while `main` sleeps.
tsu part lateOne (to : ends.to) -> never
  afterMilliseconds milliseconds=300
  sleepUntil
  spoke who=1 id=1
  after seconds=20
  sleepUntil
  ends.send data=1
    | ok | full | gone => finish
tsu part every -> ok
  shop.order.looked id=1
  shop.order.accepted id=2
  shopping.begun
  shopping.broken
  shelf.look
  cellar.look
  return ok
tsu function five -> ok (event : text, milliseconds : text, key : text, state : text, data : text) := ok "1" "2" "3" "4" "5"
tsu part lines (total : nat) -> ok
  first
  repeat
    count
      | over => return ok
    shop.order.accepted
    pause
      | yes => afterMilliseconds milliseconds=0; sleepUntil
tsu main
  arguments
    | err => exit status=9
  log.load
    | bad => endOf; write
        | ok | err => exit status=1
  mode
    | alone => first; repeat
        count
          | over => log.exitWithin status=0 seconds=3
        shop.order.accepted
    | many =>
      log.keep.spawn
      lines
      log.exitWithin status=0
    -- It logs faster than anybody can write.
    | burst =>
      log.keep.spawn
      first
      repeat
        count
          | over => break
        shop.order.accepted
      after seconds=1
      sleepUntil
      shopping.broken
      log.exit status=0
    | odd =>
      strange
      shop.order.odd
      log.exit status=0
    | names =>
      five
      shop.order.names
      log.exit status=0
    | levels =>
      log.setLevels
        | bad => endOf; write
            | ok | err => exit status=1
      every
      log.exit status=3
    -- What another thread gives back is logged where it is taken.
    | two =>
      log.keep.spawn
      first
      repeat
        count
          | over => log.exit status=0
        third id=id
        shop.order.accepted
    | actors =>
      log.keep.spawn
      ends.open
      actor.spawn who=1
      actor.spawn who=2
      actor.spawn who=3
      actor.spawn who=4
      ends.receive
      ends.receive
      ends.receive
      ends.receive
      ends.close
      metrics.page
      print
      log.exit status=0
    | late =>
      log.keep.spawn
      ends.open
      lateOne.spawn
      ends.receive
      ends.close
      exit status=0
    | wait =>
      log.keep.spawn
      repeat
        every
        after seconds=1
        sleepUntil
'''
# `tsu logged main`, values for many lines, what libraries log, and how long something took.
SHORT = r'''
namespace Tsunagi.shelf
tsu log fell warn "a book fell" (n : nat)
end Tsunagi.shelf
structure Two where
  a : Nat
instance : log.Spread Two := ⟨fun t => [("a", log.shown t.a), ("b", log.shown (t.a + 1))]⟩
tsu log both info "both" (context : log.Fields, two : Two, id : nat)
tsu log mine info "mine" (id : nat, context : log.Fields)
tsu log quiet debug "quiet" (context : log.Fields)
tsu log took info "took" (milliseconds : nat)
-- Takes a while, so that one can see when it is done.
def slow (n : Nat) : Nat := (Nat.fold 60000000 (fun i _ a => (a * 31 + i) % 1000003) n) * 2
tsu function things -> ok (context : log.Fields, two : Two, id : nat) :=
  ok (((({} : log.Fields).and "client" "old").and "level" 5).and "client" "c\nd" |>.also fun _ => [("id", 7), ("time", 1), ("x", if slow 9 == 1 then 1 else .null)]) ⟨3⟩ 9
tsu function which (arguments : texts) -> quiet | loud := if arguments.isEmpty then loud else quiet
MAIN
  things
  arguments
    | err => exit status=9
  which
    | quiet => quiet; quiet; log.exit status=0
  Tsunagi.shelf.fell n=1
  both
  mine
  now
  afterMilliseconds milliseconds=150
  sleepUntil
  elapsed
  took
  log.exit status=4
'''
failed = 0
def say(good, name, more=""):
    global failed; failed += not good; print("ok  " if good else "FAIL", name, "" if good else more, flush=True)
def run(d, *args, conf=None):
    with tempfile.TemporaryDirectory() as w:
        if conf is not None: open(w + "/.log.conf", "wb").write(conf if isinstance(conf, bytes) else conf.encode())
        r = subprocess.run([d + "/log", *map(str, args)], cwd=w, capture_output=True, timeout=30); return r.returncode, r.stdout
def names(out): return [l.split()[2] for l in out.decode().splitlines()]
STAMP = r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{3}Z"
def piped(d, mode, n, seconds, conf=None, slow=0, nonblock=False, nobody=False, late=0):
    """Gives the status, how long it took, and what came."""
    with tempfile.TemporaryDirectory() as w:
        if conf: open(w + "/.log.conf", "w").write(conf)
        r, o = os.pipe()
        if nonblock: fcntl.fcntl(o, fcntl.F_SETFL, os.O_NONBLOCK)
        t = time.time(); p = subprocess.Popen([d + "/log", mode, str(n), str(seconds)], cwd=w, stdout=o); os.close(o); got = b""
        if not nobody:
            time.sleep(late)
            while x := os.read(r, 65536): got += x; time.sleep(slow)
        try: c = p.wait(20)
        except subprocess.TimeoutExpired: p.kill(); p.wait(); c = "no end"
        os.close(r); return c, time.time() - t, got
def ids(out): return [int(m) for m in re.findall(rb"shop\.order\.accepted order accepted id=(\d+)\n", out)]
def order(d):
    n = 200000; room = "most = 100000000"; c, _, out = piped(d, "many", n, 10, room); say(c == 0 and ids(out) == list(range(1, n + 1)) and out.count(b"\n") == n, "all lines, in their order", f"{c} {len(ids(out))}")
    c, _, out = piped(d, "many", n, 20, room, slow=.001); say(c == 0 and ids(out) == list(range(1, n + 1)), "the same with a slow reader", f"{c} {len(ids(out))}")
    c, _, out = piped(d, "two", 2000, 0); say(c == 0 and ids(out) == list(range(1, 2001)), "with jobs of other threads in between", f"{c} {len(ids(out))}")
    c, out = run(d, "alone", 5000); say(c == 0 and ids(out) == list(range(1, 5001)), "without `keep`, `exit` writes", f"{c} {len(ids(out))}")
def actors(d):
    n = 20000; r = subprocess.run([d + "/log", "actors", str(n)], capture_output=True, timeout=60); l = re.findall(rb" spoke spoke who=(\d) id=(\d+)\n", r.stdout)
    say(r.returncode == 0 and r.stdout.count(b"\n") == len(l) == 4 * n and all([int(i) for w, i in l if int(w) == a] == list(range(1, n + 1)) for a in (1, 2, 3, 4)), "four actors log at once: all lines, and those of each in their order", f"{r.returncode} {len(l)}")
    say(f"spoken_total {4 * n}\n".encode() in r.stderr, "and what they count is right", r.stderr[-300:])
    for _ in range(3):
        t = time.time(); p = subprocess.Popen([d + "/log", "late"], stdout=subprocess.PIPE); here, _, _ = select.select([p.stdout], [], [], 5); t = time.time() - t; p.kill(); p.wait(); p.stdout.close()
        say(bool(here) and t < 2, "a line of an actor is written while `main` sleeps", t)
def lost(d):
    # Without `keep` nobody writes meanwhile, so all that is missing is missing at one place.
    n = 50000; c, _, out = piped(d, "alone", n, 0, "most = 100000"); l = out.decode().splitlines(); there = ids(out); gap = lambda x: re.fullmatch(STAMP + r" warn  log\.lost .* lines=(\d+)", x); at = [i for i, x in enumerate(l) if gap(x)]
    say(c == 0 and there == list(range(1, len(there) + 1)) and len(at) == 1 and len(there) + int(gap(l[at[0]])[1]) == n and at[0] == len(there), "what is lost is counted, and said where it is missing", f"{c} {len(there)} {at} {l[-2:]}")
    say(90000 < sum(len(x) + 1 for x in l[:at[0]]) <= 100000 if at else False, "`most` is kept")
    # With it, another thread writes at the same time, and lines are missing wherever it was too slow.
    c, _, out = piped(d, "burst", n, 0, "most = 100000"); l = out.decode().splitlines(); next_ = 1; right = True; gaps = 0
    for x in l[:-1]:
        if g := gap(x): next_ += int(g[1]); gaps += 1
        else: right = right and f"id={next_}" in x; next_ += 1
    say(c == 0 and right and gaps > 0 and next_ == n + 1, "the same while it is written: each gap is just where it is said", f"{c} {right} {gaps} {next_}"); say(l[-1].endswith("shopping.broken broken"), "after that it goes on", l[-1])
def stuck(d):
    c, t, _ = piped(d, "many", 20000, 2, nobody=True); say(c == 0 and 2 <= t < 5, "nobody reads: `exit` ends when its time is over", f"{c} {t}")
    # Many, and somebody reads soon: who logs is done in less than a second, and after the last piece nothing can say what is missing.
    c, t, out = piped(d, "many", 2000000, 10, nonblock=True, late=.05)
    # What stands just before `log.unsure` may have been cut off, also within its number: it would look like another line.
    there = ids(re.sub(rb"[^\n]*\n(?=[^\n]* log\.unsure )", b"", out))
    say(c == 0 and there == sorted(set(there)), "a pipe that does not wait: still in order", f"{c} {len(there)}")
    # What is missing at the end was in the last piece, and nothing came after it that could say so.
    said = sum(int(x) for x in re.findall(rb"log\.unsure .* lines=(\d+)\n", out)); gone = there[-1] - len(there)
    say(gone > 0 and said >= gone, "and at least so many as are missing are said to be", f"{gone} {said}")
def nasty(d):
    for what in ["plain", "", "日本語 ✓ ü", "a\nb\r\n2026-01-01T00:00:00.000Z error fake\t", "quote \" back \\ </script>", "\x1b[31mred\x7f\x01", "\u0080\u009b31m", "\u00a0é\u00bf", "${jndi:ldap://x/y} %n {id}", "x" * 100000]:
        c, out = run(d, "odd", what, conf="format = json"); j = json.loads(out) if out.count(b"\n") == 1 else {}
        want = {"level": "warn", "name": "shop.order.odd", "message": "odd", "order": {"number": 7, "tags": ["a", "b\"c", None, True]}, "what": what, "price": 12.5, "why": "connection refused", "words": ["x", "y z"], "below": -5, "address": "127.0.0.1:80"}
        when = datetime.datetime.fromisoformat(j.pop("time", "1970-01-01T00:00:00.000Z")); why = j.get("why"); want["why"] = why
        say(c == 0 and j == want and list(j) == list(want) and isinstance(why, str) and abs(when.timestamp() - time.time()) < 2, f"JSON: {what[:30]!r}", out[:300])
        c, out = run(d, "odd", what); text = out.decode(); m = re.fullmatch(STAMP + r' warn  shop\.order\.odd odd order=(\{.*\}) what=("(?:[^"\\]|\\.)*") price=1250e-2 why=".*" words=\["x","y z"\] below=-5 address="127\.0\.0\.1:80"\n', text)
        say(c == 0 and bool(m) and json.loads(m[2]) == what and not re.search("[\x00-\x09\x0b-\x1f\x7f-\x9f]", text) and text.count("\n") == 1, f"text: {what[:30]!r}", out[:300])
def levels(d):
    L, A, B, X, E = "shop.order.looked", "shop.order.accepted", "shopping.begun", "shopping.broken", "shelf.empty"; plain = [A, X, E, E]
    for conf, arg, want in [(None, "info", plain), (None, "trace", [L, A, B, X, E, E]), (None, "off", []), (None, "warn, shop=debug", [L, A, X]), (None, "warn,shop.order.accepted=info", [A, X]), (None, "shop=off, shop.order.looked=trace", [L, X, E, E]),
                            (None, "debug,shop=error,shop.order=info,shopping.begun=off", [A, X, E, E]), ("level = error\nformat = json\n", "shop = debug", [L, A, X, E, E])]:
        c, out = run(d, "levels", arg, conf=conf); got = [json.loads(l)["name"] for l in out.splitlines()] if conf else names(out); say(c == 3 and got == want, f"levels {arg!r}", str(got))
    c, out = run(d, "names"); say(c == 0 and out.decode().endswith(' shop.order.names names event="1" milliseconds="2" key="3" state="4" data="5"\n'), "values with names that are used inside", out)
    for arg, words in [("inof", "there is no level 'inof'. There are trace, debug"), ("info,warn", "'level' is there twice"), ("a=info,a=warn", "'level a' is there twice"), ("a..b=info", "'a..b' is not a name"), ("a=b=info", "is not like"), ("", "there is no level ''")]:
        c, out = run(d, "levels", arg); say(c == 1 and words in out.decode(), f"refused: {arg!r}", out)
def conf(d):
    for text, words in [("level = inof", "line 1: there is no level 'inof'"), ("# x\n\nformat = xml", "line 3: there is no format 'xml'"), ("levle = info", "line 1: there is no setting 'levle'"), ("info", "line 1: this is not like"), ("level a b = info", "there is no setting 'level a b'"),
                        ("most = 5", "'most' must be"), ("most = many", "'many' is not a number"), ("level = info\nlevel = info", "line 2: 'level' is there twice"), ("level x = info\nlevel x = warn", "line 2: 'level x' is there twice"), ("level .x = info", "'.x' is not a name"), (b"level = \xff", "not UTF-8")]:
        c, out = run(d, "alone", 1, conf=text); say(c == 1 and out.startswith(b".log.conf: ") and words in out.decode(), f"a mistake in the file: {text!r}", out)
    good = "# comment\r\n\r\n  format=json  \r\nmost = 2000\r\nlevel\t= off\r\nlevel   shop.order.accepted =info\r\n"
    c, out = run(d, "alone", 1, conf=good); say(c == 0 and out.count(b"\n") == 1 and json.loads(out)["id"] == 1, "a file with all that there is", out)
def renew(d):
    with tempfile.TemporaryDirectory() as w, open(w + "/out", "wb") as o:
        f = w + "/.log.conf"; p = subprocess.Popen([d + "/log", "wait"], cwd=w, stdout=o); out = lambda: open(w + "/out").read()
        def put(text): open(f + ".new", "w").write(text); os.rename(f + ".new", f)
        def wait(words, more=13):
            end = time.time() + more
            while words not in out() and time.time() < end: time.sleep(.1)
            return words in out()
        try:
            time.sleep(.5); put("level = debug\nformat = json\n"); say("shop.order.looked" not in out() and wait('"name":"log.renewed"'), "a new file is seen"); say(wait('"name":"shop.order.looked"', 2), "and used", out()[-300:])
            put("level = nothing\n"); say(wait('"name":"log.notRenewed","message":"there is a mistake in .log.conf, so the settings from before stay","why":".log.conf: line 1: there is no level'), "a mistake in it is said")
            # Long enough for another look.
            time.sleep(11); l = [json.loads(x) for x in out().splitlines() if x[:1] == "{"]; last = [x["name"] for x in l]
            say("shop.order.looked" in last[-12:] and last.count("log.notRenewed") == 1 and p.poll() is None, "once, and the old ones stay", str(last[-12:]))
            times = [datetime.datetime.fromisoformat(x["time"]).timestamp() for x in l]; say(times == sorted(times) and abs(times[-1] - time.time()) < 3, "the time goes on", l[-1]["time"])
        finally: p.kill(); p.wait()
def gone(d):
    with tempfile.TemporaryDirectory() as w, open(w + "/out", "wb") as o:
        open(w + "/.log.conf", "w").write("level = debug"); p = subprocess.Popen([d + "/log", "wait"], cwd=w, stdout=o)
        try: time.sleep(1); os.remove(w + "/.log.conf"); time.sleep(12); last = names(open(w + "/out", "rb").read())[-12:]; say(p.poll() is None and "shop.order.looked" in last, "the file is taken away: all stays", str(last))
        finally: p.kill(); p.wait()
def short(d):
    def run(*args, conf=None, name="short"):
        with tempfile.TemporaryDirectory() as w:
            if conf: open(w + "/.log.conf", "w").write(conf)
            r = subprocess.run([d + "/" + name, *args], cwd=w, capture_output=True, text=True, timeout=30); return r.returncode, r.stdout, r.stderr
    c, out, err = run(conf="format = json"); l = [json.loads(x, object_pairs_hook=lambda p: p) for x in out.splitlines()]; rest = [x[3:] for x in l]
    say(c == 4 and [dict(x)["name"] for x in l] == ["shelf.fell", "both", "mine", "took"], "`tsu logged main` writes all, and libraries log too", (c, out, err))
    say(rest[1] == [("message", "both"), ("level_", 5), ("client", "c\nd"), ("time_", 1), ("x", None), ("a", 3), ("b", 4), ("id", 9)], "values for many lines: each as one of its own, none twice, and the line's own count", rest[1])
    say(rest[2] == [("message", "mine"), ("id", 9), ("level_", 5), ("client", "c\nd"), ("time_", 1), ("x", None)], "in the order of the declaration", rest[2]); 
    at = [datetime.datetime.fromisoformat(dict(x)["time"]).timestamp() for x in l]; say(at[1] - at[0] > .08 and at[2] - at[1] < (at[1] - at[0]) / 4 and not err, "they are made once", at)
    ms = dict(l[3])["milliseconds"]; say(150 <= ms < 1000, "`elapsed`", ms)
    t = time.time(); c, out, err = run("quiet"); t = time.time() - t; say((c, out, err) == (0, "", "") and t < (at[1] - at[0]) / 2, "nothing is made for a line that is switched off", (c, out, err, t, at))
    c, out, err = run(conf="level = inof"); say(c == 2 and re.fullmatch(STAMP + r" error log\.cannotStart cannot start why=\"\.log\.conf: line 1: there is no level 'inof'.*\"\n", out) and not err, "a mistake in the file: `tsu logged main` says it in the log", (c, out, err))
    c, out, err = run(name="plain"); say(c == 4 and "shelf.fell" not in out and len(out.splitlines()) == 3 and not err, "without a log in the program, that of libraries is thrown away", (c, out, err))
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            built = list(pool.map(lambda p: build.build(d, *p, HEAD), [("log", PROGRAM), ("short", SHORT.replace("MAIN", "tsu logged main")), ("plain", SHORT.replace("MAIN", "tsu main"))]))
        for ok, out in built:
            if not ok or "warning" in out: print("FAIL builds", out); sys.exit(1)
        # They mostly wait, so they run together.
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            for j in [pool.submit(f, d) for f in (order, actors, lost, stuck, nasty, levels, conf, renew, gone, short) if not sys.argv[1:] or f.__name__ in sys.argv[1:]]: j.result()
    print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
