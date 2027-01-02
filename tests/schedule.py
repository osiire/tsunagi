#!/usr/bin/env python3
"""schedule.py: `Tsunagi.Schedule`. The times of many plans, against a calculation of Python's own; texts that are no plan; what is done when the clock is set; and a program with jobs. Needs no port."""
import build, concurrent.futures, datetime, random, re, subprocess, sys, tempfile, textwrap, time
HEAD = "module\npublic import Tsunagi public import Tsunagi.Schedule\npublic section\nopen Tsunagi\n"
UTC = datetime.timezone.utc; MIN = 60000
failed = 0
def say(good, name, more=""):
    global failed; failed += not good; print("ok  " if good else "FAIL", name, "" if good else more, flush=True)
def field(s, low, high):
    out = set()
    for p in s.split(","):
        r, _, step = p.partition("/"); a, b = (low, high) if r == "*" else map(int, r.split("-")) if "-" in r else (int(r), int(r)); out |= set(range(a, b + 1, int(step or 1)))
    return out
def after(plan, ms, most=9 * 366):
    """The first time after `ms`, found by looking at each day."""
    m, h, d, mo, w, away = plan; sign = -1 if away[:1] == "-" else 1; off = sign * (int(away[1:3]) * 60 + int(away[4:6])) if away else 0
    start = datetime.datetime.fromtimestamp(ms // MIN * 60, UTC) + datetime.timedelta(minutes=off); day = start.date()
    M, H, Mo, W = sorted(field(m, 0, 59)), sorted(field(h, 0, 23)), field(mo, 1, 12), {x % 7 for x in field(w, 0, 7)}
    last = "L" in d.split(","); D = field(",".join(x for x in d.split(",") if x != "L"), 1, 31) if d != "L" else set()
    for _ in range(most):
        a = day.day in D or last and (day + datetime.timedelta(1)).day == 1; b = day.isoweekday() % 7 in W
        if day.month in Mo and ((a or b) if d[0] != "*" and w[0] != "*" else (a and b)):
            for hh in H:
                for mm in M:
                    t = datetime.datetime(day.year, day.month, day.day, hh, mm, tzinfo=UTC)
                    if t > start: return int((t - datetime.timedelta(minutes=off)).timestamp()) * 1000
        day += datetime.timedelta(1)
def times(d):
    r = random.Random(7); cases = []
    def one(low, high):
        a, b = sorted((r.randint(low, high), r.randint(low, high)))
        return r.choice(["*", "*", str(a), f"{a}-{b}", f"{a},{b}", f"*/{r.randint(1, high - low)}", f"{a}-{b}/{r.randint(1, 5)}"])
    while len(cases) < 300:
        p = (one(0, 59), one(0, 23), r.choice([one(1, 31), one(1, 28), "L", "1,L"]), one(1, 12), one(0, 7), r.choice(["", "+09:00", "-05:30", "+14:00"]))
        ms = r.randint(10 ** 11, 45 * 10 ** 11); want = after(p, ms)
        # Exactly at a time the next one is asked for.
        if want: cases += [(p, ms, want), (p, want, after(p, want))]
    cases = [c for c in cases if c[2]]
    cases += [(("0", "0", "29", "2", "*", ""), 4_102_444_800_000 - 366 * 86400000 * 3, None)]
    cases[-1] = (*cases[-1][:2], after(*cases[-1][:2]))
    q = lambda p: '"' + " ".join(x for x in p if x) + '"'
    body = "def cases : List (String × Nat × Nat) := [" + ",\n".join(f"({q(p)}, {ms}, {w})" for p, ms, w in cases) + "]\n"
    body += '#eval cases.filter fun (p, ms, want) => match schedule.Plan.read p with | .ok p => p.next ms != some want | .error _ => true\n'
    # Names stand for numbers, and Sunday is at both ends of the week.
    same = [("0 9 * * mon-fri", "0 9 * * 1-5"), ("0 9 * JAN,dec 7", "0 9 * 1,12 0"), ("0 9 * * fri-sun", "0 9 * * 5,6,0"), ("  0   9 * * *  ", "0 9 * * *")]
    body += "#eval [" + ", ".join(f'("{a}", "{b}")' for a, b in same) + '].filter fun (a, b) => match schedule.Plan.read a, schedule.Plan.read b with | .ok a, .ok b => a.next 1700000000000 != b.next 1700000000000 || a.next 1800000000000 != b.next 1800000000000 | _, _ => true\n'
    T = 1_800_000_000_000 # 2027-01-15T08:00Z
    every = [("every 10s", T + 1, T + 10000), ("every 15m", T, T + 15 * MIN), ("every 1d", T, T + 16 * 60 * MIN), ("every 1d +09:00", T, T + 7 * 60 * MIN)]
    body += "#eval [" + ", ".join(f'("{p}", {a}, {b})' for p, a, b in every) + '].filter fun (p, ms, want) => match schedule.Plan.read p with | .ok p => p.next ms != some want | .error _ => true\n'
    # On time, early, three times missed, set back a little and a lot, and far ahead.
    h = 60 * MIN
    steps = [(T, T + h, f".run 0, {T + h}"), (T, T + 5000, f".wait 30000, {T}"), (T, T + h - 7, f".wait 7, {T}"), (T, T + 3 * h + 5, f".run {2 * h + 5}, {T + 3 * h + 5}"),
             (T + h + 2, T + h - 50, f".wait 30000, {T + h + 2}"), (T + 1000 * h, T + 1, f".wait 30000, {T + 1}")]
    body += "#eval [" + ", ".join(f"({a}, {b}, ({w}))" for a, b, w in steps) + '].filter fun (x : Nat × Nat × schedule.Step × Nat) => match schedule.Plan.read "0 * * * *" with | .ok p => decide (p.step x.1 x.2.1 ≠ x.2.2) | .error _ => true\n'
    ok, out = build.check(d, "Times", body, HEAD.replace("public section", "public meta import Tsunagi.Schedule\npublic section")); say(ok and re.findall(r"\[.*\]", out) == ["[]"] * 4, f"{len(cases)} times, names, `every`, and the clock", out[:1500])
def wrong(d):
    bad = ["", "* * * *", "* * * * * *", "@daily", "60 * * * *", "* 24 * * *", "* * 0 * *", "* * 32 * *", "* * * 13 *", "* * * * 8", "5-1 * * * *", "*/0 * * * *", "*/60 * * * *", "5/10 * * * *", "1,,2 * * * *", "1-2-3 * * * *", "-1 * * * *", "0 0 ? * *", "0 0 31 2,4 *", "0 0 5L * *",
           "* * * foo *", "0 3 * * * +9", "0 3 * * * +15:00", "0 3 * * * +09:60", "0 3 * * * JST", "every", "every 0s", "every 10", "every 1.5h", "every -1s", "every 10s 5m", "１ * * * *"]
    ok, out = build.check(d, "Wrong", "#eval [" + ", ".join(f'"{b}"' for b in bad) + "].filter fun s => match schedule.Plan.read s with | .ok _ => true | .error why => why.isEmpty\n", HEAD); say(ok and "[]" in out, "texts that are no plan", out)
PROGRAM = r'''
structure Config where
  often : schedule.Plan := plan! "every 1s"
tsu config settings of Config file ".s.conf" environment "S"
tsu log ran info "ran" (what : text, n : nat)
tsu cell count : nat := 0
tsu function more -> ok (n : nat) writes count := ok (count + 1) (count + 1)
tsu schedule often (config : Config) at config.often
  more
  ran what="often"
-- Longer than from one time to the next.
tsu schedule slow at "every 1s"
  ran what="slow begins" n=0
  afterMilliseconds milliseconds=1500
  sleepUntil
  ran what="slow ends" n=0
namespace shop
tsu cell times : nat := 0
tsu function again -> ok (n : nat) writes times := ok (times + 1) (times + 1)
/-- Its time does not come while the test runs. -/
tsu schedule rare at "0 0 29 2 *"
  again
  ran what="rare"
end shop
tsu use shop as store
tsu log over info "over" (jobs : nat)
tsu function mode (arguments : texts) -> times | drain | late := match arguments[0]? with | some "times" => times | some "drain" => drain | _ => late
tsu logged main
  arguments
    | err => exit status=9
  settings.load
    | bad => log.cannotStart; log.exit status=2
  mode
    | times =>
      often.keep.spawn
      shop.rare.keep.spawn
      store.rare.keep.spawn
      afterMilliseconds milliseconds=300
      sleepUntil
      store.rare.runNow
      afterMilliseconds milliseconds=4000
      sleepUntil
      log.exit status=0
    | drain =>
      slow.keep.spawn
      afterMilliseconds milliseconds=5000
      sleepUntil
      schedule.drain seconds=5
        | late => over; log.exit status=3
      afterMilliseconds milliseconds=2500
      sleepUntil
      over jobs=0
      log.exit status=0
    | late =>
      slow.keep.spawn
      slow.runNow
      afterMilliseconds milliseconds=200
      sleepUntil
      schedule.drain seconds=0
        | late => over; log.exit status=3
      log.exit status=0
'''
# The example of the README, word for word but for its plan, as it stands there.
SHARED = textwrap.dedent(open(build.ROOT + "/Tsunagi/README.md").read().split("whoever does it has a token meanwhile:\n\n")[1].split("\n- **The job")[0])
TURN = '''
tsu function line (what : text, day : text) -> ok (text : text) := ok s!"{what} {day}\\n"
tsu function yesterday -> ok (day : text) := ok "yesterday"
tsu part report (day : text) -> done
  line what="begins"; print
  afterMilliseconds milliseconds=1500
  sleepUntil
  line what="ends"; print
  return done
''' + SHARED.replace('"0 3 * * *"', '"every 1s"') + '''
tsu part asker (day : text) -> done
  reportNow
    | done => line what="200"; print; return done
    | busy => line what="409"; print; return done
tsu main
  asker.spawn day="a"
  afterMilliseconds milliseconds=100
  sleepUntil
  nightly.keep.spawn
  asker.spawn day="b"
  afterMilliseconds milliseconds=2200
  sleepUntil
  schedule.drain seconds=5
    | late => exit status=3
  exit status=0
'''
def turns(d):
    ok, out = build.build(d, "turns", TURN, HEAD); say(ok and "warning" not in out, "the example of the README builds", out)
    if not ok: return
    r = subprocess.run([d + "/turns"], capture_output=True, text=True, timeout=30); l = r.stderr.splitlines(); w = [x for x in l if x[:3] not in ("200", "409")]
    say(r.returncode == 0 and "200 a" in l and "409 b" in l, "a request gives up if another is at it", (r.returncode, l))
    say(w[:3] == ["begins a", "ends a", "begins yesterday"] and len(w) % 2 == 0 and all(x == ("begins" if i % 2 == 0 else "ends") + " " + w[i // 2 * 2].split()[1] for i, x in enumerate(w)), "the job waits for its turn, and never two at once", l)
    for what, text in (("the job", "  report\n  turn.giveBack\n\n"), ("the request", "  report\n  turn.giveBack\n  return done")):
        ok, out = build.check(d, "Kept" + what[-3:], TURN.replace(text, text.replace("  turn.giveBack\n", ""), 1), HEAD); say(not ok and "leaves 'held'" in out, f"{what} does not give it back: an error", out)
def lines(out): return [(datetime.datetime.fromisoformat(l.split()[0]).timestamp(), l.split(None, 2)[2]) for l in out.splitlines()]
def run(d, *args, **env):
    r = subprocess.run([d + "/jobs", *args], cwd=d, env={**build.ENV, **env}, capture_output=True, text=True, timeout=30); return r.returncode, lines(r.stdout)
def due(d):
    c, l = run(d, "times"); at = [t for t, x in l if 'what="often"' in x]
    say(c == 0 and len(at) in (4, 5) and all(t % 1 < .3 for t in at) and len({int(t) for t in at}) == len(at), "each second once, on time", (c, l))
    rare = [(t, x) for t, x in l if 'what="rare"' in x]; say(len(rare) == 1 and rare[0][1].endswith("n=1"), "`runNow` reaches this job, and not its copy", l)
    say(sum('plan="0 0 29 2 *"' in x and re.search(r'next="20\d\d-02-29T00:00:00Z"', x) is not None for _, x in l) == 2, "the log says when it comes", l)
def settings(d):
    c, l = run(d, "times", S_OFTEN="every 2s"); n = sum('what="often"' in x for _, x in l); say(c == 0 and n in (2, 3), "a plan from the settings", (c, l))
    c, l = run(d, "times", S_OFTEN="0 25 * * *"); say(c == 2 and "S_OFTEN: 25 is no hour" in l[-1][1], "a mistake there", (c, l))
def drain(d):
    c, l = run(d, "drain"); w = [x for _, x in l if "slow" in x and "what" in x]; b = [x for x in w if "begins" in x]
    say(c == 0 and len(b) >= 2 and all(("begins" if i % 2 == 0 else "ends") in x for i, x in enumerate(w)) and len(w) % 2 == 0, "never twice at once, and `drain` waits for the end", (c, l))
    say("over" in l[-1][1] and not any("begins" in x for _, x in l[-3:]), "none begins after that", l)
    starts = [t for t, x in l if "slow begins" in x]; say(all(1.4 < b - a < 2.3 for a, b in zip(starts, starts[1:])), "what was missed is done once", starts)
    c, l = run(d, "late"); say(c == 3 and l[-1][1].endswith("jobs=1"), "`drain` does not wait longer than told", (c, l))
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d, concurrent.futures.ThreadPoolExecutor(4) as pool:
        first = [pool.submit(f, d) for f in (times, wrong)]; ok, out = build.build(d, "jobs", PROGRAM, HEAD)
        if not ok or "warning" in out: print("FAIL builds", out); sys.exit(1)
        for j in first + [pool.submit(f, d) for f in (due, settings, drain, turns)]: j.result()
    print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
