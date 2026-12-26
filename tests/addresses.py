#!/usr/bin/env python3
"""addresses.py: how addresses are read and written, compared with Python, which has the same rules (RFC 4291, RFC 5952)."""
import build, ipaddress, random, re, sys, tempfile
rnd = random.Random(1); cases = ["", ":", "::", ":::", "::1", "1::", "::1::", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7:8:9", "1:2:3:4:5:6:7", "1:2:3:4:5:6:7::", "::2:3:4:5:6:7:8", "1::3:4:5:6:7:8", "1:2:3:4::5:6:7:8", "12345::", "g::", "ABCD::Ef",
  "::1.2.3.4", "::ffff:1.2.3.4", "::ffff:0:1.2.3.4", "1:2:3:4:5:6:1.2.3.4", "1:2:3:4:5:6:7:1.2.3.4", "1.2.3.4::", "::1.2.3", "::1.2.3.4:5", "::1.2.3.256", "1.2.3.4", "0.0.0.0", "255.255.255.255", "256.1.1.1", "1.2.3", "1.2.3.4.5", "01.2.3.4", "1.2.3.04", "1..2.3",
  "1.2.3.4 ", " ::1", "+1.2.3.4", "1_0.2.3.4", "０.1.2.3", "1.2.3.4:80", "[::1]", "0:0:1:0:0:0:1:0", "1:0:0:2:0:0:0:3", "1:0:0:2:2:0:0:3", "1:0:2:3:4:5:6:7", "fe80::1%1", "fe80::1%4294967295", "fe80::1%4294967296", "fe80::1%", "fe80::1%01", "fe80::1%eth0", "::1%1%2", "1.2.3.4%1"]
for _ in range(1500):
    groups = [rnd.choice(["0", "0", "0", "%x" % rnd.randrange(65536), "%04X" % rnd.randrange(65536), "00"]) for _ in range(rnd.choice([8, 8, 8, 7, 9, 5]))]; t = ":".join(groups)
    if rnd.random() < .5: i = rnd.randrange(len(groups)); t = ":".join(groups[:i]) + "::" + ":".join(groups[i + rnd.randrange(3):])
    if rnd.random() < .1: j = rnd.randrange(len(t) + 1); t = t[:j] + rnd.choice(":.%0gf") + t[j:]
    cases += [t, ".".join(str(rnd.choice([0, 1, 10, 99, 100, 255, 256, 300])) for _ in range(rnd.choice([4, 4, 4, 3, 5])))]
def want(t):
    try: a = ipaddress.ip_address(t)
    except ValueError: return "none"
    if a.version == 6:
        zone = a.scope_id
        # Ours has only numbers, as Linux does.
        if zone is not None and not (re.fullmatch("0|[1-9][0-9]*", zone) and int(zone) < 2 ** 32): return "none"
        if a.ipv4_mapped: return str(a.ipv4_mapped)
        # Python writes `::ffff` and the like as we do.
        return ipaddress.IPv6Address(int(a)).compressed + ("" if zone in (None, "0") else "%" + zone)
    return str(a)
ports = {"1.2.3.4:80": "1.2.3.4:80", "[::1]:80": "[::1]:80", "[fe80::1%2]:65535": "[fe80::1%2]:65535", "[::ffff:1.2.3.4]:5": "1.2.3.4:5", **{t: "none" for t in ("::1:80", "[1.2.3.4]:80", "[::1]", "[::1]80", "[::1]:", "[::1]:0", "[::1]:65536", "[[::1]]:80", "1.2.3.4", "1.2.3.4:", "1.2.3.4:080", "1.2.3.4:+8", "1.2.3.4:80:80", "", ":", "[]:80", "localhost:80")}}
q = lambda t: '"' + t.replace("\\", "\\\\").replace('"', '\\"') + '"'
with tempfile.TemporaryDirectory() as d:
    ok, out = build.check(d, "a", f"""def ips : List String := [{", ".join(map(q, cases))}]
def all_ : List String := [{", ".join(map(q, ports))}]
#eval IO.println ("\\n".intercalate (ips.map fun s => "= " ++ ((Linux.Ip.read s).map (·.text)).getD "none"))
#eval IO.println ("\\n".intercalate (all_.map fun s => "= " ++ ((Address.read s).map (·.text)).getD "none"))
""".replace("[" + ", ".join(map(q, cases)) + "]", " ++ ".join("[" + ", ".join(map(q, cases[i:i + 50])) + "]" for i in range(0, len(cases), 50))))
got = [l[2:] for l in out.splitlines() if l.startswith("= ")]; wanted = [want(t) for t in cases] + list(ports.values())
wrong = [(t, g, w) for t, g, w in zip(cases + list(ports), got, wanted) if g != w]
good = ok and len(got) == len(wanted) and not wrong; print(f"{len(got)} addresses, {sum(w != 'none' for w in wanted)} of them good")
print("pass" if good else f"FAIL {wrong[:20]} {out[:1500] if len(got) != len(wanted) else ''}"); sys.exit(not good)
