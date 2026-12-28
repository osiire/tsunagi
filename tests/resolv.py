#!/usr/bin/env python3
"""What `/etc/resolv.conf` says, as `dns` reads it. `tests/docker.py` tries it with a real one."""
import build, subprocess, sys, tempfile
POD = r'"# a pod\nsearch shop.svc.cluster.local svc.cluster.local cluster.local\nnameserver 10.96.0.10\noptions ndots:5 edns0\n"'
# A whole name, `db.`, and a server that is not in the file, get no domain.
TEXT = f'''
def pod := dns.Settings.read {POD}.toUTF8
def at_ (s : String) := (Address.read s).getD ⟨.four 0, 0⟩
def other := dns.Settings.read "nameserver\\t1.1.1.1 # one\\r\\n  nameserver ::1\\nnameserver x\\n;nameserver 9.9.9.9\\n#nameserver 8.8.8.8\\nsearch .\\ndomain a.test\\noptions ndots:x\\nsearch b.test".toUTF8
def many := dns.Settings.read "nameserver 1.1.1.1\\nnameserver 2.2.2.2\\nnameserver 3.3.3.3\\nnameserver 4.4.4.4\\noptions timeout:2 attempts:9 rotate".toUTF8
def known := dns.known "10.0.0.1\\tOne one.test # two\\n2001:db8::1 one.test one\\n#10.0.0.3 three\\nx three\\n10.0.0.2   one\\r\\n10.0.0.1 one".toUTF8
def right : List Bool := [
  pod.servers == [at_ "10.96.0.10:53"],
  pod.dots == 5,
  (pod.from_ (at_ "10.96.0.10:53")).names "db" == ["db.shop.svc.cluster.local", "db.svc.cluster.local", "db.cluster.local", "db"],
  (pod.from_ (at_ "10.96.0.10:53")).names "a.b.c.d.e.f" == ["a.b.c.d.e.f", "a.b.c.d.e.f.shop.svc.cluster.local", "a.b.c.d.e.f.svc.cluster.local", "a.b.c.d.e.f.cluster.local"],
  (pod.from_ (at_ "10.96.0.10:53")).names "a.b.c.d.e" == ["a.b.c.d.e.shop.svc.cluster.local", "a.b.c.d.e.svc.cluster.local", "a.b.c.d.e.cluster.local", "a.b.c.d.e"],
  (pod.from_ (at_ "10.96.0.10:53")).names "db." == ["db."],
  (pod.from_ (at_ "127.0.0.1:53")).names "db" == ["db"],
  other.servers == [at_ "1.1.1.1:53", at_ "[::1]:53"],
  other.search == ["b.test"] && other.dots == 1,
  (other.from_ (at_ "[::1]:53")).names "a.test" == ["a.test", "a.test.b.test"],
  (dns.Settings.read "search .".toUTF8).search == [],
  (dns.Settings.read .empty).servers == [] && (dns.Settings.read ⟨#[255, 10]⟩).servers == [],
  (dns.Settings.read "options ndots:99".toUTF8).dots == 15,
  many.seconds == 2 && many.tries == 5 && (many.from_ (at_ "2.2.2.2:53")).servers == [at_ "2.2.2.2:53", at_ "1.1.1.1:53", at_ "3.3.3.3:53"],
  known "one" [dns.four, dns.six] == ["10.0.0.1", "10.0.0.2", "2001:db8::1"],
  known "ONE.test" [dns.six] == ["2001:db8::1"],
  known "two" [dns.four] == [] && known "three" [dns.four] == [] && known "10.0.0.1" [dns.six] == ["10.0.0.1"],
  known "localhost" [dns.four, dns.six] == ["127.0.0.1", "::1"] && known "a.localhost" [dns.six] == ["::1"],
  dns.known "127.0.0.5 localhost".toUTF8 "localhost" [dns.four, dns.six] == ["127.0.0.5"]]
tsu function wrong -> ok (text : text, status : nat) := ok s!"{{right.zipIdx.filterMap fun (b, i) => if b then none else some i}}" (if right.all id then 0 else 1)
tsu main
  wrong
  print
  exit
'''
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "app", TEXT)
    if ok: r = subprocess.run([d + "/app"], capture_output=True, text=True); ok, out = r.returncode == 0, f"wrong: {r.stderr}"
print("ok   resolv.conf" if ok else "FAIL resolv.conf\n" + out); sys.exit(not ok)
