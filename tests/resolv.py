#!/usr/bin/env python3
"""What `/etc/resolv.conf` says, as `dns` reads it. `tests/docker.py` tries it with a real one."""
import build, subprocess, sys, tempfile
POD = r'"# a pod\nsearch shop.svc.cluster.local svc.cluster.local cluster.local\nnameserver 10.96.0.10\noptions ndots:5 edns0\n"'
# A whole name, `db.`, and a server that is not in the file, get no domain.
TEXT = f'''
def pod := dns.Settings.read {POD}.toUTF8
def at_ (s : String) := (Address.read s).getD ⟨.four 0, 0⟩
def other := dns.Settings.read "nameserver\\t1.1.1.1 # one\\r\\n  nameserver ::1\\nnameserver x\\n;nameserver 9.9.9.9\\n#nameserver 8.8.8.8\\nsearch .\\ndomain a.test\\noptions ndots:x\\nsearch b.test".toUTF8
def right : List Bool := [
  pod.servers == [at_ "10.96.0.10:53"],
  pod.dots == 5,
  pod.names "db" (at_ "10.96.0.10:53") == ["db.shop.svc.cluster.local", "db.svc.cluster.local", "db.cluster.local", "db"],
  pod.names "a.b.c.d.e.f" (at_ "10.96.0.10:53") == ["a.b.c.d.e.f", "a.b.c.d.e.f.shop.svc.cluster.local", "a.b.c.d.e.f.svc.cluster.local", "a.b.c.d.e.f.cluster.local"],
  pod.names "a.b.c.d.e" (at_ "10.96.0.10:53") == ["a.b.c.d.e.shop.svc.cluster.local", "a.b.c.d.e.svc.cluster.local", "a.b.c.d.e.cluster.local", "a.b.c.d.e"],
  pod.names "db." (at_ "10.96.0.10:53") == ["db."],
  pod.names "db" (at_ "127.0.0.1:53") == ["db"],
  other.servers == [at_ "1.1.1.1:53", at_ "[::1]:53"],
  other.search == ["b.test"] && other.dots == 1,
  other.names "a.test" (at_ "[::1]:53") == ["a.test", "a.test.b.test"],
  (dns.Settings.read "search .".toUTF8).search == [],
  (dns.Settings.read .empty).servers == [] && (dns.Settings.read ⟨#[255, 10]⟩).servers == [],
  (dns.Settings.read "options ndots:99".toUTF8).dots == 15]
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
