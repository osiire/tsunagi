#!/usr/bin/env python3
"""names.py PORT: a program may take any name that Tsunagi has, and libraries still mean what they meant."""
import build, concurrent.futures, re, socket, subprocess, sys, tempfile, time
PORT = int(sys.argv[1]); failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500])
# What a program gets with `open Tsunagi`. Each more can clash with a Lean definition of a program, so think first.
OPEN = {"Address", "Outside", "Place", "Time", "To", "Work"}
ASK = '''open Lean in
run_meta do
  let mut l : List String := []
  for (n, _) in (← getEnv).constants do
    if let .str (.str .anonymous "Tsunagi") s := privateToUserName n then unless n.isInternal || isPrivateName n do l := s :: l
  IO.println s!"OPEN {" ".intercalate l}"
  IO.println s!"OPS {" ".intercalate (Core.acts.map (·.1) ++ (Core.standard (T := [])).map (·.1)).eraseDups}"
  IO.println s!"TYPES {" ".intercalate (Core.tyNames.map (·.1))}"
'''
LISTEN = f'''  net.listenOn port={PORT}
    | failed => Tsunagi.exit status=1
'''
MAIN = '''tsu part Tsunagi_not -> done
  send
  return done
tsu part visit (conn : Tsunagi.connection) -> done
  send
  close
  Tsunagi_not
  http.readHead seconds=2
    | tooLong | late => http.answer status=400 body="bad"; return done
    | gone => Tsunagi.close it=conn; return done
  size
  Tsunagi.size data=request
  join
  http.answer status=200 body="still here"
  return done
tsu part guest (conn : Tsunagi.connection, seat : door.seat) -> done
  visit
  door.leave
  return done
tsu main
''' + LISTEN + '''  repeat
    door.next most=1
      | over | failed => Tsunagi.exit status=1
    guest.spawn
'''
ONE = {  # name: (text, whether it works, what Lean says)
 "own operation, what one gets": ("tsu function send -> ok (mine : nat) := ok 1\ntsu part f -> ok (mine : nat)\n  send\n  return ok", True, None),
 "the other form is not there any more": ("tsu function send -> ok := ok\ntsu part f (conn : connection) -> done\n  send data=\"x\"\n    | ok => close it=conn; return done", False, "send"),
 "a part around the operation": ("tsu part close (conn : connection) -> done\n  close it=conn\n  return done\ntsu part f (conn : connection) -> done\n  close\n  return done", True, None),
 "a state like a type": ("tsu state served of connection\ntsu part f (conn : connection) -> ok (conn : served)\n  served.make it=conn\n  return ok\ntsu part g (conn : served) -> done\n  served.open it=conn\n  close it=conn\n  return done", True, None),
 "which one a message means": ("tsu state served of connection\ntsu part f (conn : Tsunagi.served) -> ok (conn : served)\n  return ok", False, "Tsunagi.served"),
 "a value like a type": ("structure place where a : Nat\ntsu function f -> ok (p : place) := ok ⟨1⟩\ntsu function g (p : place) -> ok (n : nat) := ok p.a", True, None),
 "a function is no type": ("def text : Nat := 1\ntsu function f -> ok (t : text) := ok \"x\"", True, None),
 "by its whole name": ("tsu function size -> ok := ok\ntsu part f (data : bytes) -> ok (size : nat)\n  size\n  Tsunagi.size\n  return ok", True, None),
 "a type with the mark": ("structure «A^» where a : Nat\ntsu function f (x : «A^») -> ok := ok", False, "is not a name"),
 "a cell": ("tsu cell size : nat := 0\ntsu function count -> ok writes size := ok (size + 1)\ntsu function look -> ok (n : nat) reads size := ok size", True, None),
 "a library": ("namespace size\ntsu state open_ of connection\ntsu part up (conn : connection) -> ok (conn : open_)\n  open_.make it=conn\n  return ok\nend size\ntsu use size as send\ntsu part f (conn : connection) -> ok (conn : send.open_)\n  send.up\n  return ok", True, None),
 "a type of Lean": ("structure Address where a : Nat\ntsu function f (p : Address) -> ok (n : nat) := ok p.a", True, None),
 "names from inside": ("structure Peer where a : Nat\ndef nothing := 1\ndef first (p : Peer) : Nat := p.a + nothing\ninductive State | item\ndef safe : State := .item", True, None),
 "twice of one's own": ("tsu function send -> ok := ok\ntsu part send -> done\n  return done", False, "two things have the name 'send'"),
 "a name with the mark": ("tsu function «send^» -> ok := ok", False, "is not a name"),
 "help": ("tsu function send -> ok (mine : nat) := ok 1\ntsu help send", True, "send -> ok (mine: nat)"),
 "help for the other": ("tsu function send -> ok (mine : nat) := ok 1\ntsu help Tsunagi.send", True, "send (conn: connection, data: bytes)"),
 "help for all": ("tsu function send -> ok (mine : nat) := ok 1\ntsu help", True, "Tsunagi.send (conn: connection, data: bytes)"),
}
with tempfile.TemporaryDirectory() as d:
    ok, out = build.check(d, "ask", ASK); got = {l.split(" ", 1)[0]: l.split(" ")[1:] for l in out.splitlines() if " " in l}
    check("the names that are open", set(got.get("OPEN", [])) == OPEN, sorted(set(got.get("OPEN", [])) ^ OPEN) if "OPEN" in got else out)
    ops, types = got["OPS"], got["TYPES"]
    all_ = "".join(f"tsu function «{n}» -> ok := ok\n" for n in ops) + "".join(f"tsu state «{n}» of Tsunagi.connection\n" if i % 2 else f"structure «{n}» where a : Nat\ntsu function take_{n} (x : «{n}») -> ok := ok\n" for i, n in enumerate(types) if n not in ops)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        big = pool.submit(build.build, d, "all", all_ + MAIN)
        for (n, (_, works, words)), (ok, out) in zip(ONE.items(), pool.map(lambda x: build.check(d, f"t{x[0]}", x[1][0]), enumerate(ONE.values()))):
            check(n, ok == works and (words in out if words else not out) and "^" not in out.replace("send^", "", 1).replace("A^", ""), out)
        ok, out = big.result(); check(f"all {len(ops)} operations and {len(types)} types at once", ok, out)
    if ok:
        p = subprocess.Popen([f"{d}/all"], cwd=d)
        try:
            for _ in range(100):
                try: s = socket.create_connection(("127.0.0.1", PORT), 5); break
                except OSError: time.sleep(0.02)
            with s:
                s.sendall(b"GET / HTTP/1.1\r\n\r\n"); back = b""
                while x := s.recv(65536): back += x
            check("the library still sends", back.startswith(b"HTTP/1.1 200") and back.endswith(b"still here"), back)
        finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
