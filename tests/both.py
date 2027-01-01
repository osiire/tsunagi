#!/usr/bin/env python3
"""both.py PORT [tls]: the other side sends 30 MB and reads nothing before it is done, while we send as much. Who only sends then waits forever, so we must take what comes in the middle of sending."""
import build, hashlib, socket, ssl, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); TLS = "tls" in sys.argv[2:]; SIZE = 30_000_000; failed = 0
PROGRAM = '''tsu function all -> ok (data : bytes) := ok ⟨Array.ofFn fun i : Fin %d => .ofNat (i.val %% 251)⟩
tsu cell sum : nat := 7
tsu cell size : nat := 0
tsu function add (data : bytes) -> ok writes sum, size := ok (data.data.foldl (fun a b => (a * 31 + b.toNat) %% 1000003) sum) (size + data.size)
tsu function said -> ok (text : text) reads sum, size := ok s!"{size} {sum}\\n"
tsu part talk (conn : connection) -> over (conn : handle)
  all
  send
    | err | done => return over
    | part =>
      repeat
        after seconds=5
        net.receiveWhileSending most=65536
          | sent => break
          | got => add; continue
          | eof => print text="eof\\n"; return over
          | late => print text="late\\n"; return over
          | failed => print text="failed\\n"; return over
  print text="sent\\n"
  repeat
    net.receiveSome seconds=5
      | eof => break
      | failed => return over
    add
  said
  print
  return over
tsu part guest (conn : connection, seat : door.seat) -> never
  talk
  close it=conn
  door.leave
  exit status=0
tsu main
  net.listenOn port=%d
    | failed => exit status=1
  repeat
    door.next most=5
      | over | failed => exit status=1
    guest.spawn
''' % (SIZE, PORT)
if TLS:
    PROGRAM = PROGRAM.replace("net.receive", "tlsServer.receive").replace("(conn : connection) ->", "(conn : served) ->").replace("  talk\n", '''  loadFile name=".cert" data=certificate
    | missing | err => close it=conn; door.leave; exit status=1
  loadFile name=".key" data=key
    | missing | err => close it=conn; door.leave; exit status=1
  identityIn
    | bad => close it=conn; door.leave; exit status=1
  tlsServer.agree seconds=5
    | failed => door.leave; exit status=1
  talk
''')
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
def total_of(data):
    total = 7
    for b in data: total = (total * 31 + b) % 1000003
    return total
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "p", PROGRAM, build.HEAD.replace("TsunagiHttp\n", "TsunagiHttp public import Tsunagi.Tls\n")); check("builds", ok, out[out.find("error"):])
    if not ok: sys.exit(1)
    if TLS: subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", "/CN=x", "-days", "9", "-keyout", d + "/.key", "-out", d + "/.cert"], check=True, capture_output=True)
    p = subprocess.Popen([d + "/p"], cwd=d, stderr=subprocess.PIPE)
    for _ in range(100):
        try: s = socket.create_connection(("127.0.0.1", PORT), 10); break
        except OSError: time.sleep(.05)
    if TLS:
        c = ssl.create_default_context(); c.check_hostname = False; c.verify_mode = ssl.CERT_NONE; s = c.wrap_socket(s)
    data = bytes(i % 241 for i in range(241)) * (SIZE // 241 + 1); data = data[:SIZE]; stuck = False
    try:
        s.sendall(data)
    except OSError as e: stuck = e
    check("it took all while it was sending", not stuck, stuck)
    if not stuck:
        got = hashlib.sha256(); n = 0
        while n < SIZE:
            b = s.recv(1 << 20)
            if not b: break
            got.update(b); n += len(b)
        want = (bytes(range(251)) * (SIZE // 251 + 1))[:SIZE]
        check("all of ours came, and in order", n == SIZE and got.digest() == hashlib.sha256(want).digest(), n)
        try: s.unwrap() if TLS else s.shutdown(socket.SHUT_WR)
        except ssl.SSLError: pass  # it closes when it has all, and says no more
    said = p.stderr.read().decode(); p.wait(10); total = total_of(data)
    check("all of the other side came, and in order", said == f"sent\n{SIZE} {total}\n", said)
sys.exit(failed > 0)
