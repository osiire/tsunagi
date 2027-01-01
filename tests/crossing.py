#!/usr/bin/env python3
"""crossing.py PORT: what is open goes to another thread and comes back, in the middle of what it was doing."""
import build, hashlib, os, signal, socket, subprocess, sys, tempfile, time
from apart import many
PORT = int(sys.argv[1]); failed = 0; SIZE = 6000000
PROGRAM = '''def big : Nat → ByteArray := fun n => ⟨Array.ofFn (n := n) fun i => UInt8.ofNat (i.val / 1000)⟩
namespace lib
/-- A connection that has a number. -/
tsu state numbered of connection with n : nat
tsu function first -> ok (n : nat) := ok 5
tsu function next (n : nat) -> ok (n : nat) := ok (n + 1)
tsu part give (conn : connection) -> ok (conn : numbered)
  first
  numbered.make it=conn
  return ok
tsu part more (conn : numbered) -> ok (conn : numbered) apart
  numbered.open it=conn
  next
  numbered.make it=conn
  return ok
tsu part back (conn : numbered) -> ok (conn : connection, n : nat)
  numbered.open it=conn
  return ok
end lib
tsu function own (port : nat) -> ok (address : address) := ok ⟨.here, port.toUInt16⟩
tsu function five -> ok (left : nat) := ok 5
tsu function withStatus (data : bytes, status : nat, n : nat) -> ok (data : bytes) := ok (s!"{status} {n} ".toUTF8 ++ data)
tsu function command (data : bytes) -> chat | half | halfway | state | file | child | udp | bye | inside | inbox | lies | bad :=
  match ((String.fromUTF8? data).getD "").trimAscii.toString with
  | "chat" => chat | "half" => half | "halfway" => halfway | "state" => state | "file" => file | "child" => child | "udp" => udp
  | "bye" => bye | "inside" => inside | "inbox" => inbox | "lies" => lies | _ => bad
tsu function much -> ok (data : bytes) := ok (big SIZE)
tsu function say (text : text) -> ok (data : bytes) := ok text.toUTF8
tsu function number (n : nat) -> ok (data : bytes) := ok s!"{n}".toUTF8
tsu function both (one : bytes, data : bytes) -> ok (data : bytes) := ok (one ++ data)
tsu function cat -> ok (program : text, arguments : texts) := ok "/bin/cat" []
tsu function nothing -> ok (data : bytes) := ok .empty
tsu function late -> ok (why : reason) := ok .timeout
tsu function eight (data : bytes) -> all | less := if data.size < 8 then less else all
/-- Eight bytes come in, in some pieces, and go out again. -/
tsu part echo (conn : connection) -> ok (conn : connection) | failed (why : reason) apart
  nothing
  repeat
    net.receiveSome seconds=40 data=more
      | eof => close it=conn; late; return failed
      | failed => close it=conn; return failed
    join first=data second=more
    eight
      | all => break
      | less => continue
  net.sendAll seconds=40
    | failed => close it=conn; return failed
  return ok
/-- The rest of something that the first thread began. -/
tsu part rest (conn : unsent) -> ok (conn : connection) | failed (why : reason) apart
  after seconds=40
  repeat
    waitWrite
      | timeout => close it=conn; late; return failed
      | err => close it=conn; return failed
    sendRest
      | done => return ok
      | part => continue
      | err => close it=conn; return failed
/-- Begins something that the first thread ends. -/
tsu part begun (conn : connection) -> ok (conn : connection) | part (conn : unsent) | failed (why : reason) apart
  much
  send
    | done => return ok
    | part => return part
    | err => close it=conn; return failed
tsu part piece (file : file, left : nat) -> ok (file : file, data : bytes, left : nat) | failed (why : reason) apart
  readFile
    | got => return ok
    | done | short => close it=file; late; return failed
    | err => close it=file; return failed
tsu part ended (child : child) -> ok (status : nat) | failed (why : reason)
  after seconds=40
  repeat
    childEnded
      | ended => return ok
      | err => return failed
      | running => waitRead conn=child
          | ready => continue
          | timeout | err => killChild; continue
/-- What a program writes that the first thread has started, and how it ends. -/
tsu part readAll (fromChild : input, child : child) -> ok (all : bytes, status : nat) | failed (why : reason) apart
  nothing data=all
  after seconds=40
  repeat
    waitRead conn=fromChild
      | timeout | err => break
    receive conn=fromChild most=4
      | got => join first=all second=data data=all; continue
      | again => continue
      | eof => break
      | err => close it=fromChild; ended
          | ok | failed => late; return failed
  close it=fromChild
  ended
    | failed => return failed
  return ok
tsu part get (udp : udp) -> ok (udp : udp, data : bytes) | failed (why : reason) apart
  after seconds=40
  waitRead conn=udp
    | timeout => close it=udp; late; return failed
    | err => close it=udp; return failed
  receiveFrom
    | got => return ok
    | again => close it=udp; late; return failed
    | err => close it=udp; return failed
tsu part goodbye (conn : connection) -> gone apart
  say text="bye"
  net.sendAll seconds=40
    | failed => close it=conn; return gone
  close it=conn
  return gone
/-- In another thread already, so these are ordinary calls. -/
tsu part within (conn : connection) -> ok (conn : connection) | failed (why : reason) apart
  echo
    | failed => return failed
  echo
    | failed => return failed
  return ok
tsu queue back of connection most 1
namespace lib
/-- A connection, and where it is to go afterwards. -/
tsu state asked of connection with to : back.to
tsu part wrap (conn : connection, to : back.to) -> ok (conn : asked)
  asked.make it=conn
  return ok
tsu part unwrap (conn : asked) -> ok (conn : connection)
  asked.open it=conn
  return ok
/-- Takes connections out of its inbox, and sends each back when it is done. -/
tsu queue asks of asked most 2
tsu part echoer (inbox : asks.inbox, most : nat) -> done
  first
  repeat
    atMost number=n most=most
      | no => asks.close; return done
    asks.receive it=conn
    asked.open it=conn
    echo
      | failed => next; continue
    back.send it=conn
      | ok => next; continue
      | full | gone => close it=conn; next; continue
end lib
tsu queue files of file most 2
/-- Three files for an inbox with room for two. What does not get in is still ours, and what lies there is closed with the inbox. -/
tsu part lying -> ok (data : bytes) | no
  files.open
  openFile path="f.txt" file=one
    | missing | err => files.close; return no
  files.send it=one
    | full | gone => close it=one; files.close; return no
    | ok => openFile path="f.txt" file=two
        | missing | err => files.close; return no
  files.send it=two
    | full | gone => close it=two; files.close; return no
    | ok => openFile path="f.txt" file=three
        | missing | err => files.close; return no
  files.send it=three
    | ok => files.close; return no
    | gone => close it=three; files.close; return no
    | full => five
  files.close
  files.send it=three
    | ok => return no
    | full => close it=three; return no
    | gone => readFile file=three
        | got => close it=three; return ok
        | done | short | err => close it=three; return no
tsu part ready (conn : connection) -> ok (conn : connection) | gone
  say text="+"
  net.sendAll seconds=40
    | failed => close it=conn; return gone
  return ok
tsu part client (conn : connection, outside : outside) -> ok (conn : connection) | gone
  net.receiveSome seconds=40
    | eof | failed => close it=conn; return gone
  command
    | bad => say text="what?"
    | chat =>
      ready
        | gone => return gone
      -- Epoll here still looks at it when it goes.
      afterMilliseconds milliseconds=50
      waitRead
        | ready | timeout | err => echo
            | failed => return gone
      echo
        | failed => return gone
      net.receiveSome seconds=40
        | eof | failed => close it=conn; return gone
    | half =>
      much
      send
        | err => close it=conn; return gone
        | done => say text="all at once"
        | part => rest
            | failed => return gone
            | ok => say text="end"
    | halfway =>
      begun
        | failed => return gone
        | ok => say text="all at once"
        | part =>
          after seconds=40
          repeat
            waitWrite
              | timeout | err => close it=conn; return gone
            sendRest
              | done => break
              | part => continue
              | err => close it=conn; return gone
          say text="end"
    | state =>
      lib.give
      lib.more
      lib.more
      lib.back
      number
    | file =>
      openFile path="f.txt"
        | missing | err => close it=conn; return gone
      five
      piece data=one
        | failed => close it=conn; return gone
      five
      readFile
        | got => both; close it=file
        | done | short | err => close it=file; say text="no more"
    | child =>
      cat
      placeOf text=program path=program
        | bad => close it=conn; return gone
      start
        | missing | err => close it=conn; return gone
      say text="through a child"
      send conn=toChild
        | done => close it=toChild
        | part | err => close it=toChild
      readAll all=data
        | failed => close it=conn; return gone
      withStatus n=0
    | udp =>
      own port=PORT1
      udpAt
        | err => close it=conn; return gone
      own port=PORT2 address=other
      udpAt address=other udp=second
        | err => close it=udp; close it=conn; return gone
      say text="one message"
      sendTo udp=second
        | ok | again | err => get
            | failed => close it=second; close it=conn; return gone
      close it=second
      close it=udp
    | bye =>
      goodbye
      return gone
    | lies => lying
        | no => close it=conn; return gone
    | inbox =>
      ready
        | gone => return gone
      back.open
      lib.asks.open inbox=theirs to=asks
      lib.echoer.spawn inbox=theirs most=6
      -- Epoll here still looks at it when it goes.
      afterMilliseconds milliseconds=20
      waitRead
        | ready | timeout | err => lib.wrap
      lib.asks.send to=asks it=conn
        | full | gone => back.close; lib.unwrap; close it=conn; return gone
      after seconds=40
      back.receiveBy it=conn
        | late => back.close; return gone
      lib.wrap
      lib.asks.send to=asks it=conn
        | full | gone => back.close; lib.unwrap; close it=conn; return gone
      back.receive it=conn
      back.close
      say text="out"
    | inside =>
      ready
        | gone => return gone
      within
        | failed => return gone
      say text="out"
  net.sendAll seconds=40
    | failed => close it=conn; return gone
  return ok
tsu part visit (conn : connection, outside : outside) -> done
  repeat
    client
      | ok => continue
      | gone => return done
tsu part guest (conn : connection, seat : door.seat, outside : outside) -> done
  visit
  door.leave
  return done

tsu main (outside : outside)
  net.listenOn port=PORT
    | failed => exit status=1
  repeat
    door.next most=900
      | over | failed => exit status=1
    guest.spawn
'''
def program(threads=""):
    text = PROGRAM.replace("PORT1", str(PORT + 1)).replace("PORT2", str(PORT + 2)).replace("PORT", str(PORT)).replace("SIZE", str(SIZE))
    return threads + text
def say(ok, what):
    global failed
    print("ok  " if ok else "FAIL", what); failed += not ok
class Client:
    def __init__(self, small=False):
        self.s = socket.socket()
        # A small window, so that Linux cannot take all at once.
        if small: self.s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        self.s.settimeout(60); self.s.connect(("127.0.0.1", PORT))
    def send(self, text): self.s.sendall(text.encode())
    def get(self, n):
        out = b""
        while len(out) < n:
            piece = self.s.recv(min(65536, n - len(out)))
            if not piece: break
            out += piece
        return out
    def ask(self, text, n): self.send(text); return self.get(n).decode()
    def two(self):
        """Two pieces, the second one later, so that who has the connection waits."""
        self.send("one "); time.sleep(.15); self.send("two "); return self.get(8) == b"one two "
def chat():
    c = Client(); go = c.ask("chat", 1) == "+"; time.sleep(.1)
    return go and c.two() and c.two() and c.ask("three", 5) == "three" and c.ask("state", 1) == "7"
BIG = hashlib.sha256(bytes(i // 1000 % 256 for i in range(SIZE)) + b"end").digest()
def large(kind):
    c = Client(True); c.send(kind); time.sleep(.3)
    return hashlib.sha256(c.get(SIZE + 3)).digest() == BIG and c.ask("state", 1) == "7"
def inbox():
    c = Client(); return c.ask("inbox", 1) == "+" and c.two() and c.two() and c.get(3) == b"out" and c.ask("state", 1) == "7"
def lies():
    c = Client(); return [c.ask("lies", 5) for _ in range(3)] == ["01234"] * 3
def inside():
    c = Client(); return c.ask("inside", 1) == "+" and c.two() and c.two() and c.get(3) == b"out"
def bye():
    c = Client(); return c.ask("bye", 100) == "bye"
def files():
    c = Client(); return [c.ask("file", 10) for _ in range(3)] == ["0123456789"] * 3
def child():
    c = Client(); return [c.ask("child", 19) for _ in range(2)] == ["0 0 through a child"] * 2
def udp():
    c = Client(); return [c.ask("udp", 11) for _ in range(3)] == ["one message"] * 3
def gone():
    """Whoever goes away while another thread has the connection."""
    c = Client(); c.send("chat"); time.sleep(.1); c.send("one "); c.s.close(); return True
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        for name, threads in (("four", ""), ("one", "tsu threads 1\n")):
            ok, text = build.build(d, name, program(threads))
            if not ok: print("FAIL", name, text); sys.exit(1)
        open(d + "/f.txt", "w").write("0123456789abc")
        for name in ("four", "one"):
            p = subprocess.Popen([d + "/" + name], cwd=d, stderr=subprocess.PIPE)
            try:
                time.sleep(.4); fds = lambda: sorted(os.listdir(f"/proc/{p.pid}/fd")); bye(); n = fds()
                for f, what in ((chat, "a connection goes there and comes back, three times"), (lambda: large("half"), "another thread sends the rest of what the first one began"),
                    (lambda: large("halfway"), "the first one sends the rest of what another thread began"), (inside, "a part within a part that another thread does"),
                    (inbox, "an actor gets it, and sends it back"), (lies, "an inbox with files is full, and then closed"), (bye, "it is closed there"), (files, "a file, read on where the other one stopped"), (child, "a child and its output"), (udp, "UDP"), (gone, "the client goes away")):
                    say(f(), f"{name}: {what}")
                many_ = many([f for f in (chat, inside, inbox, lies, bye, files, child, lambda: large("half"), lambda: large("halfway")) for _ in range(3 if name == "one" else 8)])
                say(all(x[0] is True for x in many_), f"{name}: many at the same time {[x[0] for x in many_ if x[0] is not True][:3]}")
                time.sleep(.3); say(fds() == n, f"{name}: nothing is left open: {len(n)}")
                p.send_signal(signal.SIGTERM); say(p.wait(5) == -15 and p.stderr.read() == b"", f"{name}: no complaints")
            finally: p.kill()
    sys.exit(failed > 0)
