import Tsunagi.Linux.Sys
/-! Compares `Tsunagi/Linux/Spec.lean` with the kernel of this computer. It makes random calls that `may` allows,
and looks whether the table has the answer: the result by `after`, the error in `errors`. Now and then it
also reads in /proc what is really open, nonblocking and watched. The connections are its own, over
127.0.0.1, so both ends do unexpected things: they stop, break off, and do not read.

    Real SEED CALLS BREAK DESCRIPTORS   BREAK changes the table, to see that this test would notice. -/
open Tsunagi.Linux

/-- What the threads get and give back: a number, and what is open. -/
structure Load where
  n : Nat
  opens : List (UInt32 × Open) := []
  /-- It must not go on before this, if it is late. -/
  until_ : Nat := 0
  /-- It waits for nothing else, so it must be late. -/
  only : Bool := false
instance : Carried Load := ⟨Load.opens⟩

/-- An inbox: its number, its address, and what must be in it. -/
structure Box where
  fd : UInt32
  to : Nat
  letters : List (Nat × List UInt32) := []
  /-- Whether the bell is to ring for the next letter. -/
  expected : Bool := false
  /-- Whether a job lies there until there is a letter. -/
  parked : Bool := false
  deriving Inhabited

structure World where
  k : Kernel := .empty
  mine : Array UInt32 := #[]
  epoll : UInt32 := 0
  seen : List (String × Nat) := []
  log : List String := []
  /-- What a program that we started may have too. If epoll knows one of these, it stays known when we close it, as long as the
  other program has it, and the next with this number looks watched. `Children.lean` closes them at once and never watches them. -/
  lent : List UInt32 := []
  /-- Two threads: how many jobs they got, the sum of what they should answer, and what they have answered. -/
  crew : Option (Crew Load Load × UInt32) := none
  /-- Another line, in which the answers come back, and an epoll that looks at nothing but the bell. -/
  home : Option (Crew Load Load) := none
  ear : UInt32 := 0
  /-- What they have open among themselves. Nobody else knows the numbers. -/
  hidden : List String := []
  boxes : List Box := []
  /-- What lies in the shared value, and what it must be. -/
  common : Option (Common (List Nat) × List Nat) := none
  /-- How often it changed, for each of four bits, and when it was looked at last. -/
  changed : Array Nat := #[0, 0, 0, 0]
  looked : Option (UInt64 × Array Nat) := none
  /-- For which bits the bell rings, and those of all that lie there. -/
  watched : UInt64 := 0
  lies : List UInt64 := []
  /-- What `news` must say, and addresses of inboxes that were closed. -/
  news : List UInt32 := []
  old : List Nat := []
  /-- What they have just now. -/
  away : List UInt32 := []
  jobs : Nat := 0
  want : Nat := 0
  got : Nat × Nat := (0, 0)

def Tsunagi.Linux.Call.name : {α : Type} → Call α → String
  | _, .socket _ false => "socket" | _, .socket _ true => "socketSix" | _, .setOption .. => "setOption" | _, .bind .. => "bind" | _, .listen .. => "listen"
  | _, .setNonblocking _ => "setNonblocking" | _, .accept _ => "accept" | _, .connect .. => "connect" | _, .peer _ => "peer"
  | _, .problem _ => "problem" | _, .endSending _ => "endSending"
  | _, .recv .socket .. => "recv" | _, .recv .pipe .. => "readPipe" | _, .recv .terminal .. => "readKeys" | _, .send .terminal .. => "never" | _, .send .socket .. => "send" | _, .send .pipe .. => "writePipe" | _, .close _ => "close" | _, .epollCreate => "epollCreate"
  | _, .epollCtl _ .remove .. => "epollForget" | _, .epollCtl .. => "epollCtl" | _, .epollWait .. => "epollWait" | _, .openFile _ .below => "openFile" | _, .openFile _ .anywhere => "openFileAnywhere" | _, .create _ => "create"
  | _, .read .. => "read" | _, .write .. => "write" | _, .rename .. => "rename" | _, .stat _ => "stat" | _, .now => "now" | _, .sync _ => "sync" | _, .clock => "clock" | _, .print _ => "print"
  | _, .output .. => "output" | _, .random _ => "random" | _, .arguments => "arguments" | _, .environment _ => "environment" | _, .runnable _ => "runnable"
  | _, .openInput => "openInput" | _, .openDir _ .below => "openDir" | _, .openDir _ .anywhere => "openDirAnywhere" | _, .createIn .. => "createIn" | _, .setMode .. => "setMode" | _, .list _ => "list" | _, .makeDir .. => "makeDir" | _, .remove .. => "remove"
  | _, .info .. => "info" | _, .move .. => "move" | _, .openData _ .below => "openData" | _, .openData _ .anywhere => "openDataAnywhere" | _, .readAt .. => "readAt" | _, .writeAt .. => "writeAt"
  | _, .resize .. => "resize" | _, .lock _ => "lock" | _, .pipe => "pipe" | _, .spawn .. => "spawn" | _, .outcome _ => "outcome"
  | _, .signal .. => "signal" | _, .signals => "signals"
  | _, .peerAddress _ => "peerAddress" | _, .peerUser _ => "peerUser" | _, .udp false => "udp" | _, .udp true => "udpSix" | _, .bindUdp .. => "bindUdp" | _, .sendTo .. => "sendTo"
  | _, .receiveFrom .. => "receiveFrom" | _, .localSocket => "localSocket" | _, .bindLocal .. => "bindLocal" | _, .connectLocal .. => "connectLocal"
  | _, .openTerminal => "openTerminal" | _, .windowSize _ => "windowSize" | _, .rawOn _ => "rawOn" | _, .rawOff _ => "rawOff"
  | _, .setProcess _ => "setProcess" | _, .setLimit .. => "setLimit" | _, .confine => "confine" | _, .system => "system" | _, .usage => "usage"
  | _, .crew .. => "crew" | _, .thread _ => "thread" | _, @Call.hand .. => "hand" | _, @Call.nextJob .. => "nextJob" | _, .bell _ => "bell"
  | _, .openBox .. => "openBox" | _, .closeBox .. => "closeBox" | _, @Call.endBox .. => "endBox" | _, @Call.post .. => "post" | _, @Call.poll .. => "poll" | _, .expect .. => "expect" | _, .common _ => "common" | _, .update .. => "update" | _, .attempt .. => "attempt" | _, @Call.rest .. => "rest" | _, .watch .. => "watch" | _, .news .. => "news"
  | _, .space _ => "space" | _, .notices => "notices" | _, .watchDir .. => "watchDir"
  | _, .tlsTrust _ | _, .tlsIdentity .. | _, .tlsGreet _ | _, .tlsBegin .. | _, .tlsShake _ | _, .tlsOffer .. | _, .tlsAgreed _ | _, .tlsGive .. | _, .tlsTake _ | _, .tlsRead _ | _, .tlsWrite .. | _, .tlsEnd _ | _, .tlsJoin .. | _, .tlsLists _ | _, .tlsRevoked .. => "not Linux"

/-- The descriptor that an answer gives. -/
def given : {α : Type} → Call α → α → List UInt32
  | _, .socket .., fd | _, .accept _, fd | _, .epollCreate, fd | _, .openFile .., fd | _, .create _, fd
  | _, .openInput, fd | _, .openDir .., fd | _, .openData .., fd | _, .createIn .., fd | _, .spawn .., fd | _, .signals, fd
  | _, .udp _, fd | _, .localSocket, fd | _, .openTerminal, fd | _, .notices, fd => [fd]
  | _, .pipe, (r, w) => [r, w]
  | _, .bell _, bell => [bell] | _, .openBox .., (box, _) => [box]
  | _, @Call.endBox _ _ _ _ _, l => (l.flatMap Carried.opens).map (·.1)
  | _, @Call.poll .., letter => (Carried.opens letter).map (·.1)
  | _, _, _ => []

def closes : {α : Type} → Call α → Option UInt32 | _, .close fd | _, .closeBox _ fd => some fd | _, _ => none
def gives : {α : Type} → Call α → List UInt32 | _, @Call.hand _ _ _ _ what | _, @Call.rest _ _ _ _ _ _ _ _ _ what => (Carried.opens what).map (·.1) | _, _ => []

/-- The same, but as a list: a kernel is a function, and would get slower with each change. -/
def World.tidy (w : World) : World :=
  let l := w.mine.toList.map fun fd => (fd, w.k fd)
  { w with k := fun fd => (l.lookup fd).join }

abbrev Test := StateT World IO

def fail {α : Type} (what : String) : Test α := do
  let w ← get
  throw (.userError s!"{what}\n  after: {", ".intercalate (w.log.take 12)}")

/-- Wrong tables, to try this test. -/
def expected (broken : Nat) {α : Type} (c : Call α) : List UInt32 := match broken, c with
  | 1, .send .. => (errors c).filter (· != EAGAIN)
  | 2, .peer _ => []
  | 9, .spawn .. => (errors c).filter (· != 2)
  | 11, .lock _ => []
  | 12, .recv .pipe .. => (errors c).filter (· != EAGAIN)
  | 14, .sendTo .. => (errors c).filter (· != 90)
  | 20, .sendTo .. => (errors c).filter (· != 97)
  | 15, .bindLocal .. => (errors c).filter (· != 98)
  | 16, .setOption .. => (errors c).filter (· != 95)
  | 17, .createIn .. => (errors c).filter (· != 17)
  | 19, .runnable _ => (errors c).filter (· != 13)
  | 18, .openFile _ .anywhere => (errors c).filter (· != 40)
  | 3, .recv .. => (errors c).filter (· != 104)
  | _, _ => errors c
def afterwards (k : Kernel) : {α : Type} → Nat → Call α → α → Option Kernel
  | _, 23, .epollCtl _ .remove .., _ => some k
  | _, 4, .setNonblocking _, _ | _, 5, .epollCtl .., _ | _, 13, .pipe, _ | _, 10, .outcome _, _ | _, 21, .bell _, _ | _, 26, @Call.rest .., _ | _, 31, @Call.endBox .., _ => some k
  | _, 30, @Call.post _ _ _ _ _ what, _ => some (k.without (Carried.opens what))
  | _, _, c, a => after k c a
def afterError (broken : Nat) (k : Kernel) {α : Type} (c : Call α) (e : UInt32) : Kernel := match broken, c with
  | 6, .connect .. => k
  | _, _ => failed k c e
def allowed (broken : Nat) (k : Kernel) {α : Type} (c : Call α) : Bool := match broken, c with
  | 7, .epollCtl epoll _ fd _ _ => (k epoll).isSome && k.is fd (·.phase.isSocket)
  | 8, .recv .socket fd most => k.is fd (·.phase.isSocket) && k.is fd (·.nonblocking) && most != 0
  -- Something goes while epoll here still knows it.
  | 22, @Call.hand _ _ _ _ what => (Carried.opens what).all fun (fd, _) => k.is fd (·.phase.portable)
  | _, _ => may k c

def ask (broken : Nat) {α : Type} (c : Call α) (note : String := "") : Test Unit := do
  let w ← get
  unless allowed broken w.k c do return
  let r ← c.run
  let outcome := match r with | .ok _ => "ok" | .error e => s!"{e}"
  let key := s!"{c.name} {outcome}"
  modify fun w => { w with
    seen := match w.seen.lookup key with
      | some n => (key, n + 1) :: w.seen.filter (·.1 != key) | none => (key, 1) :: w.seen
    log := s!"{c.name}({note}) = {outcome}" :: w.log.take 20 }
  match r with
  | .ok a =>
    let some k := afterwards w.k broken c a | fail s!"the table says that {c.name} never answers this"
    modify fun w => { w with k, mine := w.mine ++ (given c a).toArray }
  | .error e =>
    unless (expected broken c).contains e do fail s!"the table does not have error {e} of {c.name}"
    modify fun w => { w with k := afterError broken w.k c e }
  let gone := gives c
  for fd in gone do if ((← get).k fd).isSome then fail s!"{fd} went away, and the table says that it is still here"
  unless gone.isEmpty do modify fun w => { w with mine := w.mine.filter (!gone.contains ·), away := gone ++ w.away }
  if let some fd := closes c then modify fun w => { w with mine := w.mine.filter (· != fd), lent := w.lent.filter (· != fd) }
  modify World.tidy

def pick {α} [Inhabited α] (l : Array α) : IO α := do if l.isEmpty then return default else return l[← IO.rand 0 (l.size - 1)]!

/-- What is open is just what the table says, with the same flags. -/
def compare (others : List String) : Test Unit := do
  let w ← get
  -- An inbox is nothing of Linux, so /proc does not know it.
  let mine := w.mine.filter fun fd => !w.k.is fd (·.phase == .inbox)
  let dirs ← System.FilePath.readDir "/proc/self/fd"
  let mut there : List String := []
  for d in dirs do
    -- The directory itself is open while it is read.
    if ← System.FilePath.pathExists s!"/proc/self/fdinfo/{d.fileName}" then there := d.fileName :: there
  for fd in there do unless others.contains fd || w.hidden.contains fd || w.mine.any (toString · == fd) || w.away.any (toString · == fd) do fail s!"{fd} is open, but not in the table"
  for fd in mine do unless there.contains (toString fd) do fail s!"{fd} is not open"
  let watched ← IO.FS.readFile s!"/proc/self/fdinfo/{w.epoll}"
  let watched := (watched.splitOn "\n").filterMap fun l => if l.startsWith "tfd:" then (l.drop 4).toString.trimAscii.toString.splitOn " " |>.head? else none
  for fd in mine do
    let some o := w.k fd | fail s!"{fd} has no state"
    let info ← IO.FS.readFile s!"/proc/self/fdinfo/{fd}"
    let flags := (((info.splitOn "\n").find? (·.startsWith "flags:")).getD "").drop 6 |>.toString.trimAscii.toString
    let n := flags.foldl (fun n c => 8 * n + (c.toNat - 48)) 0
    if (o.phase.isSocket || [.pipeIn, .pipeOut, .bell, .udp, .notices, .terminal, .rawTerminal].contains o.phase) && (n &&& 0o4000 != 0) != o.nonblocking then fail s!"{fd}: nonblocking is not {o.nonblocking}"
    if watched.contains (toString fd) != o.watched then fail s!"{fd}: watched is not {o.watched}"

instance : Inhabited Watch := ⟨.add⟩
instance : Inhabited SocketOption := ⟨.reuse⟩
instance : Inhabited Limit := ⟨.memory⟩
def names : Array String := #["a", "b", "directory", "missing", "../outside", "a/b", "link", "pipe", String.ofList (.replicate 300 'x')]

def leaves : Array String := #["a", "b", "directory", "new", "missing", "link", "pipe", "x", "s1", "s2"]
/-- The calls for files, directories and other programs. -/
def other (broken : Nat) : Test Unit := do
  let w ← get
  let inState (p : Open → Bool) : IO UInt32 := do pick (w.mine.filter fun fd => w.k.is fd p)
  let name := (← pick names).toUTF8.push 0
  let leaf := (← pick leaves).toUTF8.push 0
  -- Link and pipe stay, or soon there would be none.
  let gone := (← pick (leaves.extract 0 5 ++ #["s1", "s2"])).toUTF8.push 0
  let dir ← inState (·.phase == .dir)
  let data ← inState (·.phase == .data)
  let pipeIn ← inState fun o => (o.phase == .pipeIn || o.phase == .signals || o.phase == .notices) && o.nonblocking
  let child ← inState (·.phase == .child)
  match ← IO.rand 0 40 with
  | 0 => ask broken (.output .empty 0)
  | 1 => ask broken (.random (.ofNat (← IO.rand 0 256)))
  | 2 =>
    ask broken .arguments; ask broken (.environment "HOME"); ask broken (.environment "NOTHING")
    ask broken (.runnable (← pick #[name, "/bin/true".toUTF8.push 0, "/etc/passwd".toUTF8.push 0, "/".toUTF8.push 0, "/etc/passwd/x".toUTF8.push 0, "/root/x".toUTF8.push 0]))
  | 3 => ask broken .openInput
  | 4 | 5 => ask broken (.openDir (← pick #[name, ".".toUTF8.push 0, ".".toUTF8.push 0]))
  | 6 | 7 => ask broken (.list dir)
  | 8 => ask broken (.makeDir dir gone)
  | 9 => ask broken (.remove dir gone ((← IO.rand 0 1) == 0))
  | 10 => ask broken (.info dir leaf)
  | 11 => ask broken (.move dir gone (← inState (·.phase == .dir)) ((← pick (leaves.extract 0 5)).toUTF8.push 0) ((← IO.rand 0 1) == 0))
  | 12 | 13 => ask broken (.openData name)
  | 14 => ask broken (.readAt data (← pick #[1, 5000]) (← pick #[0, 3, 100000, 0x7fffffffffffffff, 0xffffffffffffffff]))
  | 15 => ask broken (.writeAt data "hello".toUTF8 (← pick #[0, 3, 9]) (← pick #[0, 3, 100000]))
  | 16 => ask broken (.resize data (← pick #[0, 10, 1000000, 0xffffffffffffffff]))
  | 17 => ask broken (.lock data)
  | 18 => ask broken (.stat data); if (← IO.rand 0 20) == 0 then ask broken (.sync data)
  | 19 | 20 => ask broken .pipe
  | 21 | 22 | 23 => ask broken (.setNonblocking (← inState fun o => (o.phase == .pipeIn || o.phase == .pipeOut) && !o.nonblocking))
  | 24 | 25 => ask broken (.recv .pipe pipeIn (← pick #[1, 100, 65536])) s!"{pipeIn}"
  | 26 =>
    let out ← inState fun o => o.phase == .pipeOut && o.nonblocking
    let pending := ((w.k out).map (·.pending)).getD .empty
    if pending.isEmpty then ask broken (.send .pipe out (← pick #[.empty, "abc".toUTF8, ⟨Array.replicate 100000 7⟩]) 0 true) s!"{out}"
    else ask broken (.send .pipe out pending 0 false) s!"{out}, the rest"
  | 27 =>
      let (program, arguments) ← pick #[("/bin/true", []), ("/bin/false", []), ("/bin/cat", []), ("/bin/sleep", ["100"]), ("/bin/echo", ["hello"]), ("/missing", []), ("/etc/passwd", []), ("/", [])]
      let unwatched (p : Phase) : IO UInt32 := inState fun o => o.phase == p && !o.watched
      let input ← unwatched .pipeIn; let output ← unwatched .pipeOut
      let variables ← pick #[none, some [], some ["A=b".toUTF8.push 0, "PATH=/usr/bin".toUTF8.push 0]]
      let errors ← pick #[none, some output, some (← unwatched .pipeOut)]
      ask broken (.spawn (program.toUTF8.push 0) (arguments.map (·.toUTF8.push 0)) variables input output errors) program
      modify fun w => { w with lent := input :: output :: errors.toList ++ w.lent }
  | 28 | 29 | 38 => ask broken (.outcome child) s!"{child}"
  | 30 => ask broken (.signal child (← pick #[9, 15])) s!"{child}"
  | 31 => ask broken .signals
  -- Only to read, or here: the directories that are open get names made and removed.
  | 32 => ask broken (.openFile (← pick #[name, "/etc/passwd".toUTF8.push 0, "/proc/self/fd/0".toUTF8.push 0, "/proc/self/status".toUTF8.push 0, "/etc/shadow".toUTF8.push 0, "/".toUTF8.push 0]) .anywhere)
  | 33 => ask broken (.openDir (← pick #[name, ".".toUTF8.push 0]) .anywhere)
  | 34 => ask broken (.openData name .anywhere)
  | 35 | 36 =>
    ask broken (.createIn dir gone (← pick #[0o600, 0o666, 0o400]))
    ask broken (.setMode (← inState fun o => o.phase == .newFile || o.phase == .data) (← pick #[0o600, 0o755, 0o644]))
  | 37 => ask broken (.info dir itself); if (← IO.rand 0 20) == 0 then ask broken (.sync dir)
  | _ =>
    -- Too many children, or pipes that nobody closes, would leave no room.
    let e ← inState fun o => [.ended, .dir, .data, .newFile, .pipeIn, .pipeOut, .signals, .udp, .notices, .terminal].contains o.phase
    ask broken (.close e) s!"{e}"

/-- This computer, everybody, one that is not ours, and one that needs a zone, which is wrong once. -/
def addresses : Array Ip := #[.here, .four 0, .four 0x7f000009, .four 0x01020304, .six 0 1 0, .six 0 1 0, .six 0 0 0, .six 0x20010db800000000 1 0, .six 0xfe80000000000000 1 0, .six 0xfe80000000000000 1 9999]
instance : Inhabited Ip := ⟨.here⟩
/-- Mostly one where somebody can be. -/
def somewhere (w : World) (fd : UInt32) : IO Ip := do
  let six := ((w.k fd).map (·.six)).getD false
  if (← IO.rand 0 3) == 0 then pick (addresses.filter (·.isSix == six)) else return if six then .six 0 1 0 else .here

/-- More of the network, the terminal, and the computer. -/
def more (broken : Nat) (port : UInt16) : Test Unit := do
  let w ← get
  let inState (p : Open → Bool) : IO UInt32 := do pick (w.mine.filter fun fd => w.k.is fd p)
  let talking ← inState fun o => o.phase == .connected || o.phase == .receiving
  let udp ← inState (·.phase == .udp)
  let near ← inState (·.phase == .freshLocal)
  let any ← inState fun o => o.phase == .terminal || o.phase == .rawTerminal
  let raw ← inState (·.phase == .rawTerminal)
  let place := (← pick #["s1", "s2", "s1", "s2", "a", "missing/s", "a/s", "directory", String.ofList (.replicate 107 'x')]).toUTF8.push 0
  match ← IO.rand 0 30 with
  | 0 => ask broken (.setOption talking (← pick #[.noDelay, .keepAlive, .keepIdle 60, .keepInterval 20, .keepCount 3, .keepIdle 0, .keepCount 1000])) s!"{talking}"
  | 1 => ask broken (.peerAddress talking) s!"{talking}"
  | 2 => ask broken (.peerUser talking) s!"{talking}"
  | 3 | 4 => ask broken (.udp ((← IO.rand 0 1) == 0))
  | 5 => ask broken (.bindUdp udp (← pick addresses) (← pick #[0, port, port, 1])) s!"{udp}"
  | 6 | 7 | 8 => ask broken (.sendTo udp (← pick (addresses ++ #[.here, .here, .here, .four 0xffffffff, .four 0xf0000001, .six 0xff02000000000000 1 0])) (← pick #[port, port, port, 0]) (← pick #[.empty, "abc".toUTF8, ⟨Array.replicate 70000 7⟩])) s!"{udp}"
  | 9 | 10 | 11 => ask broken (.receiveFrom udp (← pick #[1, 65536])) s!"{udp}"
  | 12 | 13 => ask broken .localSocket
  | 14 | 15 => ask broken (.bindLocal near place) s!"{near}"
  | 16 | 17 | 18 => ask broken (.connectLocal near place) s!"{near}"
  | 19 => ask broken .openTerminal
  | 20 => ask broken (.windowSize any) s!"{any}"
  | 21 => ask broken (.rawOn (← inState (·.phase == .terminal)))
  | 22 => ask broken (.rawOff raw) s!"{raw}"
  | 23 => ask broken (.recv .terminal raw 10) s!"{raw}"
  | 24 => ask broken (.setProcess (.name ("real".toUTF8.push 0)))
  | 25 => ask broken (.setLimit (← pick #[.memory, .fileSize, .processor]) (← pick #[0x400000000000, 0xfffffffffffffffe]))
  | 26 => ask broken .system; ask broken .usage
  | 27 => ask broken (.space (← inState (·.phase == .dir)))
  | 28 => ask broken .notices
  | _ => ask broken (.watchDir (← inState (·.phase == .notices)) (← inState (·.phase == .dir)))

/-- Threads that do nothing but answer. Whatever they do, what is open must be just as the table says. -/
partial def twice (crew home : Crew Load Load) : BaseIO Unit := do
  if let .ok (some (l, why)) ← (Call.nextJob crew true).run then
    -- A wrong sum is noticed. 4 is EPERM: an input may be a file, and epoll does not look at those.
    let wrong := (why == 1 && (← IO.monoMsNow) < l.until_) || (l.only && why != 1) || (!l.only && l.until_ == 0 && why != 2) || (why > 2 && why != 4)
    discard (Call.hand home { l with n := 2 * l.n + if wrong then 1 else 0 }).run
  twice crew home
def beginThreads (broken : Nat) : Test Unit := do
  let c : Call (Crew Load Load) := .crew Load Load
  let open_ : Test (List String) := do return (← (← System.FilePath.readDir "/proc/self/fd").toList.filterM fun d => System.FilePath.pathExists s!"/proc/self/fdinfo/{d.fileName}").map (·.fileName)
  let before ← open_
  let .ok crew ← c.run | fail "there are no threads"
  let .ok home ← c.run | fail "there are no threads"
  let hidden := (← open_).filter fun fd => !before.contains fd
  if hidden.length != 6 then fail s!"two lines open {hidden}"
  modify fun w => { w with hidden, home := some home, seen := ("crew ok", 2) :: w.seen }
  ask broken (.bell crew)
  let some bell := (← get).mine.back? | fail "there is no bell"
  -- There is one for each line.
  if let .ok _ ← (Call.bell crew).run then fail "there is a second bell"
  let .ok ear ← Call.epollCreate.run | fail "there is no epoll"
  let .ok _ ← (Call.epollCtl ear .add bell 1 77).run | fail "epoll does not take the bell"
  modify fun w => { w with crew := some (crew, bell), ear, hidden := toString ear :: w.hidden }
  for _ in [0:2] do ask broken (.thread ⟨twice crew home⟩)

def count (key : String) (n : Nat := 1) : Test Unit := modify fun w => { w with seen := (key, ((w.seen.lookup key).getD 0) + n) :: w.seen.filter (·.1 != key) }
/-- One of these bits has changed: the bell rings once for it, and who lies there goes on. -/
def changes (writes : UInt64) : Test Unit := modify fun w => { w with
  changed := w.changed.mapIdx fun i n => if writes &&& (1 <<< i.toUInt64) != 0 then n + 1 else n
  news := if w.watched &&& writes != 0 then 0 :: w.news else w.news, watched := if w.watched &&& writes != 0 then 0 else w.watched
  lies := w.lies.filter (· &&& writes == 0) }
/-- Whether one of these has changed since the last look. -/
def World.newer (w : World) (broken : Nat) (uses : UInt64) (was : Array Nat) : Bool :=
  broken != 28 && (List.range 4).any fun i => uses &&& (1 <<< i.toUInt64) != 0 && w.changed.getD i 0 != was.getD i 0
/-- A function gets just what the one before has left, and its answer comes back. -/
def together (broken : Nat) : Test Unit := do
  let w ← get
  match w.common with
  | none =>
    let .ok c ← (Call.common [1]).run | fail "common has an error"
    modify fun w => { w with common := some (c, [1]) }
  | some (c, l) =>
    let n ← IO.rand 0 1000
    let f (l : List Nat) := (l.sum + n, (n :: l).take 9)
    let bits := (← IO.rand 0 15).toUInt64
    match ← IO.rand 0 3 with
    | 1 =>
      let early := n % 2 == 0
      let .ok (a, seen) ← (Call.attempt c bits fun l => if early then (none, l) else (some (f l).1, (f l).2)).run | fail "attempt has an error"
      if a != (if early then none else some (f l).1) then fail s!"attempt gives {a}"
      unless early do changes bits; modify fun w => { w with common := some (c, (f l).2) }
      modify fun w => { w with looked := some (seen, w.changed) }
      count (if early then "attemptNone ok" else "attempt ok"); return
    | 2 => if let (some (seen, was), some (crew, bell)) := (w.looked, w.crew) then
        unless allowed broken w.k (.watch crew c bits seen bell) do return
        let .ok a ← (Call.watch crew c bits seen bell).run | fail "watch has an error"
        if a != w.newer broken bits was then fail s!"watch says {a}"
        unless a do modify fun w => { w with watched := w.watched ||| bits }
        count s!"watch {a}"; return
    | 3 => if let (some (seen, was), some (crew, _)) := (w.looked, w.crew) then
        -- One bit at least, or nothing would end it.
        let bits := bits ||| 1
        ask broken (.rest crew none none none (some (c, bits, seen)) { n, opens := [] })
        modify fun w => { w with lies := if w.newer broken bits was then w.lies else bits :: w.lies, jobs := w.jobs + 1, want := w.want + 2 * n }; return
    | _ => pure ()
    let call := Call.update c bits f
    let .ok a ← call.run | fail "update has an error"
    changes bits
    let right := if broken == 27 then l.sum else (f l).1
    if a != right then fail s!"update gives {a}, but it must be {right}"
    modify fun w => { w with common := some (c, (f l).2) }
    count "update ok"
def change (box : UInt32) (f : Box → Box) : Test Unit := modify fun w => { w with boxes := w.boxes.map fun b => if b.fd == box then f b else b }
/-- As the next thread knows it by its type. -/
def Tsunagi.Linux.Open.plain (o : Open) : Open := if o.phase == .fresh then o else { o with six := false }
/-- A letter for this address, which must have this answer. -/
def send (broken : Nat) (crew : Crew Load Load) (to : Nat) (plain : Bool := false) : Test Unit := do
  let n ← IO.rand 0 1000
  let w ← get
  let fd ← pick (w.mine.filter fun fd => w.k.is fd fun o => o.phase.portable && o.phase.closable && !o.watched)
  let some_ := if plain || (← IO.rand 0 2) == 0 then [] else (w.k fd).toList.map (fd, ·.plain)
  let c : Call UInt32 := .post crew to { n, opens := some_ }
  unless allowed broken w.k c do return
  let .ok a ← c.run | fail "post has an error"
  let some k := afterwards w.k broken c a | fail "the table says that post never answers this"
  let fds := some_.map (·.1)
  modify fun w => { w with k, mine := w.mine.filter fun fd => (k fd).isSome, away := if a == 0 then fds ++ w.away else w.away }
  modify World.tidy
  if !some_.isEmpty then count s!"postOpen {a}"
  let b := (← get).boxes.find? (·.to == to)
  let right := match b with | none => if broken == 25 then 0 else 2 | some b => if b.letters.length < (if broken == 24 then 4 else 3) then 0 else 1
  if a != right then fail s!"post says {a}, but it must be {right}"
  count s!"post {a}"
  if let (some b, 0) := (b, a) then
    if b.expected then modify fun w => { w with news := b.fd :: w.news }
    change b.fd ({ · with letters := b.letters ++ [(n, fds)], expected := false, parked := false })
/-- What comes out of an inbox is ours again. -/
def takes {α : Type} (broken : Nat) (c : Call α) (a : α) : Test Unit := do
  let some k := afterwards (← get).k broken c a | fail "something in an inbox has the number of something that is open"
  let back := given c a
  modify fun w => { w with k, mine := w.mine ++ back.toArray, away := w.away.filter (!back.contains ·) }
  modify World.tidy
def Load.plain (l : Load) : Nat × List UInt32 := (l.n, l.opens.map (·.1))
/-- All that lay there comes out, nobody gets into it any more, and then it is closed. -/
def shut (broken : Nat) (crew : Crew Load Load) (b : Box) : Test Unit := do
  let c : Call (List Load) := .endBox crew b.fd
  unless allowed broken (← get).k c do return
  let .ok l ← c.run | fail "endBox has an error"
  if l.map Load.plain != b.letters then fail s!"endBox gives {l.map Load.plain}, but there is {b.letters}"
  takes broken c l
  modify fun w => { w with boxes := w.boxes.filter (·.fd != b.fd), old := b.to :: w.old.take 20 }
  count "endBox ok"
  send broken crew b.to
  ask broken (.closeBox crew b.fd) s!"{b.fd}"
/-- What was sent comes out in its order, there is room for just so many, nothing gets into an inbox that was closed, and who waits for a letter hears of it once. -/
def boxes (broken : Nat) : Test Unit := do
  let some (crew, bell) := (← get).crew | return
  let w ← get
  let b ← pick (w.boxes.filter fun b => w.mine.contains b.fd).toArray
  let here := w.mine.contains b.fd && !w.boxes.isEmpty
  match ← IO.rand 0 11 with
  | 0 => if w.boxes.length < 6 then
      let c : Call (UInt32 × Nat) := .openBox crew 3
      let .ok (fd, to) ← c.run | fail "openBox has an error"
      if w.old.contains to || w.boxes.any (·.to == to) then fail s!"two inboxes have the address {to}"
      let some k := afterwards w.k broken c (fd, to) | fail "the table says that openBox never answers this"
      modify fun w => { w with k, mine := w.mine.push fd, boxes := ⟨fd, to, [], false, false⟩ :: w.boxes }
      count "openBox ok"
  | 1 => if here then
      shut broken crew b
  | 2 | 3 | 4 | 5 => if let some b := (← pick (w.boxes.map some).toArray) then send broken crew b.to
  | 6 => unless w.old.isEmpty do send broken crew (← pick w.old.toArray)
  | 7 | 8 =>
    let c : Call (Option Load) := .poll crew b.fd
    if here && allowed broken w.k c then
      let .ok a ← c.run | fail "poll has an error"
      if a.map Load.plain != b.letters.head? then fail s!"poll gives {a.map Load.plain}, but there is {b.letters}"
      takes broken c a
      change b.fd ({ · with letters := b.letters.tail })
      count (if a.isSome then "poll ok" else "pollNone ok")
  | 9 => if here && allowed broken w.k (.expect crew b.fd bell) then
      let .ok a ← (Call.expect crew b.fd bell).run | fail "expect has an error"
      if a == b.letters.isEmpty then fail s!"expect says {a}, but there is {b.letters}"
      change b.fd ({ · with expected := !a })
      count s!"expect {a}"
  | 10 =>
    let .ok ids ← (Call.epollWait w.ear 0).run | fail "epoll does not wait"
    if ids.isEmpty != w.news.isEmpty then fail s!"the bell {if ids.isEmpty then "does not ring" else "rings"}, and the news are {w.news}"
    let .ok l ← (Call.news crew bell).run | fail "news has an error"
    let sorted (l : List UInt32) := l.toArray.qsort (· < ·)
    if sorted l != sorted w.news then fail s!"news says {l}, but it must be {w.news}"
    modify fun w => { w with news := [] }
    count "news ok"
  | _ => if here then
      let n ← IO.rand 1 1000
      ask broken (.rest (α := Unit) crew none none (some b.fd) none { n, opens := [(b.fd, { phase := .inbox, nonblocking := true })] }) s!"{b.fd}"
      change b.fd ({ · with parked := b.letters.isEmpty, expected := false })
      modify fun w => { w with jobs := w.jobs + 1, want := w.want + 2 * n }
/-- Takes the answers, and has again what comes with them. -/
partial def fetch (broken : Nat) : Test Unit := do
  let some home := (← get).home | return
  let c : Call (Option (Load × UInt32)) := .nextJob home false
  let .ok a ← c.run | fail "nextJob has an error"
  let some (l, _) := a | return
  let some k := after (← get).k c a | fail "something that comes back has the number of something that is open"
  let back := l.opens.map (·.1)
  modify fun w => { w with
    k, mine := w.mine ++ back.toArray, away := w.away.filter (!back.contains ·), got := (w.got.1 + 1, w.got.2 + l.n)
    seen := [("nextJob ok", 1), ("cameBack ok", back.length)].foldl (init := w.seen) fun seen (key, n) =>
      (key, ((seen.lookup key).getD 0) + n) :: seen.filter (·.1 != key) }
  modify World.tidy
  fetch broken
def threads (broken : Nat) : Test Unit := do
  let w ← get
  let some (crew, _) := w.crew | return
  if (← IO.rand 0 1) == 0 then boxes broken; return
  if (← IO.rand 0 9) == 0 then together broken; return
  if (← IO.rand 0 2) == 0 then
    -- Until a time, or also until something open is ready. It may be ready for ever, or never.
    let fd ← pick (w.mine.filter fun fd => w.k.is fd fun o => o.phase.portable && o.phase.watchable && !o.watched)
    let some_ := if (← IO.rand 0 2) == 0 then [] else (w.k fd).toList.map (fd, ·.plain)
    let until_ := (← IO.monoMsNow) + (← IO.rand 0 30)
    let n ← IO.rand 1 1000
    let wait := some_.head?.map fun (fd, _) => (fd, (0x40000001 : UInt32))
    let wait := if (← IO.rand 0 1) == 0 then wait else wait.map fun (fd, _) => (fd, 0x40000004)
    let c : Call UInt32 := .rest (α := Unit) crew wait (some until_) none none { n, opens := some_, until_, only := some_.isEmpty }
    unless allowed broken w.k c do return
    ask broken c s!"{some_.map (·.1)}"
    modify fun w => { w with jobs := w.jobs + 1, want := w.want + 2 * n }; return
  if (← IO.rand 0 1) == 0 then
    -- What can go is rare among all that is open.
    let can := w.mine.filter fun fd => w.k.is fd fun o => o.phase.portable && (broken == 22 || !o.watched)
    let some_ := [← pick can, ← pick can].eraseDups.filterMap fun fd => (w.k fd).map (fd, { ·.plain with watched := false })
    let n ← IO.rand 1 1000
    let c : Call UInt32 := .hand crew { n, opens := some_ }
    unless allowed broken w.k c do return
    ask broken c s!"{some_.map (·.1)}"
    modify fun w => { w with jobs := w.jobs + 1, want := w.want + 2 * n }
  else fetch broken
/-- Every job has just one answer. All that went is here again. -/
def endThreads (broken : Nat) : Test Unit := do
  let some (crew, _) := (← get).crew | return
  -- What still waits for a letter gets one.
  for b in (← get).boxes do if b.parked then send broken crew b.to true
  if let some (c, _) := (← get).common then
    -- One at least lies there now.
    let .ok (_, seen) ← (Call.attempt c 15 fun l => ((none : Option Unit), l)).run | fail "attempt has an error"
    ask broken (.rest crew none none none (some (c, 2, seen)) { n := 5, opens := [] })
    modify fun w => { w with lies := 2 :: w.lies, jobs := w.jobs + 1, want := w.want + 10 }
    if (← get).got.1 + (← get).lies.length > (← get).jobs then fail "somebody goes on for whom nothing has changed"
    unless broken == 29 do discard <| (Call.update c 15 fun l => ((), l)).run
  let begun ← IO.monoMsNow
  while (← get).got.1 < (← get).jobs && (← IO.monoMsNow) < begun + 10000 do
    fetch broken
    IO.sleep 1
  for b in (← get).boxes do shut broken crew b
  let w ← get
  unless w.got == (w.jobs, w.want) do fail s!"threads: {w.jobs} jobs and {w.want}, but the answers are {w.got}"
  unless w.away.isEmpty do fail s!"{w.away} did not come back"

/-- What cannot be taken back. After it nobody can look in /proc. -/
def last (broken : Nat) : Test Unit := do
  let path (s : String) := s.toUTF8.push 0
  let one (p : Phase) : Test UInt32 := do let w ← get; return (w.mine.find? fun fd => w.k.is fd (·.phase == p)).getD 0
  let w ← get
  for fd in w.mine do if fd != w.epoll then ask broken (.close fd)
  for fd in w.mine do if w.k.is fd (·.phase == .bell) then if may w.k (.close fd) then fail "the bell can be closed"
  ask broken .pipe; ask broken (.openDir (path ".")); ask broken (.openData (path "last"))
  let start (name : String) (note := "") : Test Unit := do ask broken (.spawn (path name) [] none (← one .pipeIn) (← one .pipeOut) none) note
  start "/missing"; start "/bin/true"
  let data ← one .data
  ask broken (.setLimit .fileSize 3); ask broken (.writeAt data "hello".toUTF8 0 9); ask broken (.resize data 100); ask broken (.setLimit .fileSize 1000000)
  ask broken (.setProcess .noNewPrivileges); ask broken (.setProcess .notDumpable)
  let old := (((← IO.FS.readFile "/proc/sys/kernel/osrelease").takeWhile (· != '.')).toString.toNat?.getD 0) < 7
  for _ in [0:20] do
    ask broken .confine
    -- Before 7.0 it has to say no, always: it must not hold for one thread only.
    if old && !((← get).log.headD "").startsWith "confine() = 95" then fail "confine does not say no on an old kernel"
  if old then return
  ask broken (.openFile (path "last")); ask broken (.create (path "new2")); ask broken (.info (← one .dir) (path "last"))
  -- This is what `confine` promises.
  start "/bin/true" "after confine"
  unless ((← get).log.headD "").startsWith "spawn(after confine) = 13" do fail "confine does not hold for programs"
  ask broken (.openFile (path "/etc/hostname") .anywhere)
  unless ((← get).log.headD "").startsWith "openFileAnywhere() = 13" do fail "confine does not hold for files anywhere"
  for file in ["/etc/resolv.conf", "/etc/hosts"] do if (← System.FilePath.pathExists file) then
    ask broken (.openFile (path file) .anywhere)
    if ((← get).log.headD "").startsWith "openFileAnywhere() = 13" then fail "after confine nobody knows the servers for names"
  ask broken (.openFile (path "/proc/self/statm") .anywhere)
  if ((← get).log.headD "").startsWith "openFileAnywhere() = 13" then fail "after confine nobody knows how much memory there is"
  ask broken (.openDir (path "/proc/self") .anywhere)
  if ((← get).log.headD "").startsWith "openDirAnywhere() = 13" then fail "after confine nobody knows how much is open"
  for file in ["/proc/self/environ", "/proc/self/status", "/proc/self/mem", "/proc/meminfo"] do
    ask broken (.openFile (path file) .anywhere)
    unless ((← get).log.headD "").startsWith "openFileAnywhere() = 13" do fail s!"confine does not hold for {file}"
  if (← IO.FS.readFile "/etc/hostname" |>.toBaseIO).isOk then fail "confine does not hold for files"

/-- One program from its start to its end, while there is room: later there may be too few descriptors to start any. -/
def program (broken : Nat) : Test Unit := do
  ask broken .pipe; ask broken .pipe
  let ends (p : Phase) : Test (List UInt32) := do let w ← get; return w.mine.toList.filter fun fd => w.k.is fd (·.phase == p)
  let r ← ends .pipeIn; let w ← ends .pipeOut
  ask broken (.spawn ("/bin/true".toUTF8.push 0) [] (some []) r[0]! w[0]! w[1]?) "the first"
  let child := ((← ends .child)[0]?).getD 0
  for _ in [0:100] do if (← get).k.is child (·.phase == .child) then IO.sleep 10; ask broken (.outcome child) s!"{child}"
  if (← get).k.is child (·.phase == .child) then fail "the first program does not end"

def one (broken : Nat) (base : Nat) (big : ByteArray) : Test Unit := do
  let w ← get
  let fd ← pick w.mine
  -- Most calls need a certain state. Without this, few of the random calls would be allowed.
  let inState (p : Open → Bool) : IO UInt32 := do pick (w.mine.filter fun fd => w.k.is fd p)
  let connected ← inState (·.phase == .connected)
  let port : UInt16 := .ofNat (base + (← IO.rand 0 3))
  let name := (← pick names).toUTF8.push 0
  if (← IO.rand 0 30) == 0 then threads broken
  let kind ← IO.rand 0 5
  if kind < 2 then other broken else if kind == 2 then more broken port else
  match ← IO.rand 0 38 with
  | 0 | 1 => ask broken (.socket ((← IO.rand 0 1) == 0) ((← IO.rand 0 1) == 0))
  | 2 => ask broken (.setOption fd (← pick #[.reuse, .share, .sendBuffer 4096, .receiveBuffer 1])) s!"{fd}"
  -- SO_REUSEADDR, or old connections keep the port for a minute, and there would soon be no new ones.
  | 3 | 4 =>
    let f ← inState (·.phase == .fresh); ask broken (.setOption f .reuse)
    if (← IO.rand 0 3) == 0 then ask broken (.setOption f .share)
    let a ← somewhere w f; ask broken (.bind f a port) s!"{a.text}, {port}"
  | 5 | 6 => ask broken (.listen (← inState (·.phase == .bound)) (.ofNat (← IO.rand 0 4)))
  | 7 => ask broken (.setNonblocking fd) s!"{fd}"
  | 8 | 9 | 10 => let l ← inState (·.phase == .listening); ask broken (.accept l) s!"{l}"
  | 11 | 12 | 13 | 14 => let c ← inState fun o => o.phase == .fresh && o.nonblocking; let a ← somewhere w c; ask broken (.connect c a port) s!"{c}, {a.text}, {port}"
  | 15 | 16 => let c ← inState (·.phase == .connecting); ask broken (.peer c) s!"{c}"
  | 34 => ask broken (.problem fd) s!"{fd}"
  | 35 => ask broken (.endSending connected) s!"{connected}"
  | 36 => let c ← inState (·.phase == .receiving); ask broken (.recv .socket c 100) s!"{c}"
  | 17 => ask broken (.peer connected) s!"{connected}"
  | 18 | 19 | 20 => ask broken (.recv .socket (← pick #[connected, connected, fd]) (← pick #[1, 100, 65536])) s!"{connected}"
  | 21 | 22 =>
    let pending := ((w.k connected).map (·.pending)).getD .empty
    if pending.isEmpty then let b ← pick #[ByteArray.empty, "abc".toUTF8, big]; ask broken (.send .socket connected b 0 true) s!"{connected}, {b.size}"
    -- The rest may begin at any place.
    else let before ← pick #[ByteArray.empty, "12345".toUTF8]; ask broken (.send .socket connected (before ++ pending) before.size false) s!"{connected}, the rest"
  | 23 | 24 | 25 => if fd != w.epoll then ask broken (.close fd) s!"{fd}"
  | 26 | 27 => if !w.lent.contains fd then ask broken (.epollCtl w.epoll (← pick #[.add, .change, .add, .change, .remove]) fd (← pick #[0, 1, 5, 0x40000004]) (.ofNat (← IO.rand 0 9))) s!"{fd}"
  | 28 => ask broken (.epollWait w.epoll (.ofNat (← IO.rand 0 1)))
  | 29 => if (← IO.rand 0 1) == 0 then ask broken (.openFile name) else ask broken (.create name)
  | 30 => let f ← inState (·.phase == .file); ask broken (.read f (← pick #[1, 5000])) s!"{f}"; ask broken (.stat f)
  | 31 => ask broken (.write (← inState (·.phase == .newFile)) "hello".toUTF8 (← pick #[0, 3, 9]))
  | 37 => if (← IO.rand 0 9) == 0 then ask broken (.sync (← inState fun o => o.phase == .file || o.phase == .newFile))
  | 38 => ask broken .clock; ask broken (.print .empty)
  | 32 => ask broken (.rename name ((← pick names).toUTF8.push 0))
  | _ => ask broken .now

def main (args : List String) : IO UInt32 := do
  let arg (i : Nat) := ((args[i]?).bind (·.toNat?)).getD 0
  IO.setRandSeed (arg 0)
  -- Its writing end stays open for ever.
  if let .ok fd ← Call.run .signals then let _ ← Call.run (.close fd)
  let others := (← System.FilePath.readDir "/proc/self/fd").toList.map (·.fileName)
  let others ← others.filterM fun fd => System.FilePath.pathExists s!"/proc/self/fdinfo/{fd}"
  let big : ByteArray := ⟨Array.replicate 3000000 7⟩
  let test : Test Unit := do
    ask 0 .epollCreate
    modify fun w => { w with epoll := w.mine[0]! }
    program (arg 2)
    beginThreads (arg 2)
    let mut checks := 0
    for i in List.range (arg 1) do
      one (arg 2) (18190 + 4 * (arg 0 % 4)) big
      -- With no descriptor left, nobody can read in /proc.
      if i % 20 == 0 then
        if (← get).mine.size + (← get).away.length + others.length + 13 < arg 3 then compare others; checks := checks + 1
    endThreads (arg 2)
    if arg 2 == 0 || arg 2 == 9 then last (arg 2)
    modify fun w => { w with seen := ("looks in/proc", checks) :: w.seen }
  try
    let (_, w) ← test.run {}
    for (key, n) in w.seen.toArray.qsort (·.1 < ·.1) do IO.println s!"{key} {n}"
    return 0
  catch e => IO.println e; return 1
