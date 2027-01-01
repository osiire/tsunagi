module
public import Tsunagi.Linux.Ip
/-! **What we assume about Linux, all in one place.** For each system call: when we may make it (`may`),
what it can answer, and how things are afterwards (`after`, `failed`). What is proved is proved
for every answer that is possible here.
`tests/linux/Real.lean` makes random calls and compares this table with the real kernel.

The part on connections was also read in the source of the kernel: Ubuntu 7.0.0-56.56, which is Linux
7.0.14 (`/proc/version_signature`; the number that `uname` shows is not enough). -/

@[expose] public section
namespace Tsunagi.Linux

inductive Phase
  /-- A TCP socket on which nothing has happened. -/
  | fresh
  /-- The same for connections inside of this computer (AF_UNIX), which have a file as address. -/
  | freshLocal
  | bound | listening
  /-- `connect` has begun. Nobody knows yet how it ends. -/
  | connecting
  /-- It was connected once. The other side may have ended or broken it since then: only the next call
  tells. -/
  | connected
  /-- We have ended what we send. The other side may still send. -/
  | receiving
  /-- A call has said that it failed. Linux says so only once: after that, `recv` answers like at a normal
  end. So we may not ask again. -/
  | broken
  | file
  /-- A file that is being written. -/
  | newFile
  /-- A file that is read and written at any place. -/
  | data
  /-- A directory, to name things in it. -/
  | dir
  /-- Where one reads what others write: a pipe, or what the program was given as input. -/
  | pipeIn
  /-- The other end. -/
  | pipeOut
  /-- Tells when somebody wants the program to end. -/
  | signals
  /-- A program that we started. It must be asked how it ended: until then Linux keeps it, also if it is over. -/
  | child
  /-- One that was asked. -/
  | ended
  /-- A UDP socket: single messages, each with an address. They can get lost. -/
  | udp
  /-- The terminal of whoever started the program. -/
  | terminal
  /-- The same, and each key comes at once and is not shown. If that stayed, nobody could work with the terminal
  after the program. So it cannot be closed like that. -/
  | rawTerminal
  /-- Tells what changes in a directory: inotify. -/
  | notices
  | epoll
  /-- Tells that a thread has an answer. The threads ring it, so it stays open as long as the program. -/
  | bell
  /-- Where one actor gets what others send it. This is nothing of Linux: `sys.c` keeps it, and gives numbers from 2^31 on, which Linux never does. So
  what is true of all that is open is true of it too: it is there once, and somebody has to close it. -/
  | inbox
  deriving DecidableEq, Repr

def Phase.isSocket : Phase → Bool
  | .fresh | .freshLocal | .bound | .listening | .connecting | .connected | .receiving => true
  | _ => false
/-- What epoll can look at. An input may be a file, which epoll refuses with EPERM. -/
def Phase.watchable (p : Phase) : Bool := p.isSocket || p == .pipeIn || p == .pipeOut || p == .signals || p == .child
  || p == .udp || p == .terminal || p == .rawTerminal || p == .notices || p == .bell
/-- Whether nothing is forgotten when it is closed. -/
def Phase.closable (p : Phase) : Bool := p != .child && p != .rawTerminal && p != .bell && p != .inbox
/-- What one thread can hand to another. The rest belongs to the thread that began it, or to the whole program. -/
def Phase.portable (p : Phase) : Bool := p == .fresh || p == .bound || p == .listening || p == .connecting || p == .connected || p == .receiving || p == .file || p == .data
  || p == .pipeIn || p == .pipeOut || p == .child || p == .udp || p == .notices || p == .inbox

/-- What the kernel knows of an open file descriptor. -/
structure Open where
  phase : Phase
  /-- Calls that would have to wait return EAGAIN. -/
  nonblocking : Bool := false
  /-- Whether epoll knows it. -/
  watched : Bool := false
  /-- What we wanted to send and Linux has not taken yet. Linux does not know of it, but our side must not
  forget it: nothing else may come before it. -/
  pending : ByteArray := .empty
  /-- For a TCP socket on which nothing has happened: whether it is for IPv6 addresses. -/
  six : Bool := false
  deriving DecidableEq

/-- What this process has open. Descriptors that are not ours (such as 0, 1 and 2) are not there. -/
abbrev Kernel := UInt32 → Option Open
def Kernel.empty : Kernel := fun _ => none
/-- Whether something open is what `c` says. That it returns at once may be left out: then nobody counts on it any more. The epoll of
the thread must not know it, since the next thread has another one. -/
def Open.fits (o c : Open) : Bool :=
  o.phase == c.phase && c.phase.portable && (!c.nonblocking || o.nonblocking) && !o.watched && !c.watched && decide (o.pending = c.pending) && (c.phase != .fresh || o.six == c.six)
def Kernel.set (k : Kernel) (fd : UInt32) (o : Option Open) : Kernel := fun x => if x = fd then o else k x

inductive Watch | add | change | remove deriving DecidableEq, Repr
/-- What bytes go through. Linux has other calls for sockets and for pipes, with the same promises. -/
inductive Way | socket | pipe | terminal deriving DecidableEq, Repr
def Way.receives : Way → Phase → Bool
  | .socket, p => p == .connected || p == .receiving
  | .pipe, p => p == .pipeIn || p == .signals || p == .notices
  | .terminal, p => p == .rawTerminal
/-- Whether it is still what it was after an error. -/
def Way.stays : Way → Bool | .terminal => true | _ => false
def Way.sends : Way → Phase → Bool | .socket, p => p == .connected | .pipe, p => p == .pipeOut | .terminal, _ => false

/-! Some system calls are many in one: a number says what is meant, and the kind of the rest depends on it. Here each
use that we know has an entry of its own. The numbers are in `sys.c`, or next to it. -/

/-- setsockopt, for a connection or what becomes one. -/
inductive SocketOption
  /-- SO_REUSEADDR: the port may still have old connections. -/
  | reuse
  /-- SO_REUSEPORT: other programs of the same user that say so too can have the same port, and Linux gives each new connection to one of them. -/
  | share
  | sendBuffer (bytes : UInt32)
  | receiveBuffer (bytes : UInt32)
  /-- TCP_NODELAY: small pieces go out at once. -/
  | noDelay
  /-- SO_KEEPALIVE: Linux asks a silent other side now and then whether it is still there. -/
  | keepAlive
  /-- After so many seconds of silence. -/
  | keepIdle (seconds : UInt32)
  /-- And then each so many seconds. -/
  | keepInterval (seconds : UInt32)
  /-- After so many questions without an answer the connection is broken. -/
  | keepCount (questions : UInt32)
  deriving DecidableEq, Repr
/-- The level, the option and the value. -/
def SocketOption.numbers : SocketOption → UInt32 × UInt32 × UInt32
  | .reuse => (1, 2, 1) | .share => (1, 15, 1) | .sendBuffer n => (1, 7, n) | .receiveBuffer n => (1, 8, n) | .noDelay => (6, 1, 1) | .keepAlive => (1, 9, 1)
  | .keepIdle n => (6, 4, n) | .keepInterval n => (6, 5, n) | .keepCount n => (6, 6, n)

/-- prctl. None of these can be taken back but the name. -/
inductive ProcessOption
  /-- How `ps` and `top` call the program: at most 15 bytes. -/
  | name (name : ByteArray)
  /-- No program that we start can get more rights than we have, not even with setuid. -/
  | noNewPrivileges
  /-- Others of the same user cannot look into our memory. -/
  | notDumpable
  deriving DecidableEq

/-- setrlimit. What is over it fails; only too much processor time ends the program (SIGXCPU). Programs that we start have the same limit. -/
inductive Limit
  /-- Bytes of address space. -/
  | memory | files | processes
  /-- Bytes in one file. -/
  | fileSize
  /-- Seconds of processor time. -/
  | processor
  deriving DecidableEq, Repr

structure System where
  /-- Bytes of memory. -/
  memory : Nat
  free : Nat
  /-- How many programs want to run, in hundredths, over the last minute. -/
  load : Nat
  /-- Seconds since the start. -/
  running : Nat
  deriving Repr, Inhabited

/-- What is known of a file without opening it. -/
structure Info where
  /-- S_IFREG, S_IFDIR and so on. -/
  type : UInt32
  size : Nat
  /-- When it was changed, in seconds since 1970. -/
  changed : Nat
  /-- The permissions. -/
  mode : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Where the name of a file may lead. `below`: nowhere but below the directory where the program runs, also not by a link.
`anywhere`: as everywhere in Linux. Links in /proc that open what a program has open are never followed. -/
inductive Reach | below | anywhere deriving DecidableEq, Repr, Inhabited

/-- Whose certificates count, and one end of a secret connection. OpenSSL keeps them (`tls.c`). -/
opaque TrustPointed : NonemptyType
def Trust : Type := TrustPointed.type
instance : Nonempty Trust := TrustPointed.property
opaque SessionPointed : NonemptyType
def Session : Type := SessionPointed.type
instance : Nonempty Session := SessionPointed.property

/-- What a server shows of itself: its certificate, and the key that nobody else has. -/
opaque IdentityPointed : NonemptyType
def Identity : Type := IdentityPointed.type
instance : Nonempty Identity := IdentityPointed.property

/-- A name that a certificate can be asked for. An empty one would mean "any" to OpenSSL, one with a dot before it
"anything below", and it would not see what comes after a zero byte. -/
def isHost (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize < 254 && s.toList.all (fun c => c.isAlphanum || c == '.' || c == '-' || c == ':') && !s.startsWith "."

/-- What is open in something that goes from one thread to another, and in what state. There is one instance for each type, so whoever
gets it reads the same out of it as whoever gave it. -/
class Carried (α : Type) where
  opens : α → List (UInt32 × Open)
instance {α β : Type} [Carried α] : Carried (α × β) where opens a := Carried.opens a.1
instance {α : Type} [Carried α] : Carried (Option α) where opens | some a => Carried.opens a | none => []
/-- Where jobs lie until a thread has time, and answers until somebody fetches them, and what is sent to an inbox. All threads have the same one. -/
opaque CrewPointed (job answer letter : Type) : NonemptyType
def Crew (job answer letter : Type) : Type := (CrewPointed job answer letter).type
instance {job answer letter : Type} : Nonempty (Crew job answer letter) := (CrewPointed job answer letter).property
/-- A value that all threads share. It is only touched with a lock, by one function at a time. -/
opaque CommonPointed (α : Type) : NonemptyType
def Common (α : Type) : Type := (CommonPointed α).type
instance {α : Type} : Nonempty (Common α) := (CommonPointed α).property
/-- What a thread does. The table does not look into it: whoever starts a thread shows that this makes only calls that it may
make, beginning with nothing open. Then `Threads.lean` says that nobody is in the way of anybody. -/
structure Duty where
  run : BaseIO Unit

/-- The system calls. `Sys.lean` makes them, one for one. The type is that of the answer. -/
inductive Call : Type → Type 1
  /-- For TCP. One with `six` is for IPv6 addresses. If it listens at `::`, it hears both kinds (IPV6_V6ONLY is off). -/
  | socket (nonblocking six : Bool) : Call UInt32
  | setOption (fd : UInt32) (option : SocketOption) : Call UInt32
  /-- To a port of this computer. Who can reach it depends on the address: with 127.0.0.1 or ::1 nobody else, with 0.0.0.0 or ::
  everybody. -/
  | bind (fd : UInt32) (ip : Ip) (port : UInt16) : Call UInt32
  | listen (fd backlog : UInt32) : Call UInt32
  | setNonblocking (fd : UInt32) : Call UInt32
  /-- The new connection is nonblocking. -/
  | accept (fd : UInt32) : Call UInt32
  | connect (fd : UInt32) (ip : Ip) (port : UInt16) : Call UInt32
  /-- Whether there is another side: getpeername. -/
  | peer (fd : UInt32) : Call UInt32
  /-- What went wrong with a socket (SO_ERROR), or 0. Linux forgets it then. -/
  | problem (fd : UInt32) : Call UInt32
  /-- Tells the other side that nothing more will come: shutdown(SHUT_WR). -/
  | endSending (fd : UInt32) : Call UInt32
  | recv (way : Way) (fd most : UInt32) : Call ByteArray
  /-- Offers `bytes` from place `sent` on. `fresh`: this begins something new. Otherwise it goes on with what
  is pending. -/
  | send (way : Way) (fd : UInt32) (bytes : ByteArray) (sent : Nat) (fresh : Bool) : Call UInt32
  | close (fd : UInt32) : Call UInt32
  | epollCreate : Call UInt32
  | epollCtl (epoll : UInt32) (what : Watch) (fd events : UInt32) (id : UInt64) : Call UInt32
  | epollWait (epoll milliseconds : UInt32) : Call (Array Nat)
  | openFile (name : ByteArray) (reach : Reach := .below) : Call UInt32
  | create (name : ByteArray) : Call UInt32
  | read (fd most : UInt32) : Call ByteArray
  | write (fd : UInt32) (bytes : ByteArray) (written : UInt64) : Call UInt32
  | rename (old new : ByteArray) : Call UInt32
  | stat (fd : UInt32) : Call (UInt32 × Nat)
  /-- Waits until the disk has all of a file, or the names in a directory: fsync. -/
  | sync (fd : UInt32) : Call UInt32
  /-- Milliseconds since 1970. This clock can be set, so it may jump. -/
  | clock : Call Nat
  /-- Writes to descriptor 2, which is not ours but that of whoever started us. If nobody reads there, for
  example since a pipe is full, the whole program waits. -/
  | print (bytes : ByteArray) : Call UInt32
  /-- Milliseconds since the start of the computer. -/
  | now : Call Nat
  /-- Writes to descriptor 1, what comes after the first `written` bytes. The same is true as for `print`. -/
  | output (bytes : ByteArray) (written : UInt64) : Call UInt32
  /-- Bytes that nobody can guess: getrandom. -/
  | random (size : UInt32) : Call ByteArray
  /-- What the program was started with, but for its own name. -/
  | arguments : Call (List String)
  | environment (name : String) : Call (Option String)
  /-- Whether this is a file that we may run: 1, or 0 for a directory or a device. Links are followed. -/
  | runnable (name : ByteArray) : Call UInt32
  /-- What the program gets as input (descriptor 0), opened once more. So we can read without waiting, and whoever
  else has it does not notice. -/
  | openInput : Call UInt32
  -- Files. What changes a directory gets that directory and one name in it, so no link can lead it to another place.
  | openDir (name : ByteArray) (reach : Reach := .below) : Call UInt32
  /-- The next names in a directory, as Linux writes them (getdents64). Nothing at the end. -/
  | list (dir : UInt32) : Call ByteArray
  | makeDir (dir : UInt32) (name : ByteArray) : Call UInt32
  /-- unlinkat. `directory`: only an empty directory; otherwise anything but a directory. -/
  | remove (dir : UInt32) (name : ByteArray) (directory : Bool) : Call UInt32
  /-- Does not follow a link. The name `.` is the directory itself. -/
  | info (dir : UInt32) (name : ByteArray) : Call Info
  /-- renameat2. Without `replace` nothing is overwritten. -/
  | move (dir : UInt32) (name : ByteArray) (toDir : UInt32) (new : ByteArray) (replace : Bool) : Call UInt32
  /-- To read and write at any place. Makes the file if there is none. -/
  | openData (name : ByteArray) (reach : Reach := .below) : Call UInt32
  /-- Makes a file that was not there, to write to it: O_EXCL. The umask takes away some of `mode`. -/
  | createIn (dir : UInt32) (name : ByteArray) (mode : UInt32) : Call UInt32
  /-- Who may read, write and run it, as in `Info.mode`: fchmod. -/
  | setMode (fd mode : UInt32) : Call UInt32
  | readAt (fd most : UInt32) (offset : UInt64) : Call ByteArray
  /-- Writes what comes after the first `written` bytes to the place `offset`. -/
  | writeAt (fd : UInt32) (bytes : ByteArray) (written offset : UInt64) : Call UInt32
  | resize (fd : UInt32) (size : UInt64) : Call UInt32
  /-- Nobody else can lock the file until this is closed: flock. EAGAIN: somebody has it. -/
  | lock (fd : UInt32) : Call UInt32
  -- Other programs.
  /-- Two ends: first the one to read from. -/
  | pipe : Call (UInt32 × UInt32)
  /-- Starts a program with these ends as its input and output. All else that we have open it does not get, but for where our errors go, unless `errors` is another end for that.
  It gets our environment, unless `variables` says another one, each like `NAME=value`. -/
  | spawn (program : ByteArray) (arguments : List ByteArray) (variables : Option (List ByteArray)) (input output : UInt32) (errors : Option UInt32) : Call UInt32
  /-- How it ended, or none if it runs still. 256 and more: a signal ended it. -/
  | outcome (child : UInt32) : Call (Option Nat)
  /-- 15 asks it to end (SIGTERM), and 9 ends it (SIGKILL). -/
  | signal (child number : UInt32) : Call UInt32
  /-- From now on SIGINT, SIGTERM and SIGHUP do not end the program. Their numbers can be read here, a byte each.
  When this is closed, the next one ends the program again. -/
  | signals : Call UInt32
  -- More for the network.
  /-- Who the other side is. 0.0.0.0 and 0 inside of this computer. -/
  | peerAddress (fd : UInt32) : Call (Ip × UInt16)
  /-- The user of the other side, if it is on this computer and not TCP: SO_PEERCRED. -/
  | peerUser (fd : UInt32) : Call UInt32
  /-- One with `six` can send to both kinds of addresses, and the other only to IPv4: else it is EAFNOSUPPORT. -/
  | udp (six : Bool) : Call UInt32
  | bindUdp (fd : UInt32) (ip : Ip) (port : UInt16) : Call UInt32
  | sendTo (fd : UInt32) (ip : Ip) (port : UInt16) (bytes : ByteArray) : Call UInt32
  | receiveFrom (fd most : UInt32) : Call (ByteArray × Ip × UInt16)
  | localSocket : Call UInt32
  /-- Makes the file. If there is one already, it is EADDRINUSE. -/
  | bindLocal (fd : UInt32) (name : ByteArray) : Call UInt32
  | connectLocal (fd : UInt32) (name : ByteArray) : Call UInt32
  -- The terminal.
  | openTerminal : Call UInt32
  /-- Lines and columns: ioctl(TIOCGWINSZ). -/
  | windowSize (fd : UInt32) : Call (UInt32 × UInt32)
  /-- ioctl(TCGETS) and ioctl(TCSETS). `sys.c` keeps how it was: a program has only one terminal. -/
  | rawOn (fd : UInt32) : Call UInt32
  | rawOff (fd : UInt32) : Call UInt32
  -- What concerns the program itself, or the whole computer.
  | setProcess (option : ProcessOption) : Call UInt32
  | setLimit (limit : Limit) (value : UInt64) : Call UInt32
  /-- From now on the program can reach no file but those below the directory where it runs, and can start no other
  program: landlock. What is open stays open. -/
  | confine : Call UInt32
  /-- sysinfo -/
  | system : Call System
  /-- Milliseconds of processor time, and the most bytes of memory so far: getrusage. -/
  | usage : Call (Nat × Nat)
  /-- Bytes on the disk of a directory that are free for us, and all. -/
  | space (dir : UInt32) : Call (Nat × Nat)
  | notices : Call UInt32
  /-- What is made, changed, moved or removed in this directory comes to `fd` from now on. -/
  | watchDir (fd dir : UInt32) : Call UInt32
  -- Threads. The first ones are eventfd and what the C library does to start a thread. The others are a line with a lock
  -- (futex), and `report` and `reports` also write and read the eventfd.
  /-- With the bell: it is readable when there is an answer. -/
  | crew (job answer letter : Type) : Call (Crew job answer letter × UInt32)
  /-- One more thread. It has no signals, and it ends when the program ends. -/
  | thread (duty : Duty) : Call UInt32
  /-- What is open in it belongs to nobody from then on, until somebody gets it. -/
  | hand {job answer letter : Type} [Carried job] (crew : Crew job answer letter) (what : job) : Call UInt32
  /-- The next job, if there is one, and why it goes on, if it has rested: 0: what it waited for is ready. 1: it is late. 2: look again, or it is new. From 3 on: epoll has refused, with the error 3 less. Nobody may rely on that being true.
  With `wait` it sleeps until there is a job, so this is for a thread that has nothing else. -/
  | nextJob {job answer letter : Type} [Carried job] (crew : Crew job answer letter) (wait : Bool) : Call (Option (job × UInt32))
  | report {job answer letter : Type} [Carried answer] (crew : Crew job answer letter) (what : answer) : Call UInt32
  /-- All answers that are there. It does not wait. -/
  | reports {job answer letter : Type} [Carried answer] (crew : Crew job answer letter) (bell : UInt32) : Call (List answer)
  -- What is sent. All of this is memory with a lock, and rings such a bell.
  /-- An inbox for so many letters, and its address. No two have the same address, also not one after the other. -/
  | openBox {job answer letter : Type} (crew : Crew job answer letter) (most : UInt32) : Call (UInt32 × Nat)
  /-- Nothing comes into it any more, and its address fits nothing from then on. All that lay in it is given out, the oldest first. -/
  | endBox {job answer letter : Type} [Carried letter] (crew : Crew job answer letter) (box : UInt32) : Call (List letter)
  /-- What still lies in it is forgotten, so first comes `endBox`. -/
  | closeBox {job answer letter : Type} (crew : Crew job answer letter) (box : UInt32) : Call UInt32
  /-- 0: it lies there, and what is open in it belongs to nobody until somebody gets it. 1: there are as many as there may be. 2: there is no such inbox any more. With 1 and 2 nothing has changed. It does not wait. -/
  | post {job answer letter : Type} [Carried letter] (crew : Crew job answer letter) (to : Nat) (what : letter) : Call UInt32
  /-- The oldest letter, if there is one. It does not wait. -/
  | poll {job answer letter : Type} [Carried letter] (crew : Crew job answer letter) (box : UInt32) : Call (Option letter)
  /-- The bell rings when there is a letter in it, once. `true`: there is one already. -/
  | expect {job answer letter : Type} (crew : Crew job answer letter) (box bell : UInt32) : Call Bool
  /-- In which inboxes something came for which this bell should ring. 0 is no inbox: what is shared has changed. -/
  | news {job answer letter : Type} (crew : Crew job answer letter) (bell : UInt32) : Call (List UInt32)
  /-- Like `hand`, but `what` is a job for somebody only when the first of these has happened, which may be so already: epoll says one of these events of something that is open in it, the clock of `now` says `until_`,
  there is a letter in an inbox that is open in it, or one of `uses` of something shared has changed since `seen`. -/
  | rest {α job answer letter : Type} [Carried job] (crew : Crew job answer letter) (fd : Option (UInt32 × UInt32)) (until_ : Option Nat) (box : Option UInt32) (cells : Option (Common α × UInt64 × UInt64)) (what : job) : Call UInt32
  -- What is shared. This is memory with a lock. `writes` and `uses` say which parts of the value it is about, with a bit for each. Two parts may have the
  -- same one: then somebody looks once more than they must. Nothing else depends on them.
  | common {α : Type} (first : α) : Call (Common α)
  /-- Puts what `f` makes of the value in its place, and gives the rest. In between nobody else sees it. `f` can only calculate, so nobody waits for anything while it has the lock. -/
  | update {α β : Type} (common : Common α) (writes : UInt64) (f : α → β × α) : Call β
  /-- The same, but `f` may say that it is too early: `none`, and then it gives the value as it was. The number says when that was, for the next two calls. -/
  | attempt {α β : Type} (common : Common α) (writes : UInt64) (f : α → Option β × α) : Call (Option β × UInt64)
  /-- The bell rings when one of `uses` changes, once, and `news` says 0. `true`: one has changed since `seen` already. -/
  | watch {α job answer letter : Type} (crew : Crew job answer letter) (common : Common α) (uses seen : UInt64) (bell : UInt32) : Call Bool
  -- TLS. This is OpenSSL and not Linux: it changes a session, but touches nothing that is open. So what it says about
  -- the other side is believed, not proved.
  /-- From certificates as PEM. -/
  | tlsTrust (pem : ByteArray) : Call Trust
  /-- We are the one who connects. `host` must stand in the certificate. -/
  | tlsBegin (trust : Trust) (host : String) : Call Session
  /-- A certificate, those between it and somebody who is trusted, and the key, as PEM. -/
  | tlsIdentity (certificates key : ByteArray) : Call Identity
  /-- All certificates of both. The client says which name it wants, and gets the one for it, or else the first of all. -/
  | tlsJoin (first second : Identity) : Call Identity
  /-- We are the one who was called. Who calls does not show a certificate. -/
  | tlsGreet (identity : Identity) : Call Session
  /-- Which protocols we speak over it (ALPN), the best first: each name with one byte before it that says how long it is. Before the first `tlsShake`.
  If the client names some and we speak none of these, there will be no connection. -/
  | tlsOffer (session : Session) (names : ByteArray) : Call UInt32
  /-- On which of them both have agreed, after the last `tlsShake`. Nothing if one side has not named any. -/
  | tlsAgreed (session : Session) : Call ByteArray
  /-- Goes on until something must come from the other side: 0. Then 1: all is secret, and if we have called, the certificate is good. -/
  | tlsShake (session : Session) : Call UInt32
  /-- What came from the other side. -/
  | tlsGive (session : Session) (bytes : ByteArray) : Call UInt32
  /-- What the other side must get. -/
  | tlsTake (session : Session) : Call ByteArray
  /-- All that is there in the clear: `none` when the other side has said that this was all. -/
  | tlsRead (session : Session) : Call (Option ByteArray)
  | tlsWrite (session : Session) (bytes : ByteArray) : Call UInt32
  /-- Says that this was all. The other side cannot tell an end without it from somebody who cuts. -/
  | tlsEnd (session : Session) : Call UInt32
  /-- What the certificates of the other side say about where the lists of those are that were called back (DER of
  CRLDistributionPoints, one after the other). -/
  | tlsLists (session : Session) : Call ByteArray
  /-- Looks into such lists (DER, one after the other). 0: no certificate that names a list is on it. 23: one was called back.
  All others: we do not know, and the number says why (X509_V_ERR). -/
  | tlsRevoked (session : Session) (lists : ByteArray) : Call UInt32

def Kernel.is (k : Kernel) (fd : UInt32) (p : Open → Bool) : Bool := (k fd).any p

/-- A name must end with a zero byte, or the kernel reads on in memory that is not the name. -/
def isName (b : ByteArray) : Bool := b.data.back? == some 0
/-- A name in a directory, and not a way to another one. -/
def isLeaf (b : ByteArray) : Bool :=
  let name := b.data.toList.dropLast
  isName b && name.all (fun c => c != 0x2f && c != 0) && !name.isEmpty && name != [0x2e] && name != [0x2e, 0x2e]

/-- The name of a directory in itself. -/
def itself : ByteArray := ".".toUTF8.push 0

/-- All of it is mine and is what it says. -/
def Kernel.fitsAll (k : Kernel) (l : List (UInt32 × Open)) : Bool := decide (l.map (·.1)).Nodup && l.all fun (fd, c) => k.is fd (·.fits c)

/-- **When we may make a call.** Linux would answer some of the others with an error. But others would
stop the whole program (a read that waits), or touch what belongs to someone else (a closed descriptor
whose number is in use again). A third kind would mix up what the other side gets: to begin with new bytes
while old ones are pending, or to go on with others than those. -/
def may (k : Kernel) : {α : Type} → Call α → Bool
  | _, .crew .. | _, .thread _ | _, @Call.nextJob .. | _, .openBox .. | _, .common _ | _, .update .. | _, .attempt ..
  | _, .socket .. | _, .epollCreate | _, .now | _, .clock | _, .print _ | _, .output .. | _, .arguments | _, .environment _
  | _, .openInput | _, .pipe | _, .signals
  | _, .udp _ | _, .localSocket | _, .openTerminal | _, .setLimit .. | _, .confine | _, .system | _, .usage | _, .notices
  | _, .tlsTrust _ | _, .tlsIdentity .. | _, .tlsGreet _ | _, .tlsShake _ | _, .tlsOffer .. | _, .tlsAgreed _ | _, .tlsGive .. | _, .tlsTake _ | _, .tlsRead _ | _, .tlsWrite .. | _, .tlsEnd _ | _, .tlsJoin .. | _, .tlsLists _ | _, .tlsRevoked .. => true
  | _, @Call.hand _ _ _ _ _ what | _, @Call.report _ _ _ _ _ what | _, @Call.post _ _ _ _ _ _ what => k.fitsAll (Carried.opens what)
  | _, @Call.rest _ _ _ _ _ _ fd _ box _ what => k.fitsAll (Carried.opens what) && (fd.all fun (fd, _) => k.is fd (·.phase.watchable) && (Carried.opens what).any (·.1 == fd)) &&
      box.all fun box => k.is box (·.phase == .inbox) && (Carried.opens what).any (·.1 == box)
  | _, .random size => size ≤ 256
  | _, .tlsBegin _ host => isHost host
  | _, .runnable name => isName name
  | _, .sync fd => k.is fd fun o => o.phase == .newFile || o.phase == .file || o.phase == .data || o.phase == .dir
  | _, .setMode fd _ => k.is fd fun o => o.phase == .newFile || o.phase == .data
  | _, .setOption fd _ => k.is fd (·.phase.isSocket)
  | _, .bind fd ip _ => k.is fd fun o => o.phase == .fresh && o.six == ip.isSix
  | _, .listen fd _ => k.is fd (·.phase == .bound)
  | _, .setNonblocking fd => k.is fd fun o => o.phase.isSocket || o.phase == .pipeIn || o.phase == .pipeOut
  | _, .accept fd => k.is fd fun o => o.phase == .listening && o.nonblocking
  | _, .connect fd ip _ => k.is fd fun o => o.phase == .fresh && o.nonblocking && o.six == ip.isSix
  | _, .peer fd => k.is fd fun o => o.phase == .connecting || o.phase == .connected
  | _, .problem fd => k.is fd (·.phase.isSocket)
  | _, .endSending fd => k.is fd fun o => o.phase == .connected && o.pending.isEmpty
  | _, .recv way fd most => k.is fd (fun o => way.receives o.phase && o.nonblocking) && most != 0
  | _, .send way fd bytes sent fresh => k.is fd fun o => way.sends o.phase && o.nonblocking &&
      if fresh then o.pending.isEmpty && sent == 0 else decide (o.pending = bytes.extract sent bytes.size)
  | _, .close fd => k.is fd (·.phase.closable)
  | _, .epollCtl epoll what fd _ _ => k.is epoll (·.phase == .epoll) &&
      k.is fd fun o => (o.phase.watchable || what == .remove) && o.watched == (what != .add)
  | _, .epollWait epoll _ => k.is epoll (·.phase == .epoll)
  | _, .openFile name _ | _, .create name | _, .openDir name _ | _, .openData name _ => isName name
  | _, .rename old new => isName old && isName new
  | _, .read fd most => k.is fd (·.phase == .file) && most != 0
  | _, .write fd _ _ => k.is fd (·.phase == .newFile)
  | _, .stat fd => k.is fd fun o => o.phase == .file || o.phase == .data
  | _, .list dir => k.is dir (·.phase == .dir)
  | _, .makeDir dir name | _, .remove dir name _ | _, .createIn dir name _ => k.is dir (·.phase == .dir) && isLeaf name
  | _, .info dir name => k.is dir (·.phase == .dir) && (isLeaf name || decide (name = itself))
  | _, .move dir name toDir new _ => k.is dir (·.phase == .dir) && isLeaf name && k.is toDir (·.phase == .dir) && isLeaf new
  | _, .readAt fd most _ => k.is fd (·.phase == .data) && most != 0
  | _, .writeAt fd _ _ _ | _, .resize fd _ | _, .lock fd => k.is fd (·.phase == .data)
  | _, .spawn program arguments variables input output errors => isName program && arguments.all isName && variables.all (·.all isName) &&
      k.is input (·.phase == .pipeIn) && k.is output (·.phase == .pipeOut) && errors.all fun fd => k.is fd (·.phase == .pipeOut)
  | _, .outcome child => k.is child (·.phase == .child)
  | _, .signal child number => k.is child (·.phase == .child) && (number == 9 || number == 15)
  | _, .peerAddress fd | _, .peerUser fd => k.is fd fun o => o.phase == .connected || o.phase == .receiving
  | _, .bindUdp fd _ _ => k.is fd (·.phase == .udp)
  | _, .sendTo fd _ _ _ => k.is fd fun o => o.phase == .udp && o.nonblocking
  | _, .receiveFrom fd most => k.is fd (fun o => o.phase == .udp && o.nonblocking) && most != 0
  -- Linux has room for 108 bytes.
  | _, .bindLocal fd name | _, .connectLocal fd name => k.is fd (·.phase == .freshLocal) && isName name && name.size ≤ 108
  | _, .windowSize fd => k.is fd fun o => o.phase == .terminal || o.phase == .rawTerminal
  | _, .rawOn fd => k.is fd (·.phase == .terminal)
  | _, .rawOff fd => k.is fd (·.phase == .rawTerminal)
  | _, .setProcess (.name name) => isName name
  | _, .setProcess _ => true
  | _, @Call.reports _ _ _ _ _ bell | _, .news _ bell | _, .watch _ _ _ _ bell => k.is bell (·.phase == .bell)
  | _, .closeBox _ box | _, @Call.poll _ _ _ _ _ box | _, @Call.endBox _ _ _ _ _ box => k.is box (·.phase == .inbox)
  | _, .expect _ box bell => k.is box (·.phase == .inbox) && k.is bell (·.phase == .bell)
  | _, .space dir => k.is dir (·.phase == .dir)
  | _, .watchDir fd dir => k.is fd (·.phase == .notices) && k.is dir (·.phase == .dir)

/-- A descriptor that was given out must not be one that is open already. -/
def Kernel.give (k : Kernel) (fd : UInt32) (o : Open) : Option Kernel :=
  if (k fd).isNone then some (k.set fd (some o)) else none
def Kernel.change (k : Kernel) (fd : UInt32) (f : Open → Open) : Kernel := k.set fd ((k fd).map f)

def Kernel.without (k : Kernel) (l : List (UInt32 × Open)) : Kernel := fun fd => if fd ∈ l.map (·.1) then none else k fd
def Kernel.giveAll (k : Kernel) : List (UInt32 × Open) → Option Kernel
  | [] => some k
  | (fd, o) :: l => (k.give fd o).bind (·.giveAll l)

/-- **How things are after an answer.** `none`: Linux never answers this. -/
def after (k : Kernel) : {α : Type} → Call α → α → Option Kernel
  | _, .socket nonblocking six, fd => k.give fd { phase := .fresh, nonblocking, six }
  | _, .accept _, fd => k.give fd { phase := .connected, nonblocking := true }
  | _, .epollCreate, fd => k.give fd { phase := .epoll }
  | _, .openFile .., fd => k.give fd { phase := .file }
  | _, .create _, fd | _, .createIn .., fd => k.give fd { phase := .newFile }
  | _, .openDir .., fd => k.give fd { phase := .dir }
  | _, .openData .., fd => k.give fd { phase := .data }
  | _, .openInput, fd => k.give fd { phase := .pipeIn, nonblocking := true }
  | _, .signals, fd => k.give fd { phase := .signals, nonblocking := true }
  | _, .pipe, (read, write) => (k.give read { phase := .pipeIn }).bind (·.give write { phase := .pipeOut })
  | _, .spawn .., fd => k.give fd { phase := .child }
  | _, .udp _, fd => k.give fd { phase := .udp, nonblocking := true }
  | _, .localSocket, fd => k.give fd { phase := .freshLocal, nonblocking := true }
  | _, .openTerminal, fd => k.give fd { phase := .terminal, nonblocking := true }
  | _, .notices, fd => k.give fd { phase := .notices, nonblocking := true }
  | _, .crew .., (_, bell) => k.give bell { phase := .bell, nonblocking := true }
  | _, .openBox .., (box, _) => k.give box { phase := .inbox, nonblocking := true }
  | _, .closeBox _ box, _ => some (k.set box none)
  | _, .connectLocal fd _, _ => some (k.change fd ({ · with phase := .connected }))
  | _, .rawOn fd, _ => some (k.change fd ({ · with phase := .rawTerminal }))
  | _, .rawOff fd, _ => some (k.change fd ({ · with phase := .terminal }))
  | _, .receiveFrom _ most, (data, _) => if data.size ≤ most.toNat then some k else none
  -- A message goes as a whole or not at all.
  | _, .sendTo _ _ _ bytes, n => if n.toNat = bytes.size then some k else none
  | _, .outcome child, some _ => some (k.change child ({ · with phase := .ended }))
  | _, .outcome _, none => some k
  | _, .random size, data => if data.size = size.toNat then some k else none
  | _, .bind fd _ _, _ | _, .bindLocal fd _, _ => some (k.change fd ({ · with phase := .bound }))
  | _, .listen fd _, _ => some (k.change fd ({ · with phase := .listening }))
  | _, .setNonblocking fd, _ => some (k.change fd ({ · with nonblocking := true }))
  | _, .connect fd _ _, _ => some (k.change fd ({ · with phase := .connecting }))
  | _, .peer fd, _ => some (k.change fd ({ · with phase := .connected }))
  | _, .endSending fd, _ => some (k.change fd ({ · with phase := .receiving }))
  | _, .epollCtl _ what fd _ _, _ => some (k.change fd ({ · with watched := what != .remove }))
  | _, @Call.hand _ _ _ _ _ what, _ | _, @Call.report _ _ _ _ _ what, _ => some (k.without (Carried.opens what))
  | _, @Call.rest _ _ _ _ _ _ _ _ _ _ what, _ => some (k.without (Carried.opens what))
  | _, @Call.nextJob _ _ _ _ _ _, job => k.giveAll (Carried.opens job)
  | _, @Call.reports .., l | _, @Call.endBox .., l => k.giveAll (l.flatMap Carried.opens)
  | _, @Call.poll .., letter => k.giveAll (Carried.opens letter)
  | _, @Call.post _ _ _ _ _ _ what, n => some (if n == 0 then k.without (Carried.opens what) else k)
  | _, .close fd, _ => some (k.set fd none)
  | _, .recv _ _ most, data | _, .read _ most, data | _, .readAt _ most _, data => if data.size ≤ most.toNat then some k else none
  | _, .send _ fd bytes sent _, n => if n.toNat ≤ bytes.size - sent
      then some (k.change fd ({ · with pending := bytes.extract (sent + n.toNat) bytes.size })) else none
  | _, .write _ bytes written, n | _, .writeAt _ bytes written _, n | _, .output bytes written, n => if n.toNat ≤ bytes.size - written.toNat then some k else none
  | _, .setOption .., _ | _, .epollWait .., _ | _, .rename .., _ | _, .stat _, _ | _, .now, _ | _, .problem _, _ | _, .sync _, _ | _, .clock, _ | _, .print _, _
  | _, .arguments, _ | _, .environment _, _ | _, .runnable _, _ | _, .list _, _ | _, .makeDir .., _ | _, .remove .., _ | _, .info .., _ | _, .move .., _
  | _, .resize .., _ | _, .setMode .., _ | _, .lock _, _ | _, .signal .., _
  | _, .peerAddress _, _ | _, .peerUser _, _ | _, .bindUdp .., _ | _, .windowSize _, _ | _, .setProcess _, _ | _, .setLimit .., _
  | _, .thread _, _ | _, .expect .., _ | _, .news .., _ | _, .common _, _ | _, .update .., _ | _, .attempt .., _ | _, .watch .., _
  | _, .confine, _ | _, .system, _ | _, .usage, _ | _, .space _, _ | _, .watchDir .., _
  | _, .tlsTrust _, _ | _, .tlsIdentity .., _ | _, .tlsGreet _, _ | _, .tlsBegin .., _ | _, .tlsShake _, _ | _, .tlsOffer .., _ | _, .tlsAgreed _, _ | _, .tlsGive .., _ | _, .tlsTake _, _ | _, .tlsRead _, _ | _, .tlsWrite .., _ | _, .tlsEnd _, _ | _, .tlsJoin .., _ | _, .tlsLists _, _ | _, .tlsRevoked .., _ => some k

def EINTR : UInt32 := 4
def EAGAIN : UInt32 := 11
def ECONNABORTED : UInt32 := 103
def ENOTCONN : UInt32 := 107
def EINPROGRESS : UInt32 := 115

/-- Nothing has happened: ask again later. -/
def passing (e : UInt32) : Bool := e == EAGAIN || e == EINTR

/-- **How things are after an error**: as before, but for some calls. After EAGAIN and EINTR nothing has
happened, and what we wanted to send is pending. After all other errors of a connection we do not go on with it. The proofs hold for every error
number, also for one that is not in `errors`. -/
def failed (k : Kernel) : {α : Type} → Call α → UInt32 → Kernel
  -- Linux closes the descriptor in any case. To close it again would hit whoever got the number next.
  | _, .close fd, _ | _, .closeBox _ fd, _ => k.set fd none
  | _, .connect fd _ _, e => if e = EINPROGRESS then k.change fd ({ · with phase := .connecting }) else k
  | _, .recv way fd _, e => if passing e || way.stays then k else k.change fd ({ · with phase := .broken })
  | _, .send _ fd bytes sent _, e =>
    if passing e then k.change fd ({ · with pending := bytes.extract sent bytes.size }) else k.change fd ({ · with phase := .broken })
  | _, .endSending fd, _ => k.change fd ({ · with phase := .broken })
  -- ECHILD: somebody else has asked already. There is nothing to wait for.
  | _, .outcome child, _ => k.change child ({ · with phase := .ended })
  -- The terminal is gone, so there is nothing to restore.
  | _, .rawOff fd, _ => k.change fd ({ · with phase := .terminal })
  | _, _, _ => k

/-- After these, the next connection may still be accepted: the errors of that one connection. -/
def acceptAgain : List UInt32 := [EAGAIN, EINTR, ECONNABORTED, 1, 71, 92, 112, 64, 113, 95, 100, 101]
/-- ENOENT, EACCES, EXDEV (it leads out of the directory), ENOTDIR, ENAMETOOLONG and ELOOP. -/
def nameErrors : List UInt32 := [2, 13, 18, 20, 36, 40]
/-- ENOMEM, ENFILE, EMFILE and ENOBUFS: this computer has no more of something. -/
def scarce : List UInt32 := [12, 23, 24, 105]
/-- What a connection can have died of: EPIPE, ENETUNREACH, ECONNRESET, ETIMEDOUT, ECONNREFUSED, EHOSTUNREACH. -/
def broken : List UInt32 := [32, 101, 104, 110, 111, 113]

/-- The errors that we expect if `may` allows the call. Only the tests use this list. -/
def errors : {α : Type} → Call α → List UInt32
  | _, .socket _ six => (if six then [97] else []) ++ scarce  -- EAFNOSUPPORT: Linux runs without IPv6
  | _, .epollCreate => scarce
  | _, .setOption .. => [95, 22]  -- EOPNOTSUPP: an option of TCP inside of this computer; EINVAL: a value like 0
  | _, .setNonblocking _ | _, .now | _, .clock | _, .random _ | _, .environment _ => []
  | _, .runnable _ => nameErrors ++ [5, 12]
  | _, .sync _ => [EINTR, 5, 28, 122, 22, 30]  -- EINVAL: a pipe or a device
  | _, .print _ => [EINTR, 5, 9, EAGAIN, 28, 32]  -- EBADF: descriptor 2 is closed
  | _, .bind .. => [13, 19, 22, 98, 99]  -- EACCES, EADDRINUSE; EADDRNOTAVAIL: not ours; EINVAL, ENODEV: a wrong zone
  | _, .listen .. => [98]
  | _, .accept _ => acceptAgain ++ scarce
  | _, .connect .. => EINPROGRESS :: 1 :: 13 :: 22 :: 99 :: ECONNABORTED :: scarce ++ broken  -- EPERM, EACCES, EINVAL, EADDRNOTAVAIL
  | _, .peer _ | _, .endSending _ => [ENOTCONN]
  | _, .problem _ => []
  | _, .recv .terminal .. => [EAGAIN, EINTR, 5]  -- EIO: it is gone
  | _, .recv .pipe .. => [EAGAIN, EINTR, 5, 21, 22]  -- the input can be anything
  | _, .send .pipe .. => [EAGAIN, EINTR, 32]
  | _, .recv .. => EAGAIN :: EINTR :: 12 :: broken
  | _, .send .. => EAGAIN :: EINTR :: 12 :: 105 :: broken
  | _, .close _ => [EINTR, 5, 28, 122]  -- EIO, ENOSPC, EDQUOT
  | _, .epollCtl _ .remove .. => []
  | _, .epollCtl .. => [12, 28, 1]  -- ENOSPC: too many are watched; EPERM: a file is the input
  | _, .epollWait .. => [EINTR]
  | _, .openFile .. => nameErrors ++ scarce ++ [EINTR, 5, 6, EAGAIN]  -- ENXIO: a socket or a pipe
  | _, .create _ => nameErrors ++ scarce ++ [EINTR, 5, 6, EAGAIN, 21, 26, 28, 30, 122]
  | _, .read .. => [EINTR, 5, EAGAIN, 21]  -- EISDIR
  | _, .write .. => [EINTR, 5, 27, 28, 122, EAGAIN, 32]  -- the last two if somebody has put a pipe there
  | _, .rename .. => nameErrors ++ scarce ++ [5, 16, 17, 21, 22, 28, 30, 39, 122]  -- EINVAL: a directory into itself; EEXIST: what others call ENOTEMPTY, on XFS
  | _, .stat _ => [5, 12]
  | _, .output .. => [EINTR, 5, 9, EAGAIN, 27, 28, 32, 122]
  | _, .arguments => 84 :: scarce  -- EILSEQ: not UTF-8
  | _, .openInput => nameErrors ++ scarce ++ [6]  -- ENXIO: it is a socket
  | _, .openDir .. => nameErrors ++ scarce ++ [EINTR, 5, EAGAIN]
  | _, .list _ => [2, 5]  -- ENOENT: it was removed
  | _, .makeDir .. => nameErrors ++ [5, 12, 17, 28, 30, 31, 122, 1]  -- EEXIST, EROFS, EMLINK
  | _, .remove .. => nameErrors ++ [5, 12, 16, 21, 28, 30, 39, 122, 1]  -- EBUSY, EISDIR, ENOTEMPTY
  | _, .info .. => nameErrors ++ [5, 12]
  | _, .move .. => nameErrors ++ [5, 12, 16, 17, 21, 22, 28, 30, 31, 39, 122, 1]
  | _, .openData .. => nameErrors ++ scarce ++ [EINTR, 5, 6, EAGAIN, 21, 26, 28, 30, 122]
  | _, .createIn .. => nameErrors ++ scarce ++ [EINTR, 5, 17, 28, 30, 122]
  | _, .setMode .. => [EINTR, 1, 5, 28, 30, 95, 122]  -- EPERM: it belongs to somebody else
  | _, .readAt .. => [EINTR, 5, 22, 29, EAGAIN]  -- ESPIPE: a pipe has this name
  | _, .writeAt .. => [EINTR, 5, 22, 27, 28, 29, 122, EAGAIN]
  | _, .resize .. => [EINTR, 5, 22, 26, 27, 28, 122]
  | _, .lock _ => [EAGAIN, EINTR, 37]  -- ENOLCK
  | _, .pipe => scarce
  | _, .spawn .. => nameErrors ++ scarce ++ [5, 7, 8, 11, 21, 22, 26, 80, 1]  -- E2BIG, ENOEXEC, EAGAIN: too many processes
  | _, .outcome _ => []
  | _, .signal .. => [1, 3]  -- ESRCH: it is over
  | _, .signals => scarce
  | _, .peerAddress _ => [ENOTCONN]
  | _, .peerUser _ => []
  | _, .udp six => (if six then [97] else []) ++ scarce
  | _, .localSocket | _, .notices | _, .crew .. => scarce
  | _, .thread _ => [EAGAIN, 12]  -- EAGAIN: too many
  | _, @Call.hand .. | _, @Call.nextJob .. | _, @Call.report .. | _, @Call.reports ..
  | _, .openBox .. | _, .closeBox .. | _, @Call.endBox .. | _, @Call.post .. | _, @Call.poll .. | _, .expect .. | _, .news ..| _, .common _ | _, .update .. | _, .attempt .. | _, @Call.rest .. | _, .watch .. => []
  | _, .bindUdp .. => [13, 19, 22, 97, 98, 99]  -- EINVAL: it has a port already
  | _, .sendTo .. => [EAGAIN, EINTR, 1, 12, 13, 19, 22, 90, 97, 99, 105] ++ broken  -- EMSGSIZE; EINVAL: port 0; ENODEV: a wrong zone
  | _, .receiveFrom .. => [EAGAIN, EINTR, 12, 111]
  | _, .bindLocal .. => nameErrors ++ scarce ++ [5, 28, 30, 98, 122]
  | _, .connectLocal .. => nameErrors ++ [EAGAIN, 111, 12]  -- EAGAIN: too many wait there already
  | _, .openTerminal => scarce ++ [2, 5, 6, 13]  -- ENXIO: there is none
  | _, .windowSize _ | _, .rawOn _ | _, .rawOff _ => [5, 25]
  | _, .setProcess _ => [22]
  | _, .setLimit .. => [1, 22]  -- EPERM: more than allowed
  | _, .confine => [7, 12, 38, 95] ++ scarce  -- ENOSYS, EOPNOTSUPP: Linux has no landlock, or is older than 7.0; E2BIG: too often
  | _, .system | _, .usage => []
  | _, .space _ => [5, 12]
  -- Also what is wrong with a certificate or a message, see `Reason.of`.
  | _, .tlsTrust _ | _, .tlsIdentity .. | _, .tlsGreet _ | _, .tlsBegin .. | _, .tlsShake _ | _, .tlsOffer .. | _, .tlsAgreed _ | _, .tlsGive .. | _, .tlsTake _ | _, .tlsRead _ | _, .tlsWrite .. | _, .tlsEnd _ | _, .tlsJoin .. | _, .tlsLists _ | _, .tlsRevoked .. => [12, 22]
  | _, .watchDir .. => [2, 12, 13, 20, 28]

/-- Why something failed, for programs. A part or a function can decide by it; who does not care can let it
be. -/
inductive Reason
  /-- The other side broke the connection off, or has closed it already. -/
  | reset
  /-- Nobody listens there. -/
  | refused
  /-- The other side has not answered for a long time. -/
  | silent
  /-- There is no way to that computer. -/
  | unreachable
  /-- Another program has the port. -/
  | inUse
  | denied
  /-- This computer has no more descriptors, memory or space on the disk. It may work again later. -/
  | scarce
  /-- The wait took too long. -/
  | timeout
  /-- The operation is not possible here, for example a port over 65535. -/
  | impossible
  /-- The other side of a TLS connection is not who it should be, or we do not know who says so. The number is that of
  OpenSSL (X509_V_ERR). -/
  | untrusted (number : UInt32)
  /-- TLS does not work with the other side: another number of OpenSSL. From 1000 on it is an alert of the other side. -/
  | tls (number : UInt32)
  /-- Any other error number. -/
  | other (number : UInt32)
  deriving DecidableEq, Repr, Inhabited

def Reason.of (e : UInt32) : Reason :=
  if e ≥ 0x20000 && e < 0x30000 then .tls (e - 0x20000)
  else if e ≥ 0x10000 && e < 0x20000 then .untrusted (e - 0x10000)
  else if [32, 103, 104, ENOTCONN].contains e then .reset
  else if e == 111 then .refused
  else if e == 110 then .silent
  else if [19, 99, 100, 101, 112, 113].contains e then .unreachable
  else if e == 98 then .inUse
  else if [1, 13].contains e then .denied
  else if Linux.scarce.contains e || e == 28 || e == 122 then .scarce
  else .other e

def Reason.text : Reason → String
  | .reset => "the other side broke off" | .refused => "nobody listens there" | .silent => "the other side is silent"
  | .unreachable => "no way to that computer" | .inUse => "the port is in use" | .denied => "not allowed"
  | .other 97 => "this computer runs without IPv6"
  | .other 38 => "Linux does not have this call, or a filter (seccomp, as in containers) forbids it"
  | .scarce => "this computer has no more of something" | .timeout => "it took too long"
  | .untrusted 62 | .untrusted 64 => "the certificate is for another name"
  | .untrusted 10 => "the certificate is too old" | .untrusted 9 => "the certificate is not valid yet"
  | .untrusted 18 | .untrusted 19 | .untrusted 20 | .untrusted 21 => "nobody that we trust vouches for the certificate"
  | .untrusted 23 => "the certificate was called back by those who gave it out"
  | .untrusted 3 => "the list of certificates that were called back cannot be had"
  | .untrusted 12 => "the list of certificates that were called back is too old"
  | .untrusted n => s!"the certificate is wrong ({n})" | .tls 235 | .tls 1120 => "both sides speak TLS, but no protocol in common over it (ALPN)" | .tls n => s!"TLS does not work with the other side ({n})"
  | .impossible => "this is not possible" | .other n => s!"error {n}"

/-! ## A talk with the kernel, as a value -/

/-- Asks one thing after the other, and decides by the answers. As this is a value and nothing happens
in it, one can prove things about every way that it can go. -/
inductive Talk (α : Type u) : Type (max 1 u)
  | done (a : α)
  | call {β : Type} (c : Call β) (next : Except UInt32 β → Talk α)

namespace Talk
universe u v
variable {α : Type u} {β : Type v}
def bind : Talk α → (α → Talk β) → Talk β
  | .done a, f => f a
  | .call c next, f => .call c fun r => (next r).bind f
instance : Monad Talk.{u} where
  pure := .done
  bind := .bind

/-- **Every call is one that we may make, whatever Linux answers, and at the end `post` is true.** -/
def safe : Talk α → Kernel → (α → Kernel → Prop) → Prop
  | .done a, k, post => post a k
  | .call c next, k, post => may k c = true ∧
      (∀ a k', after k c a = some k' → (next (.ok a)).safe k' post) ∧
      ∀ e, (next (.error e)).safe (failed k c e) post

theorem safe_bind {t : Talk α} {f : α → Talk β} {k : Kernel} {post : β → Kernel → Prop} :
    (t.bind f).safe k post ↔ t.safe k fun a k' => (f a).safe k' post := by
  induction t generalizing k with
  | done a => rfl
  | call c next ih => simp only [bind, safe, ih]

theorem safe_mono {t : Talk α} {k : Kernel} {p q : α → Kernel → Prop} (h : t.safe k p)
    (all : ∀ a k', p a k' → q a k') : t.safe k q := by
  induction t generalizing k with
  | done a => exact all a k h
  | call c next ih => exact ⟨h.1, fun a k' e => ih _ (h.2.1 a k' e), fun e => ih _ (h.2.2 e)⟩

@[simp] theorem safe_done {a : α} {k : Kernel} {p : α → Kernel → Prop} : (Talk.done a).safe k p ↔ p a k := .rfl
@[simp] theorem safe_pure {a : α} {k : Kernel} {p : α → Kernel → Prop} : (pure a : Talk α).safe k p ↔ p a k := .rfl
@[simp] theorem safe_bind' {α β : Type u} {t : Talk α} {f : α → Talk β} {k : Kernel} {post : β → Kernel → Prop} :
    (t >>= f).safe k post ↔ t.safe k fun a k' => (f a).safe k' post := safe_bind
end Talk

def Call.ask {α : Type} (c : Call α) : Talk (Except UInt32 α) := .call c .done

@[simp] theorem Call.safe_ask {α : Type} {c : Call α} {k : Kernel} {p : Except UInt32 α → Kernel → Prop} :
    c.ask.safe k p ↔ may k c = true ∧ (∀ a k', after k c a = some k' → p (.ok a) k') ∧
      ∀ e, p (.error e) (failed k c e) := .rfl
end Tsunagi.Linux
