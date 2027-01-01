module
public import Tsunagi.Check.Plan
/-! Operations, functions and parts all have the same kind of type: what they need, and what they give
at each outcome. -/

@[expose] public section
namespace Tsunagi.Core

structure Sig where
  needs : Ctx
  outs : List (String × Ctx)
  deriving DecidableEq, Repr

def Sig.plain (s : Sig) : Bool := s.needs.noRes && s.outs.all (·.2.noRes)

/-! What can go to another thread and come back: all values, and what is open if its type says all that one has to know of it. A `handle`
can be anything, and what is left belongs to the first thread or is not in use yet. -/

def Thing.goes : Thing → Bool
  | .connecting | .connection | .receiving | .unsent | .securing _ | .secure _ | .unsentSecure _ | .file | .data | .input | .output
  | .unsentOutput | .child | .udp | .notices | .inbox _ => true
  | _ => false
/-- What it is in the kernel. `bases` are what the states of libraries are made of. -/
def Res.core (bases : List Res) : Res → Option Thing
  | .base t => some t
  | .own i _ => match bases[i]? with | some (.base t) => some t | _ => none
def Ty.goes (bases : List Res) : Ty → Bool
  | .val _ => true
  | .res r => match r.core bases with | some t => t.goes | none => false
  | .later _ | .duty .. => false
def Ctx.goes (bases : List Res) (Γ : Ctx) : Bool := Γ.all fun (_, t) => t.goes bases
def Sig.goes (bases : List Res) (s : Sig) : Bool := s.needs.goes bases && s.outs.all (·.2.goes bases)

inductive Direction | readable | writable | either deriving DecidableEq, Repr

namespace Short
abbrev v (x : String) (t : Val) : String × Ty := (x, .val t)
abbrev r (x : String) (t : Res) : String × Ty := (x, .res t)
abbrev b (x : String) (t : Thing) : String × Ty := (x, .res (.base t))
end Short
open Short

/-- What a program needs to name a file: a `path` leads only below its directory, a `place` anywhere. -/
abbrev _root_.Tsunagi.Linux.Reach.val : Linux.Reach → Val | .below => .path | .anywhere => .place
def _root_.Tsunagi.Linux.Reach.name {T : Types} : (r : Linux.Reach) → r.val.den T → ByteArray
  | .below, b => b.1
  | .anywhere, p => p.bytes

/-- What the kernel can do for a program. Nothing else reaches the outside. Each `err` says `why`. A
connection that failed is only a `handle` then: it can be closed, and nothing else. -/
inductive Act : Sig → Type
  | socket : Act ⟨[], [("ok", [r "socket" .socket]), ("err", [v "why" .reason])]⟩
  /-- SO_REUSEADDR, and buffers of a size at which a slow client is not taken for one that is stuck. -/
  | reuse : Act ⟨[r "socket" .socket], [("ok", [r "socket" .socket]), ("err", [r "socket" .socket, v "why" .reason])]⟩
  /-- Only this computer can connect to the port. With `all` (`bindAll`), others can as well. Both are for IPv4, `bindTo` is for all. -/
  | bind (all : Bool) : Act ⟨[r "socket" .socket, v "port" .nat], [("ok", [r "socket" .bound]), ("err", [r "socket" .socket, v "why" .reason])]⟩
  | listen : Act ⟨[r "socket" .bound, v "queue" .nat],
      [("ok", [r "socket" .listener]), ("err", [r "socket" .bound, v "why" .reason])]⟩
  | accept : Act ⟨[r "socket" .listener], [("ok", [r "socket" .listener, r "conn" .connection]),
      ("again", [r "socket" .listener]), ("err", [r "socket" .listener, v "why" .reason])]⟩
  /-- Every connection becomes a task of its own, which begins at `connection` and ends with `finish`.
  Values that are there go to each task as well. No more than `most` tasks run at a time. -/
  | serve : Act ⟨[r "socket" .listener, v "most" .nat],
      [("connection", [r "conn" .connection]), ("err", [r "socket" .listener, v "why" .reason])]⟩
  /-- The same, until a task says `tell` with this key. Then this task goes on at `told` and has the listener again, so it can close it.
  The tasks that began with a connection go on: `serving` says how many there are. Who says `tell` before this has begun is not heard. -/
  | serveOrTold : Act ⟨[r "socket" .listener, v "most" .nat, v "key" .nat],
      [("connection", [r "conn" .connection]), ("told", [r "socket" .listener]), ("err", [r "socket" .listener, v "why" .reason])]⟩
  /-- How many tasks are there that began with a connection of `serve` or `serveOrTold`. The one that asks does not count. -/
  | serving : Act ⟨[], [("ok", [v "tasks" .nat])]⟩
  | connect : Act ⟨[v "address" .address], [("started", [r "conn" .connecting]), ("err", [v "why" .reason])]⟩
  /-- Whether it worked. First wait until the connection is writable: too early counts as `err`. -/
  | connected : Act ⟨[r "conn" .connecting], [("ok", [r "conn" .connection]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- What has come, but no more than `most` bytes. -/
  | receive : Act ⟨[r "conn" .connection, v "most" .nat], [("got", [r "conn" .connection, v "data" .bytes]),
      ("eof", [r "conn" .connection]), ("again", [r "conn" .connection]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- The same after `endSending`. -/
  | receiveLast : Act ⟨[r "conn" .receiving, v "most" .nat], [("got", [r "conn" .receiving, v "data" .bytes]),
      ("eof", [r "conn" .receiving]), ("again", [r "conn" .receiving]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- The same in the middle of sending: what Linux has not taken yet stays in the connection. Who waits for the other side to take
  something, and takes nothing meanwhile, may wait for one that does the same. -/
  | receiveUnsent : Act ⟨[r "conn" .unsent, v "most" .nat], [("got", [r "conn" .unsent, v "data" .bytes]),
      ("eof", [r "conn" .unsent]), ("again", [r "conn" .unsent]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- Tells the other side that nothing more will come. What it still sends can be received. -/
  | endSending : Act ⟨[r "conn" .connection], [("ok", [r "conn" .receiving]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- `part`: Linux has not taken all of it. The rest is in the connection. Wait until it is writable, and
  then go on with `sendRest`. -/
  | send : Act ⟨[r "conn" .connection, v "data" .bytes], [("done", [r "conn" .connection]),
      ("part", [r "conn" .unsent]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  | sendRest : Act ⟨[r "conn" .unsent], [("done", [r "conn" .connection]),
      ("part", [r "conn" .unsent]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- Certificates as PEM, such as `/etc/ssl/certs/ca-certificates.crt`. Who has a good one from one of these is believed. -/
  | trustIn : Act ⟨[v "data" .bytes], [("ok", [v "trust" .trust]), ("bad", [])]⟩
  /-- From now on the connection is for TLS only. Go on with `handshake`. `host` is a name or an IP address, and the
  other side must show a certificate for it. -/
  | secure : Act ⟨[r "conn" .connection, v "host" .text, v "trust" .trust], [("ok", [b "conn" (.securing .known)]),
      ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- A certificate as PEM, then those between it and somebody who is trusted, and its key, without a password. Whether the
  certificate is still good is not asked. -/
  | identityIn : Act ⟨[v "certificate" .bytes, v "key" .bytes], [("ok", [v "identity" .identity]), ("bad", [])]⟩
  /-- All certificates of both. A client says which name it wants, and gets the one for that name, or else the first of all.
  For a name that both have, `identity` counts. `bad`: more than 1000. -/
  | joinIdentities : Act ⟨[v "identity" .identity, v "other" .identity], [("ok", [v "identity" .identity]), ("bad", [])]⟩
  /-- What the certificates of the other side say about where the lists of those are that were called back. Take
  `revocation.check` in `tsunagi-http`, which reads this and fetches them. -/
  | revocationPlaces : Act ⟨[b "conn" (.secure .known)], [("ok", [b "conn" (.secure .known), v "data" .bytes])]⟩
  /-- `data` is such lists (CRL as DER), one after the other. `ok`: no certificate that names a list is on it; one that names
  none passes. `unknown`: a list is missing, too old, or from somebody else. -/
  | checkRevocation : Act ⟨[b "conn" (.secure .known), v "data" .bytes], [("ok", [b "conn" (.secure .known)]),
      ("revoked", [r "conn" .handle]), ("unknown", [b "conn" (.secure .known), v "why" .reason])]⟩
  /-- The same for a server. Go on with `handshake`. -/
  | secureAs : Act ⟨[r "conn" .connection, v "identity" .identity], [("ok", [b "conn" (.securing .anybody)]),
      ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- Which protocols we speak over it (ALPN), the best first, such as `h2`. This comes before the first `handshake`. If a client names some and none is
  among these, it is turned away. `err`: a name is empty, or all are too long. -/
  | offer (peer : Peer) : Act ⟨[b "conn" (.securing peer), v "protocols" .texts], [("ok", [b "conn" (.securing peer)]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- On which of them both have agreed. `none`: one side has not named any. -/
  | agreed (peer : Peer) : Act ⟨[b "conn" (.secure peer)], [("ok", [b "conn" (.secure peer), v "protocol" .text]), ("none", [b "conn" (.secure peer)])]⟩
  /-- One step. `again`: wait until it is readable. `part`: wait until it is writable. Then do it once more. -/
  | handshake (peer : Peer) : Act ⟨[b "conn" (.securing peer)], [("done", [b "conn" (.secure peer)]), ("again", [b "conn" (.securing peer)]),
      ("part", [b "conn" (.securing peer)]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- The same as for a connection, but nobody else can read it. -/
  | sendSecure (peer : Peer) : Act ⟨[b "conn" (.secure peer), v "data" .bytes], [("done", [b "conn" (.secure peer)]),
      ("part", [b "conn" (.unsentSecure peer)]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  | sendRestSecure (peer : Peer) : Act ⟨[b "conn" (.unsentSecure peer)], [("done", [b "conn" (.secure peer)]),
      ("part", [b "conn" (.unsentSecure peer)]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- Says that this was all, and gives up the secrets. Then close it. Whether the other side hears that is not known:
  not if the connection is full. First wait until it is writable. -/
  | endSecure (peer : Peer) : Act ⟨[b "conn" (.secure peer)], [("ok", [r "conn" .handle])]⟩
  /-- Says that this was all. What the other side still sends comes as it is, and is good for nothing but to be thrown away.
  `err`: also if the connection is full. First wait until it is writable. -/
  | endSendingSecure (peer : Peer) : Act ⟨[b "conn" (.secure peer)], [("ok", [r "conn" .receiving]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- Something may be there already that Linux does not know of. So first receive, and wait only after `again`. `eof`: the
  other side has said that this was all. `cut`: the connection ended without that. Somebody may have cut it off, so what
  came may not be all. `most` is about what Linux gives. -/
  | receiveSecure (peer : Peer) : Act ⟨[b "conn" (.secure peer), v "most" .nat], [("got", [b "conn" (.secure peer), v "data" .bytes]), ("eof", [b "conn" (.secure peer)]),
      ("cut", [r "conn" .handle]), ("again", [b "conn" (.secure peer)]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- The same in the middle of sending. -/
  | receiveUnsentSecure (peer : Peer) : Act ⟨[b "conn" (.unsentSecure peer), v "most" .nat], [("got", [b "conn" (.unsentSecure peer), v "data" .bytes]), ("eof", [b "conn" (.unsentSecure peer)]),
      ("cut", [r "conn" .handle]), ("again", [b "conn" (.unsentSecure peer)]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- If it is ready, that counts, even if the time is over. So a stream that never pauses never leads to `timeout`: ask
  `isOver` as well if the whole must end in time. -/
  | wait (direction : Direction) (kind : Thing) (can : kind.waits = true) : Act ⟨[b "conn" kind, v "deadline" .time],
      [("ready", [b "conn" kind]), ("timeout", [b "conn" kind]), ("err", [b "conn" kind, v "why" .reason])]⟩
  /-- Waits until it is readable, or until a task says `tell` with the same key. A task that does
  not wait at that moment does not hear it. So first look at the cells, and then wait. -/
  | waitReadOrTold (kind : Thing) (can : kind.waits = true) : Act ⟨[b "conn" kind, v "key" .nat, v "deadline" .time],
      [("ready", [b "conn" kind]), ("told", [b "conn" kind]), ("timeout", [b "conn" kind]), ("err", [b "conn" kind, v "why" .reason])]⟩
  /-- Wakes all tasks that wait with this key. They run after this one has ended or waits. -/
  | tell : Act ⟨[v "key" .nat], [("ok", [])]⟩
  /-- Waits until a task says `tell` with this key. -/
  | waitTold : Act ⟨[v "key" .nat, v "deadline" .time], [("told", []), ("timeout", [])]⟩
  /-- Only waits. The other tasks go on. -/
  | sleepUntil : Act ⟨[v "deadline" .time], [("ok", [])]⟩
  /-- The moment in so many seconds. -/
  | after : Act ⟨[v "seconds" .nat], [("ok", [v "deadline" .time])]⟩
  | afterMilliseconds : Act ⟨[v "milliseconds" .nat], [("ok", [v "deadline" .time])]⟩
  /-- This moment, for `elapsed`. -/
  | now : Act ⟨[], [("ok", [v "began" .time])]⟩
  /-- How long ago a moment was. The clock behind it never jumps. -/
  | elapsed : Act ⟨[v "began" .time], [("ok", [v "milliseconds" .nat])]⟩
  /-- Whether this moment is over. -/
  | isOver : Act ⟨[v "deadline" .time], [("yes", []), ("no", [])]⟩
  | openFile (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("ok", [r "file" .file]), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Only a regular file has a size. -/
  | fileSize : Act ⟨[r "file" .file], [("regular", [r "file" .file, v "size" .nat]),
      ("other", [r "file" .file]), ("err", [r "file" .file, v "why" .reason])]⟩
  /-- Reads a piece of at most `left` bytes. `done`: none were left to read. `short`: the file ended. -/
  | readFile : Act ⟨[r "file" .file, v "left" .nat], [("got", [r "file" .file, v "data" .bytes, v "left" .nat]),
      ("done", [r "file" .file]), ("short", [r "file" .file]), ("err", [r "file" .file, v "why" .reason])]⟩
  | close : Act ⟨[r "it" .handle], [("closed", [])]⟩
  /-- The whole content of a file of the server. -/
  | loadFile : Act ⟨[v "name" .ownFile], [("ok", [v "data" .bytes]), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Writes a new file, which then takes the place of the old one. -/
  | saveFile : Act ⟨[v "name" .ownFile, v "data" .bytes], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- The same, and `ok` comes only when the disk has it, so that it is still there after a power cut. All
  tasks wait meanwhile. -/
  | saveToDisk : Act ⟨[v "name" .ownFile, v "data" .bytes], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- The whole content of a regular file anywhere, at most 256 MB. -/
  | loadAt : Act ⟨[v "path" .place], [("ok", [v "data" .bytes]), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Replaces a file anywhere as a whole, or makes a new one. Who may read it stays as it was. A link is refused.
  `saveToDisk`: the same as above. -/
  | saveAt (disk : Bool) : Act ⟨[v "path" .place, v "data" .bytes], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- Seconds since 1970, for people. For deadlines there is `after`. -/
  | clock : Act ⟨[], [("ok", [v "seconds" .nat])]⟩
  /-- The same in milliseconds. -/
  | clockMilliseconds : Act ⟨[], [("ok", [v "milliseconds" .nat])]⟩
  /-- `now` and `clockMilliseconds` in one: for a line that says how long something took. -/
  | moment : Act ⟨[], [("ok", [v "began" .time, v "milliseconds" .nat])]⟩
  /-- To the terminal of whoever started the program (stderr). -/
  | print : Act ⟨[v "text" .text], [("ok", [])]⟩
  /-- To the output of the program (stdout). While whoever reads it is slow, the whole program waits. -/
  | write : Act ⟨[v "text" .text], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- The same for bytes: `write data=piece`. -/
  | writeData : Act ⟨[v "data" .bytes], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- What the program gets as input (stdin): a pipe, a terminal or a file. -/
  | openInput : Act ⟨[], [("ok", [b "input" .input]), ("err", [v "why" .reason])]⟩
  /-- The same as with a connection, but for an `input`: `eof` when nobody can write any more. -/
  | receiveInput : Act ⟨[b "conn" .input, v "most" .nat], [("got", [b "conn" .input, v "data" .bytes]),
      ("eof", [b "conn" .input]), ("again", [b "conn" .input]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  | sendOutput : Act ⟨[b "conn" .output, v "data" .bytes], [("done", [b "conn" .output]),
      ("part", [b "conn" .unsentOutput]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  | sendRestOutput : Act ⟨[b "conn" .unsentOutput], [("done", [b "conn" .output]),
      ("part", [b "conn" .unsentOutput]), ("err", [r "conn" .handle, v "why" .reason])]⟩
  /-- What the program was started with, without its own name. -/
  | arguments : Act ⟨[], [("ok", [v "arguments" .texts]), ("err", [v "why" .reason])]⟩
  | environment : Act ⟨[v "name" .text], [("ok", [v "text" .text]), ("missing", [])]⟩
  /-- `/etc/resolv.conf` and `/etc/hosts`, empty if they are not there: which servers know the names of computers, and which names are known already. These two files outside need no `outside`, and can be read after `confine` too. -/
  | nameSettings : Act ⟨[], [("ok", [v "settings" .bytes, v "hosts" .bytes])]⟩
  /-- Bytes that nobody can guess, at most 256. -/
  | random : Act ⟨[v "size" .nat], [("ok", [v "data" .bytes]), ("err", [v "why" .reason])]⟩
  /-- From now on Ctrl-C, SIGTERM and SIGHUP do not end the program, but wake whoever waits here. -/
  | openSignals : Act ⟨[], [("ok", [b "signals" .signals]), ("err", [v "why" .reason])]⟩
  /-- Which one has come. `stop`: Ctrl-C or SIGTERM. `reload`: SIGHUP. -/
  | nextSignal : Act ⟨[b "signals" .signals], [("stop", [b "signals" .signals]), ("reload", [b "signals" .signals]),
      ("again", [b "signals" .signals]), ("err", [r "signals" .handle, v "why" .reason])]⟩
  /-- An empty path is the directory where the program runs. -/
  | listDirectory (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("ok", [v "entries" .entries]), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- `changed` is in seconds since 1970, and `mode` says who may read, write and run it. A link is `other`: it is not followed. -/
  | fileInfo (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("file", [v "size" .nat, v "changed" .nat, v "mode" .nat]), ("directory", [v "changed" .nat]),
      ("other", []), ("missing", []), ("err", [v "why" .reason])]⟩
  | makeDirectory (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("ok", []), ("taken", []), ("missing", []), ("err", [v "why" .reason])]⟩
  | removeFile (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("ok", []), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Only an empty one. -/
  | removeDirectory (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("ok", []), ("notEmpty", []), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Never overwrites: then it is `taken`. -/
  | moveFile (reach : Linux.Reach) : Act ⟨[v "path" reach.val, v "new" reach.val], [("ok", []), ("taken", []), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Takes the place of what has the new name. -/
  | moveOver (reach : Linux.Reach) : Act ⟨[v "path" reach.val, v "new" reach.val], [("ok", []), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- A file of the server to read and write at any place. It is made if there is none. -/
  | openData : Act ⟨[v "name" .ownFile], [("ok", [b "data" .data]), ("err", [v "why" .reason])]⟩
  /-- The same with a file anywhere. The last name of `path` must not be a link. -/
  | openDataAt : Act ⟨[v "path" .place], [("ok", [b "data" .data]), ("err", [v "why" .reason])]⟩
  /-- Who may read, write and run it, as `fileInfo` gives it. -/
  | setMode : Act ⟨[b "data" .data, v "mode" .nat], [("ok", [b "data" .data]), ("err", [b "data" .data, v "why" .reason])]⟩
  /-- No other program can lock it until it is closed. -/
  | lock : Act ⟨[b "data" .data], [("ok", [b "data" .data]), ("taken", [b "data" .data]), ("err", [b "data" .data, v "why" .reason])]⟩
  | dataSize : Act ⟨[b "data" .data], [("ok", [b "data" .data, v "size" .nat]), ("err", [b "data" .data, v "why" .reason])]⟩
  /-- All of `most` bytes from this place on, or fewer if the file ends before. At most 16 MB. -/
  | readAt : Act ⟨[b "data" .data, v "place" .nat, v "most" .nat], [("ok", [b "data" .data, v "bytes" .bytes]), ("err", [b "data" .data, v "why" .reason])]⟩
  /-- All of it. After an error a part of it may be there. -/
  | writeAt : Act ⟨[b "data" .data, v "place" .nat, v "bytes" .bytes], [("ok", [b "data" .data]), ("err", [b "data" .data, v "why" .reason])]⟩
  | resize : Act ⟨[b "data" .data, v "size" .nat], [("ok", [b "data" .data]), ("err", [b "data" .data, v "why" .reason])]⟩
  /-- `ok` comes only when the disk has all that was written. All tasks wait meanwhile. -/
  | dataToDisk : Act ⟨[b "data" .data], [("ok", [b "data" .data]), ("err", [b "data" .data, v "why" .reason])]⟩
  /-- Where a program is. A name like `sort` is looked for in the directories of `PATH`, but only in those that begin with `/`.
  A name with a `/` in it is taken as it is, and then only `start` tells whether something is there. -/
  | findProgram : Act ⟨[v "outside" .outside, v "name" .text], [("ok", [v "program" .place]), ("missing", [])]⟩
  /-- Starts another program. `program` is a place like `/usr/bin/sort`: it can do all that you can. What we send to `toChild` it reads as its input,
  and what it writes comes from `fromChild`. Its errors go to where ours go, and it gets all of our environment, also the passwords in it: see `startWith`. -/
  | start : Act ⟨[v "program" .place, v "arguments" .texts], [("ok", [b "child" .child, b "toChild" .output, b "fromChild" .input]),
      ("missing", []), ("err", [v "why" .reason])]⟩
  /-- The same, but what it writes as errors (stderr) comes from `fromErrors`, and of the environment it gets only `variables`, each like `HOME=/root`.
  Read both: a program that writes to one waits as soon as 64 KB are there that nobody has read. -/
  | startWith : Act ⟨[v "program" .place, v "arguments" .texts, v "variables" .texts], [("ok", [b "child" .child, b "toChild" .output,
      b "fromChild" .input, b "fromErrors" .input]), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Whether it is over. First wait until it is readable. `status` is 0 to 255, or 256 and the number of the signal
  that ended it. -/
  | childEnded : Act ⟨[b "child" .child], [("ended", [v "status" .nat]), ("running", [b "child" .child]), ("err", [v "why" .reason])]⟩
  /-- Asks it to end (SIGTERM). -/
  | stopChild : Act ⟨[b "child" .child], [("ok", [b "child" .child])]⟩
  /-- Ends it (SIGKILL). Its status must still be asked for. -/
  | killChild : Act ⟨[b "child" .child], [("ok", [b "child" .child])]⟩
  /-- Small pieces go out at once, and do not wait for more. -/
  | noDelay : Act ⟨[b "conn" .connection], [("ok", [b "conn" .connection]), ("err", [b "conn" .connection, v "why" .reason])]⟩
  /-- After so many seconds of silence Linux asks the other side whether it is still there. If no answer comes, the
  connection fails. Without this a connection to a computer that was switched off looks like one that is silent. -/
  | keepAlive : Act ⟨[b "conn" .connection, v "seconds" .nat], [("ok", [b "conn" .connection]), ("err", [b "conn" .connection, v "why" .reason])]⟩
  /-- Who the other side is. -/
  | peerAddress : Act ⟨[b "conn" .connection], [("ok", [b "conn" .connection, v "address" .address]), ("err", [b "conn" .connection, v "why" .reason])]⟩
  | peerAddressSecure (peer : Peer) : Act ⟨[b "conn" (.secure peer)], [("ok", [b "conn" (.secure peer), v "address" .address]), ("err", [b "conn" (.secure peer), v "why" .reason])]⟩
  /-- The number of the user on the other side of a connection inside of this computer. Linux vouches for it. -/
  | peerUser : Act ⟨[b "conn" .connection], [("ok", [b "conn" .connection, v "user" .nat]), ("err", [b "conn" .connection, v "why" .reason])]⟩
  /-- `socket`, `reuse` and `bind` in one, for an address of either kind: `[::1]:80` or `127.0.0.1:80` is for this computer only,
  `[::]:80` for all, also over IPv4. With `share` (`bindShared`), other programs of the same user that do the same can have the port too. -/
  | bindTo (share : Bool) : Act ⟨[v "address" .address], [("ok", [b "socket" .bound]), ("err", [v "why" .reason])]⟩
  /-- Like `socket`, `bind` and `listen`, but for this computer only and with a file instead of a port. The file stays
  when the program ends. Then it is `taken`, until somebody removes it with `removeOwnFile`. -/
  | listenLocal : Act ⟨[v "name" .ownFile], [("ok", [b "socket" .listener]), ("taken", []), ("err", [v "why" .reason])]⟩
  /-- It can be anywhere, such as `/run/postgresql/.s.PGSQL.5432`. -/
  | connectLocal : Act ⟨[v "path" .place], [("ok", [b "conn" .connection]), ("err", [v "why" .reason])]⟩
  /-- To one of our own. -/
  | connectOwn : Act ⟨[v "name" .ownFile], [("ok", [b "conn" .connection]), ("err", [v "why" .reason])]⟩
  | removeOwnFile : Act ⟨[v "name" .ownFile], [("ok", []), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- For IPv4 only. -/
  | openUdp : Act ⟨[], [("ok", [b "udp" .udp]), ("err", [v "why" .reason])]⟩
  /-- Without this Linux takes any port. It is for the side that is asked first. -/
  | bindUdp (all : Bool) : Act ⟨[b "udp" .udp, v "port" .nat], [("ok", [b "udp" .udp]), ("err", [b "udp" .udp, v "why" .reason])]⟩
  /-- `openUdp` and `bindUdp` in one, for an address of either kind. One at an IPv6 address can send to both. -/
  | udpAt : Act ⟨[v "address" .address], [("ok", [b "udp" .udp]), ("err", [v "why" .reason])]⟩
  /-- `ok` does not mean that it has arrived. -/
  | sendTo : Act ⟨[b "udp" .udp, v "address" .address, v "data" .bytes], [("ok", [b "udp" .udp]), ("again", [b "udp" .udp]),
      ("err", [b "udp" .udp, v "why" .reason])]⟩
  /-- One message. Anybody can send one and say that it is from anywhere. -/
  | receiveFrom : Act ⟨[b "udp" .udp], [("got", [b "udp" .udp, v "data" .bytes, v "address" .address]), ("again", [b "udp" .udp]),
      ("err", [b "udp" .udp, v "why" .reason])]⟩
  /-- The terminal of whoever started the program, also when its input and output go elsewhere. -/
  | openTerminal : Act ⟨[], [("ok", [b "terminal" .terminal]), ("err", [v "why" .reason])]⟩
  | windowSize : Act ⟨[b "terminal" .terminal], [("ok", [b "terminal" .terminal, v "lines" .nat, v "columns" .nat]),
      ("err", [b "terminal" .terminal, v "why" .reason])]⟩
  | screenSize : Act ⟨[b "screen" .screen], [("ok", [b "screen" .screen, v "lines" .nat, v "columns" .nat]),
      ("err", [b "screen" .screen, v "why" .reason])]⟩
  /-- From now on each key comes at once and is not shown. -/
  | rawOn : Act ⟨[b "terminal" .terminal], [("ok", [b "screen" .screen]), ("err", [b "terminal" .terminal, v "why" .reason])]⟩
  | rawOff : Act ⟨[b "screen" .screen], [("ok", [b "terminal" .terminal])]⟩
  /-- `eof`: the terminal is gone. -/
  | receiveKeys : Act ⟨[b "conn" .screen, v "most" .nat], [("got", [b "conn" .screen, v "data" .bytes]),
      ("eof", [b "conn" .screen]), ("again", [b "conn" .screen]), ("err", [b "conn" .screen, v "why" .reason])]⟩
  /-- Tells from now on what is made, written, moved or removed in a directory, but not in those below it. An empty path
  is the directory where the program runs. Look into the directory only after this, and you miss nothing. -/
  | watchDirectory (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("ok", [b "notices" .notices]), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- The names of what has changed. One can be there more than once. `lost`: Linux could not keep all, or the directory is
  gone. Then look for yourself. -/
  | nextNotices : Act ⟨[b "notices" .notices], [("got", [b "notices" .notices, v "names" .texts]), ("lost", [b "notices" .notices]),
      ("again", [b "notices" .notices]), ("err", [r "notices" .handle, v "why" .reason])]⟩
  /-- From now on the program can open no file but those below the directory where it runs, and `/etc/resolv.conf`, `/etc/hosts` and `/proc/self/statm` (for `usageNow`) to read them, and can start no other
  program. What is open already stays open. It cannot be taken back. -/
  | confine : Act ⟨[], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- No program that is started can get more rights than this one, and others of the same user cannot look into our
  memory. -/
  | harden : Act ⟨[], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- What `ps` and `top` show, at most 15 bytes. -/
  | nameProcess : Act ⟨[v "name" .text], [("ok", [])]⟩
  /-- For this program and all that it starts from now on: `limitMemory` (bytes; ours counts too), `limitOpen` (open things),
  `limitProcesses` (of this user), `limitFileSize` (bytes), `limitProcessor` (seconds). -/
  | limit (what : Linux.Limit) : Act ⟨[v "most" .nat], [("ok", []), ("err", [v "why" .reason])]⟩
  /-- Of the whole computer: bytes of memory, how many programs want to run (in hundredths, over the last minute), and the
  seconds since it was started. -/
  | systemInfo : Act ⟨[], [("ok", [v "memory" .nat, v "free" .nat, v "load" .nat, v "seconds" .nat]), ("err", [v "why" .reason])]⟩
  /-- Of this program: milliseconds of processor time, and the most bytes of memory so far. -/
  | usage : Act ⟨[], [("ok", [v "milliseconds" .nat, v "memory" .nat]), ("err", [v "why" .reason])]⟩
  /-- Of this program, now: the bytes of memory that it uses, those that it has asked for, and how many things it has open (files, connections and all else with a number, also a few of the runtime of Lean). It can be asked after `confine` too. -/
  | usageNow : Act ⟨[], [("ok", [v "memory" .nat, v "asked" .nat, v "opened" .nat]), ("err", [v "why" .reason])]⟩
  /-- Bytes that are free on the disk of a directory, and all. -/
  | diskSpace (reach : Linux.Reach) : Act ⟨[v "path" reach.val], [("ok", [v "free" .nat, v "all" .nat]), ("missing", []), ("err", [v "why" .reason])]⟩
  /-- Ends the task. -/
  | finish : Act ⟨[], []⟩
  /-- Ends the program. -/
  | exit : Act ⟨[v "status" .nat], []⟩

/-- Whether another task begins at the first outcome. It gets no resources but those of the outcome. -/
def Act.forks {s : Sig} : Act s → Bool | .serve | .serveOrTold => true | _ => false

/-- These concern the whole task and not only the part that they are in: they never come back to it. With
`exit` the kernel closes all. -/
def Act.wholeTask {s : Sig} : Act s → Bool | .exit => false | a => s.outs.isEmpty || a.forks

def waits (name : String) (d : Direction) : List (String × Sigma Act) :=
  Thing.names.filterMap fun (_, t) => if can : t.waits = true then some (name, ⟨_, .wait d t can⟩) else none

/-- Operations by name. If a name is there more than once, the first that fits counts. -/
def acts : List (String × Sigma Act) :=
  [("socket", ⟨_, .socket⟩), ("reuse", ⟨_, .reuse⟩), ("bind", ⟨_, .bind false⟩), ("bindAll", ⟨_, .bind true⟩), ("bindTo", ⟨_, .bindTo false⟩), ("bindShared", ⟨_, .bindTo true⟩), ("listen", ⟨_, .listen⟩),
   ("accept", ⟨_, .accept⟩), ("serve", ⟨_, .serve⟩), ("serveOrTold", ⟨_, .serveOrTold⟩), ("serving", ⟨_, .serving⟩), ("connect", ⟨_, .connect⟩),
   ("connected", ⟨_, .connected⟩), ("receive", ⟨_, .receive⟩),
   ("receive", ⟨_, .receiveLast⟩), ("receive", ⟨_, .receiveUnsent⟩), ("send", ⟨_, .send⟩), ("sendRest", ⟨_, .sendRest⟩), ("endSending", ⟨_, .endSending⟩), ("trustIn", ⟨_, .trustIn⟩), ("secure", ⟨_, .secure⟩), ("identityIn", ⟨_, .identityIn⟩), ("secureAs", ⟨_, .secureAs⟩), ("offer", ⟨_, .offer .known⟩), ("offer", ⟨_, .offer .anybody⟩), ("agreed", ⟨_, .agreed .known⟩), ("agreed", ⟨_, .agreed .anybody⟩), ("joinIdentities", ⟨_, .joinIdentities⟩), ("revocationPlaces", ⟨_, .revocationPlaces⟩), ("checkRevocation", ⟨_, .checkRevocation⟩), ("endSending", ⟨_, .endSendingSecure .known⟩), ("endSending", ⟨_, .endSendingSecure .anybody⟩),
   ("handshake", ⟨_, .handshake .known⟩), ("handshake", ⟨_, .handshake .anybody⟩), ("endSecure", ⟨_, .endSecure .known⟩), ("endSecure", ⟨_, .endSecure .anybody⟩),
   ("send", ⟨_, .sendSecure .known⟩), ("send", ⟨_, .sendSecure .anybody⟩), ("sendRest", ⟨_, .sendRestSecure .known⟩), ("sendRest", ⟨_, .sendRestSecure .anybody⟩), ("receive", ⟨_, .receiveSecure .known⟩), ("receive", ⟨_, .receiveSecure .anybody⟩), ("receive", ⟨_, .receiveUnsentSecure .known⟩), ("receive", ⟨_, .receiveUnsentSecure .anybody⟩), ("after", ⟨_, .after⟩), ("openFile", ⟨_, .openFile .below⟩), ("openFile", ⟨_, .openFile .anywhere⟩),
   ("fileSize", ⟨_, .fileSize⟩), ("readFile", ⟨_, .readFile⟩), ("close", ⟨_, .close⟩),
   ("loadFile", ⟨_, .loadFile⟩), ("loadFile", ⟨_, .loadAt⟩), ("saveFile", ⟨_, .saveFile⟩), ("saveFile", ⟨_, .saveAt false⟩),
   ("saveToDisk", ⟨_, .saveToDisk⟩), ("saveToDisk", ⟨_, .saveAt true⟩), ("clock", ⟨_, .clock⟩), ("clockMilliseconds", ⟨_, .clockMilliseconds⟩), ("moment", ⟨_, .moment⟩), ("print", ⟨_, .print⟩), ("finish", ⟨_, .finish⟩),
   ("exit", ⟨_, .exit⟩), ("tell", ⟨_, .tell⟩),
   ("waitTold", ⟨_, .waitTold⟩), ("sleepUntil", ⟨_, .sleepUntil⟩), ("afterMilliseconds", ⟨_, .afterMilliseconds⟩),
   ("now", ⟨_, .now⟩), ("elapsed", ⟨_, .elapsed⟩), ("isOver", ⟨_, .isOver⟩), ("write", ⟨_, .write⟩), ("write", ⟨_, .writeData⟩), ("openInput", ⟨_, .openInput⟩), ("receive", ⟨_, .receiveInput⟩), ("send", ⟨_, .sendOutput⟩),
   ("sendRest", ⟨_, .sendRestOutput⟩), ("arguments", ⟨_, .arguments⟩), ("environment", ⟨_, .environment⟩), ("nameSettings", ⟨_, .nameSettings⟩), ("random", ⟨_, .random⟩),
   ("openSignals", ⟨_, .openSignals⟩), ("nextSignal", ⟨_, .nextSignal⟩), ("listDirectory", ⟨_, .listDirectory .below⟩), ("listDirectory", ⟨_, .listDirectory .anywhere⟩),
   ("fileInfo", ⟨_, .fileInfo .below⟩), ("fileInfo", ⟨_, .fileInfo .anywhere⟩), ("makeDirectory", ⟨_, .makeDirectory .below⟩), ("makeDirectory", ⟨_, .makeDirectory .anywhere⟩), ("removeFile", ⟨_, .removeFile .below⟩), ("removeFile", ⟨_, .removeFile .anywhere⟩),
   ("removeDirectory", ⟨_, .removeDirectory .below⟩), ("removeDirectory", ⟨_, .removeDirectory .anywhere⟩), ("moveFile", ⟨_, .moveFile .below⟩), ("moveFile", ⟨_, .moveFile .anywhere⟩), ("moveOver", ⟨_, .moveOver .below⟩), ("moveOver", ⟨_, .moveOver .anywhere⟩),
   ("setMode", ⟨_, .setMode⟩), ("openData", ⟨_, .openData⟩), ("openData", ⟨_, .openDataAt⟩), ("lock", ⟨_, .lock⟩),
   ("dataSize", ⟨_, .dataSize⟩), ("readAt", ⟨_, .readAt⟩), ("writeAt", ⟨_, .writeAt⟩), ("resize", ⟨_, .resize⟩),
   ("dataToDisk", ⟨_, .dataToDisk⟩), ("findProgram", ⟨_, .findProgram⟩), ("start", ⟨_, .start⟩), ("startWith", ⟨_, .startWith⟩), ("childEnded", ⟨_, .childEnded⟩), ("stopChild", ⟨_, .stopChild⟩),
   ("killChild", ⟨_, .killChild⟩), ("noDelay", ⟨_, .noDelay⟩), ("keepAlive", ⟨_, .keepAlive⟩), ("peerAddress", ⟨_, .peerAddress⟩), ("peerAddress", ⟨_, .peerAddressSecure .known⟩), ("peerAddress", ⟨_, .peerAddressSecure .anybody⟩),
   ("peerUser", ⟨_, .peerUser⟩), ("listenLocal", ⟨_, .listenLocal⟩), ("connectLocal", ⟨_, .connectOwn⟩), ("connectLocal", ⟨_, .connectLocal⟩), ("removeOwnFile", ⟨_, .removeOwnFile⟩),
   ("openUdp", ⟨_, .openUdp⟩), ("bindUdp", ⟨_, .bindUdp false⟩), ("bindUdpAll", ⟨_, .bindUdp true⟩), ("udpAt", ⟨_, .udpAt⟩), ("sendTo", ⟨_, .sendTo⟩),
   ("receiveFrom", ⟨_, .receiveFrom⟩), ("openTerminal", ⟨_, .openTerminal⟩), ("windowSize", ⟨_, .windowSize⟩), ("windowSize", ⟨_, .screenSize⟩),
   ("rawOn", ⟨_, .rawOn⟩), ("rawOff", ⟨_, .rawOff⟩), ("receive", ⟨_, .receiveKeys⟩), ("watchDirectory", ⟨_, .watchDirectory .below⟩), ("watchDirectory", ⟨_, .watchDirectory .anywhere⟩),
   ("nextNotices", ⟨_, .nextNotices⟩), ("confine", ⟨_, .confine⟩), ("harden", ⟨_, .harden⟩), ("nameProcess", ⟨_, .nameProcess⟩),
   ("limitMemory", ⟨_, .limit .memory⟩), ("limitOpen", ⟨_, .limit .files⟩), ("limitProcesses", ⟨_, .limit .processes⟩),
   ("limitFileSize", ⟨_, .limit .fileSize⟩), ("limitProcessor", ⟨_, .limit .processor⟩), ("systemInfo", ⟨_, .systemInfo⟩),
   ("usage", ⟨_, .usage⟩), ("usageNow", ⟨_, .usageNow⟩), ("diskSpace", ⟨_, .diskSpace .below⟩), ("diskSpace", ⟨_, .diskSpace .anywhere⟩)] ++ waits "waitRead" .readable ++ waits "waitWrite" .writable
  -- Only in the middle of sending: all else is writable nearly always, so this would not wait.
  ++ [("waitEither", ⟨_, .wait .either .unsent rfl⟩), ("waitEither", ⟨_, .wait .either (.unsentSecure .known) rfl⟩), ("waitEither", ⟨_, .wait .either (.unsentSecure .anybody) rfl⟩)]
  ++ Thing.names.filterMap fun (_, t) => if can : t.waits = true then some ("waitReadOrTold", ⟨_, .waitReadOrTold t can⟩) else none

/-! ## Functions -/

/-- What an operation led to: one of the outcomes, with what it gives. -/
structure Did (T : Types) (s : Sig) where
  outcome : Fin s.outs.length
  env : Env T (s.outs.get outcome).2

/-- A Lean function. It cannot reach the outside. It may read and change the cells that it names:
values that all tasks share. -/
structure Fn (T : Types) where
  sig : Sig
  cells : Ctx := []
  run : Env T sig.needs → Env T cells → Did T sig × Env T cells
  /-- It gets and gives only values. So it cannot invent something open. -/
  plain : sig.plain = true
  /-- The cells that it changes, by the bits of `cellBit`. Who waits for one of them looks again. Nothing else depends on it, and no proof does. -/
  writes : UInt64 := 0

/-- A bit for a cell. Two can have the same, and then somebody looks once more than they must. It comes from the name, as the place of a cell is not known before the program is. -/
def cellBit (name : String) : UInt64 := 1 <<< (name.foldl (fun h c => 31 * h + c.val.toUInt64) 7 % 64)
def cellBits (names : List String) : UInt64 := names.foldl (fun b n => b ||| cellBit n) 0

/-- A function that may say that it is too early: `none`. Then its task waits until somebody has changed one of its cells, and it is asked again. -/
structure When (T : Types) where
  sig : Sig
  cells : Ctx
  /-- With `none` the cells come back as they were. -/
  run : Env T sig.needs → Env T cells → Option (Did T sig) × Env T cells
  plain : sig.plain = true
  /-- As in `Fn`, and the same for all its cells. -/
  writes : UInt64
  uses : UInt64
  /-- How long it waits, in milliseconds of the clock of `now`, and what it says then. -/
  late : Env T sig.needs → Option (Nat × Did T sig) := fun _ => none

variable {T : Types}

/-! A wait for cells and for something open at once, whichever is first. What is open is there again at each outcome. -/
/-- The outcomes with one thing more, and then others. -/
def beside (c : String × Ty) : List (String × Ctx) → List (String × Ctx) → List (String × Ctx)
  | [], more => more
  | (x, Γ) :: outs, more => (x, c :: Γ) :: beside c outs more
def Sig.orRead (s : Sig) (r : Res) : Sig :=
  ⟨("conn", .res r) :: s.needs, beside (("conn", .res r)) s.outs [("ready", [("conn", .res r)]), ("err", [("conn", .res r), v "why" .reason])]⟩
/-- If its names leave room for that. -/
def Sig.canRead (s : Sig) : Bool := (s.needs :: s.outs.map (·.2)).all (·.all (·.1 != "conn")) && s.outs.all fun (x, _) => x != "ready" && x != "err"
/-- The same with all that one can wait for, as operations of this name. `states`: what the states are made of, and the value that belongs to each. -/
def Sig.orReads (s : Sig) (states : List (Res × Option Val)) (name : String) : List (String × Sig) :=
  let bases : List Res := states.map fun (r, _) => r
  let all : List Res := Thing.names.map (fun (_, t) => .base t) ++ states.zipIdx.map fun ((_, v), i) => .own i v
  if s.canRead then all.filterMap fun r => if r.waits bases then some (name ++ ".orRead", s.orRead r) else none else []
def Did.beside {needs : Ctx} {r : Res} {more : List (String × Ctx)} (a : r.den T) : (outs : List (String × Ctx)) → (i : Fin outs.length) → Env T (outs.get i).2 → Did T ⟨needs, Core.beside (("conn", .res r)) outs more⟩
  | _ :: _, ⟨0, _⟩, e => ⟨⟨0, Nat.succ_pos _⟩, (a, e)⟩
  | _ :: outs, ⟨i + 1, p⟩, e => let d : Did T ⟨needs, _⟩ := Did.beside a outs ⟨i, Nat.lt_of_succ_lt_succ p⟩ e; ⟨d.outcome.succ, d.env⟩
def Did.past {needs : Ctx} {c : String × Ty} {more : List (String × Ctx)} (d : Did T ⟨needs, more⟩) : (outs : List (String × Ctx)) → Did T ⟨needs, Core.beside c outs more⟩
  | [] => d
  | _ :: outs => let d := d.past outs; ⟨d.outcome.succ, d.env⟩
/-- The cells were first. -/
def When.did (f : When T) (r : Res) (a : r.den T) (d : Did T f.sig) : Did T (f.sig.orRead r) := .beside a f.sig.outs d.outcome d.env
def When.ready (f : When T) (r : Res) (a : r.den T) : Did T (f.sig.orRead r) := .past (⟨(0 : Fin 2), a, ()⟩ : Did T ⟨_, [("ready", [("conn", .res r)]), ("err", [("conn", .res r), v "why" .reason])]⟩) f.sig.outs
def When.failed (f : When T) (r : Res) (a : r.den T) (why : (Ty.val .reason).den T) : Did T (f.sig.orRead r) := .past (⟨(1 : Fin 2), a, why, ()⟩ : Did T ⟨_, [("ready", [("conn", .res r)]), ("err", [("conn", .res r), v "why" .reason])]⟩) f.sig.outs

/-- What is there without it. -/
@[reducible] def Slot.rest : {Γ : Ctx} → {t : Ty} → Slot Γ t → Ctx
  | _ :: Γ, _, .here => Γ
  | (x, u) :: _, _, .skip s => (x, u) :: s.rest
def Slot.open : {Γ : Ctx} → {t : Ty} → (s : Slot Γ t) → Env T Γ → t.den T × Env T s.rest
  | _, _, .here, (a, rest) => (a, rest)
  | (_, _) :: _, _, .skip s, (b, rest) => let (a, rest) := s.open rest; (a, b, rest)
def Slot.close : {Γ : Ctx} → {t : Ty} → (s : Slot Γ t) → t.den T → Env T s.rest → Env T Γ
  | _, _, .here, a, rest => (a, rest)
  | (_, u) :: _, _, .skip s, a, e => let (b, rest) : u.den T × Env T s.rest := e; (b, s.close a rest)

/-- Where all cells of a function are. None is there twice. -/
inductive Slots : (all : Ctx) → Ctx → Type
  | done {all} : Slots all []
  | more {all x t Γ} (slot : Slot all t) (others : Slots slot.rest Γ) : Slots all ((x, t) :: Γ)

/-- The cells that the function does not name. -/
@[reducible] def Slots.rest : {all Γ : Ctx} → Slots all Γ → Ctx
  | all, _, .done => all
  | _, _, .more _ others => others.rest
/-- Takes the cells of a function out. While it runs nobody else holds them, so Lean can change a big table
in place and need not copy it. -/
def Slots.open : {all Γ : Ctx} → (s : Slots all Γ) → Env T all → Env T Γ × Env T s.rest
  | _, _, .done, e => ((), e)
  | _, _, .more slot others, e =>
    let (a, e) := slot.open e
    let (as, e) := others.open e
    ((a, as), e)
def Slots.close : {all Γ : Ctx} → (s : Slots all Γ) → Env T Γ → Env T s.rest → Env T all
  | _, _, .done, _, e => e
  | _, _, .more slot others, (a, as), e => slot.close a (others.close as e)

theorem Slot.open_close : {Γ : Ctx} → {t : Ty} → (s : Slot Γ t) → (a : t.den T) → (e : Env T s.rest) →
    s.open (s.close a e) = (a, e)
  | _, _, .here, _, _ => rfl
  | (_, u) :: _, _, .skip s, a, e => by
    let (b, rest) : u.den T × Env T s.rest := e
    show (_, _, _) = _; simp only [s.open_close a rest]
theorem Slot.close_open : {Γ : Ctx} → {t : Ty} → (s : Slot Γ t) → (e : Env T Γ) →
    s.close (s.open e).1 (s.open e).2 = e
  | _, _, .here, (_, _) => rfl
  | (_, _) :: _, _, .skip s, (_, rest) => by simp [Slot.open, Slot.close, s.close_open rest]

/-- Whether these are among those that `common` marks, by their place. The first says it for all of them, see `RawProg.common`. -/
def Slot.among : {Γ : Ctx} → {t : Ty} → Slot Γ t → List Bool → Bool
  | _, _, .here, b :: _ => b
  | (_, _) :: _, _, .skip s, _ :: l => s.among l
  | _, _, _, [] => false
def Slots.among {all Γ : Ctx} : Slots all Γ → List Bool → Bool
  | .done, _ => false
  | .more slot _, l => slot.among l

/-- **A function changes no cell but its own**: what it gives is in its cells afterwards, and the others are
as they were. -/
theorem Slots.open_close : {all Γ : Ctx} → (s : Slots all Γ) → (new : Env T Γ) → (e : Env T s.rest) →
    s.open (s.close new e) = (new, e)
  | _, _, .done, _, _ => rfl
  | _, _, .more slot others, (a, as), e => by simp [Slots.open, Slots.close, slot.open_close, others.open_close as e]
theorem Slots.close_open : {all Γ : Ctx} → (s : Slots all Γ) → (e : Env T all) →
    s.close (s.open e).1 (s.open e).2 = e
  | _, _, .done, _ => rfl
  | _, _, .more slot others, e => by simp [Slots.open, Slots.close, others.close_open, slot.close_open]

/-! ## States of libraries -/

/-- A state that a library makes of a thing of the kernel, such as a connection that owes an answer. -/
structure State where
  /-- The library. The program itself has no name. -/
  home : String
  base : Res
  /-- A value that belongs to the thing, with a name. -/
  field : Option (String × Val)
  kernel : base.isOwn = false

def State.fields (s : State) : Ctx := match s.field with | none => [] | some (x, t) => [(x, .val t)]
def State.res (s : State) (i : Nat) : Res := .own i (s.field.map (·.2))
def State.making (s : State) (i : Nat) : Sig :=
  ⟨("it", .res s.base) :: s.fields, [("ok", [("it", .res (s.res i))])]⟩
def State.opening (s : State) (i : Nat) : Sig :=
  ⟨[("it", .res (s.res i))], [("ok", ("it", .res s.base) :: s.fields)]⟩

def Res.ofHandle : (r : Res) → r.isOwn = false → Handle → r.den T
  | .base _, _, h => h
theorem Res.thing_ofHandle : (r : Res) → (k : r.isOwn = false) → (h : Handle) →
    r.thing (T := T) (r.ofHandle k h) = h
  | .base _, _, _ => rfl

def State.make : (s : State) → (i : Nat) → Env T (s.making i).needs → Did T (s.making i)
  | ⟨_, base, none, _⟩, _, (a, _) => ⟨(0 : Fin 1), base.thing a, ()⟩
  | ⟨_, base, some _, _⟩, _, (a, v, _) => ⟨(0 : Fin 1), (base.thing a, v), ()⟩
def State.open : (s : State) → (i : Nat) → Env T (s.opening i).needs → Did T (s.opening i)
  | ⟨_, base, none, k⟩, _, (a, _) => ⟨(0 : Fin 1), base.ofHandle k a, ()⟩
  | ⟨_, base, some _, k⟩, _, ((a, v), _) => ⟨(0 : Fin 1), base.ofHandle k a, v, ()⟩

/-- Making and opening a state neither lose nor double the thing in it. -/
theorem State.make_handles : (s : State) → (i : Nat) → (e : Env T (s.making i).needs) →
    (s.make i e).env.handles = e.handles
  | ⟨_, _, none, _⟩, _, (_, _) => rfl
  | ⟨_, _, some _, _⟩, _, (_, _, _) => rfl
theorem State.open_handles : (s : State) → (i : Nat) → (e : Env T (s.opening i).needs) →
    (s.open i e).env.handles = e.handles
  | ⟨_, base, none, k⟩, _, (a, _) => congrArg (· :: []) (base.thing_ofHandle k a)
  | ⟨_, base, some _, k⟩, _, ((a, _), _) => congrArg (· :: []) (base.thing_ofHandle k a)

/-! ## Duties: what must be done once, and is nothing of the kernel -/

/-- Such as an answer to a call that came over a connection with many calls. The connection belongs to another task, so nothing of the
kernel could remind of it. -/
structure Owed where
  /-- The library, as with a state. -/
  home : String
  field : Option (String × Val)

def Owed.fields (d : Owed) : Ctx := match d.field with | none => [] | some (x, t) => [(x, .val t)]
def Owed.ty (d : Owed) (i : Nat) : Ty := .duty i (d.field.map (·.2))
def Owed.making (d : Owed) (i : Nat) : Sig := ⟨d.fields, [("ok", [("it", d.ty i)])]⟩
def Owed.opening (d : Owed) (i : Nat) : Sig := ⟨[("it", d.ty i)], [("ok", d.fields)]⟩

def Owed.make : (d : Owed) → (i : Nat) → Env T (d.making i).needs → Did T (d.making i)
  | ⟨_, none⟩, _, _ => ⟨(0 : Fin 1), (), ()⟩
  | ⟨_, some _⟩, _, (v, _) => ⟨(0 : Fin 1), v, ()⟩
def Owed.open : (d : Owed) → (i : Nat) → Env T (d.opening i).needs → Did T (d.opening i)
  | ⟨_, none⟩, _, _ => ⟨(0 : Fin 1), ()⟩
  | ⟨_, some _⟩, _, (v, _) => ⟨(0 : Fin 1), v, ()⟩

/-- Nothing of the kernel is in it, neither before nor after. -/
theorem Owed.make_handles : (d : Owed) → (i : Nat) → (e : Env T (d.making i).needs) → (d.make i e).env.handles = [] ∧ e.handles = []
  | ⟨_, none⟩, _, _ => ⟨rfl, rfl⟩
  | ⟨_, some _⟩, _, (_, _) => ⟨rfl, rfl⟩
theorem Owed.open_handles : (d : Owed) → (i : Nat) → (e : Env T (d.opening i).needs) → (d.open i e).env.handles = [] ∧ e.handles = []
  | ⟨_, none⟩, _, (_, _) => ⟨rfl, rfl⟩
  | ⟨_, some _⟩, _, (_, _) => ⟨rfl, rfl⟩

/-! ## Pools -/

/-- A place where open things lie that no task holds, such as connections for the next who needs one. -/
structure Pool where
  /-- The library. Only its parts can put something in or take it out. -/
  home : String
  res : Res
  /-- No more than so many. -/
  most : Nat

def Pool.putting (p : Pool) : Sig :=
  ⟨[("it", .res p.res), ("key", .val .nat)], [("ok", []), ("full", [("it", .res p.res)])]⟩
def Pool.taking (p : Pool) : Sig := ⟨[("key", .val .nat)], [("ok", [("it", .res p.res)]), ("none", [])]⟩

/-- Where a pool is in the list of all. -/
inductive Seat : List Pool → Pool → Type
  | here {p ps} : Seat (p :: ps) p
  | skip {p q ps} (s : Seat ps p) : Seat (q :: ps) p

/-- What lies in the pools. The last one that came is the first. -/
@[reducible] def Store (T : Types) : List Pool → Type
  | [] => Unit
  | p :: ps => List (Nat × p.res.den T) × Store T ps

def Store.empty : (ps : List Pool) → Store T ps
  | [] => ()
  | _ :: ps => ([], empty ps)
def Store.count : {ps : List Pool} → {p : Pool} → Seat ps p → Store T ps → Nat
  | _, _, .here, (l, _) => l.length
  | _, _, .skip s, (_, rest) => count s rest
def Store.put : {ps : List Pool} → {p : Pool} → Seat ps p → Nat → p.res.den T → Store T ps → Store T ps
  | _, _, .here, key, a, (l, rest) => ((key, a) :: l, rest)
  | _, _, .skip s, key, a, (l, rest) => (l, put s key a rest)

/-- Takes out the first with this key. -/
def pull {α : Type} (key : Nat) : List (Nat × α) → Option (α × List (Nat × α))
  | [] => none
  | (k, a) :: l => if k = key then some (a, l) else (pull key l).map fun (b, l) => (b, (k, a) :: l)
def Store.take : {ps : List Pool} → {p : Pool} → Seat ps p → Nat → Store T ps → Option (p.res.den T × Store T ps)
  | _, _, .here, key, (l, rest) => (pull key l).map fun (a, l) => (a, (l, rest))
  | _, _, .skip s, key, (l, rest) => (take s key rest).map fun (a, rest) => (a, (l, rest))

/-- The operations. If the pool is full, the thing comes back. -/
def Pool.put {ps : List Pool} (p : Pool) (s : Seat ps p) : Env T p.putting.needs → Store T ps → Did T p.putting × Store T ps
  | (a, key, _), all => if all.count s < p.most then (⟨(0 : Fin 2), ()⟩, all.put s key a) else (⟨(1 : Fin 2), a, ()⟩, all)
def Pool.take {ps : List Pool} (p : Pool) (s : Seat ps p) : Env T p.taking.needs → Store T ps → Did T p.taking × Store T ps
  | (key, _), all => match all.take s key with
    | some (a, all) => (⟨(0 : Fin 2), a, ()⟩, all)
    | none => (⟨(1 : Fin 2), ()⟩, all)

/-! ## Queues: what others send to an actor -/

/-- A kind of inbox. While the program runs, there can be any number of each. -/
structure Queue where
  val : Val
  /-- No more than so many lie in one. -/
  most : Nat

def Queue.opening (i : Nat) : Sig := ⟨[], [("ok", [b "inbox" (.inbox i), v "to" (.to i)])]⟩
def Queue.closing (i : Nat) : Sig := ⟨[b "inbox" (.inbox i)], [("ok", [])]⟩
def Queue.sending (q : Queue) (i : Nat) : Sig := ⟨[v "to" (.to i), v "data" q.val], [("ok", []), ("full", []), ("gone", [])]⟩
def Queue.receiving (q : Queue) (i : Nat) : Sig := ⟨[b "inbox" (.inbox i)], [("got", [b "inbox" (.inbox i), v "data" q.val])]⟩
def Queue.receivingBy (q : Queue) (i : Nat) : Sig :=
  ⟨[b "inbox" (.inbox i), v "deadline" .time], [("got", [b "inbox" (.inbox i), v "data" q.val]), ("late", [b "inbox" (.inbox i)])]⟩
/-- A part that goes on by itself, and nobody waits for it. -/
def Sig.spawning (s : Sig) : Sig := ⟨s.needs, [("ok", [])]⟩

/-! ## What another thread will say. The numbers are the place of the part. -/

def Sig.beginning (s : Sig) (part : Nat) : Sig := ⟨s.needs, [("ok", [("it", .later part)])]⟩
def Sig.awaiting (s : Sig) (part : Nat) : Sig := ⟨[("it", .later part)], s.outs⟩
def forgetting (part : Nat) : Sig := ⟨[("it", .later part)], [("ok", [])]⟩

/-! ## Graphs -/

/-- What all graphs of a program know of each other. -/
structure World (T : Types) where
  states : List State := []
  duties : List Owed := []
  pools : List Pool := []
  queues : List Queue := []
  /-- The library of each part. -/
  homes : Nat → String := fun _ => ""
  cells : Ctx
  /-- The types of the parts. The main graph comes first. -/
  sigs : Array Sig

abbrev World.bases (W : World T) : List Res := W.states.map (·.base)

/-- What a node of the library `home` can do. -/
inductive Op (W : World T) (home : String) : Sig → Type
  | act {s} (act : Act s) : Op W home s
  | fn (f : Fn T) (slots : Slots W.cells f.cells) : Op W home f.sig
  | when_ (f : When T) (slots : Slots W.cells f.cells) : Op W home f.sig
  /-- The same, or until something open can be read, whichever is first. It can also be a state of a library: it stays closed, and only its library can read. If the cells are as it needs them, that counts. -/
  | whenRead (f : When T) (slots : Slots W.cells f.cells) (r : Res) (can : r.waits W.bases = true) : Op W home (f.sig.orRead r)
  | call (part : Fin W.sigs.size) : Op W home W.sigs[part]
  /-- The same on another thread, while the other tasks go on. What is open goes there and comes back, so until then the task does not
  have it. A part without exits would never come back. -/
  | apart (part : Fin W.sigs.size) (goes : W.sigs[part].goes W.bases = true) (ends : W.sigs[part].outs.isEmpty = false) : Op W home W.sigs[part]
  /-- The same, but the task goes on at once. It gets the outcome with `await`, or says with `forget` that it does not want it. -/
  | begin (part : Fin W.sigs.size) (goes : W.sigs[part].goes W.bases = true) (ends : W.sigs[part].outs.isEmpty = false) : Op W home (W.sigs[part].beginning part)
  | await (part : Fin W.sigs.size) (goes : W.sigs[part].goes W.bases = true) (ends : W.sigs[part].outs.isEmpty = false) : Op W home (W.sigs[part].awaiting part)
  /-- Only if nothing open can come back, or it would be lost. -/
  | forget (part : Fin W.sigs.size) (plain : W.sigs[part].outs.all (·.2.noRes) = true) : Op W home (forgetting part)
  /-- Only the library that a state belongs to can make it or open it. -/
  | make (i : Fin W.states.length) (mine : W.states[i].home = home) : Op W home (W.states[i].making i)
  | open_ (i : Fin W.states.length) (mine : W.states[i].home = home) : Op W home (W.states[i].opening i)
  | owe (i : Fin W.duties.length) (mine : W.duties[i].home = home) : Op W home (W.duties[i].making i)
  | settle (i : Fin W.duties.length) (mine : W.duties[i].home = home) : Op W home (W.duties[i].opening i)
  /-- The same is true of a pool. -/
  | put {p : Pool} (seat : Seat W.pools p) (mine : p.home = home) : Op W home p.putting
  | take {p : Pool} (seat : Seat W.pools p) (mine : p.home = home) : Op W home p.taking
  /-- An inbox belongs to the task that has it, so all libraries may use a queue. -/
  | openBox (i : Fin W.queues.length) : Op W home (Queue.opening i)
  | closeBox (i : Fin W.queues.length) : Op W home (Queue.closing i)
  | post (i : Fin W.queues.length) : Op W home (W.queues[i].sending i)
  | receive (i : Fin W.queues.length) : Op W home (W.queues[i].receiving i)
  | receiveBy (i : Fin W.queues.length) : Op W home (W.queues[i].receivingBy i)
  /-- What is open in its needs goes with it. Nothing open can come back, or it would be lost. -/
  | spawn (part : Fin W.sigs.size) (plain : W.sigs[part].outs.all (·.2.noRes) = true) : Op W home W.sigs[part].spawning

def Op.forks {W : World T} {home : String} {s : Sig} : Op W home s → Bool | .act a => a.forks | _ => false
def Op.wholeTask {W : World T} {home : String} {s : Sig} : Op W home s → Bool
  | .act a => a.wholeTask
  | op => s.outs.isEmpty || op.forks

/-- An edge goes to a node, or leaves the part by an exit. -/
inductive Target (nodes exits : Nat) | node (i : Fin nodes) | exit (e : Fin exits)

/-- What there is at a target. -/
def there (ctxs : Array Ctx) (outs : List (String × Ctx)) : Target ctxs.size outs.length → Ctx
  | .node i => ctxs[i]
  | .exit e => (outs.get e).2

/-- A function on `Fin n` that was computed once for all. It is read without calling anything. -/
structure Table {n : Nat} (β : Fin n → Type) where
  all : Array (Sigma β)
  size : all.size = n
  right : ∀ i (h : i < all.size), ((all[i]'h).1 : Nat) = i
@[inline] def Table.get {n : Nat} {β : Fin n → Type} (t : Table β) (i : Fin n) : β i :=
  have h : (i : Nat) < t.all.size := Nat.lt_of_lt_of_eq i.2 t.size.symm
  have e : (t.all[(i : Nat)]).1 = i := Fin.ext (t.right i h)
  e ▸ (t.all[(i : Nat)]).2
instance {n : Nat} {β : Fin n → Type} : CoeFun (Table β) fun _ => (i : Fin n) → β i := ⟨Table.get⟩

structure Edge (ctxs : Array Ctx) (outs : List (String × Ctx)) (Γ : Ctx) where
  target : Target ctxs.size outs.length
  fits : Fits Γ (there ctxs outs target)

/-- An edge for an outcome with the results `Ρ`, and how one collects what the next node has: from the results and what was left (`late`), or what was there before the node (`soon`). -/
structure Way (T : Types) (ctxs : Array Ctx) (outs : List (String × Ctx)) {Γ needs rest : Ctx} (take : Take Γ needs rest) (Ρ : Ctx) (name : String → String) extends Edge ctxs outs (Ρ.rename name ++ rest) where
  late : { p : Plan T Ρ rest Ρ rest (there ctxs outs target) // ∀ r e, p.run r e = fits.run (r.renameJoin name e) }
  soon : { p : Plan T Ρ Γ Ρ Γ (there ctxs outs target) // ∀ r e, p.run r e = fits.run (r.renameJoin name (take.run e).2) }
def Edge.way {ctxs : Array Ctx} {outs : List (String × Ctx)} {Γ needs rest : Ctx} (take : Take Γ needs rest) (Ρ : Ctx) (name : String → String) (edge : Edge ctxs outs (Ρ.rename name ++ rest)) : Way T ctxs outs take Ρ name :=
  { edge with
    late := ⟨(edge.fits.sources (.news name .all Ρ fun _ s => s)).plan .here .here, fun r e => by
      rw [Sources.plan_run, Fits.sources_run, Sources.news_run name _ r e Ρ _ r fun _ _ => rfl, Sources.all_run]⟩
    soon := ⟨(edge.fits.sources (.news name (take.sources .all).2 Ρ fun _ s => s)).plan .here .here, fun r e => by
      rw [Sources.plan_run, Fits.sources_run, Sources.news_run name _ r e Ρ _ r fun _ _ => rfl]
      have := congrArg Prod.snd (Take.sources_run r e take .all)
      rw [Sources.all_run] at this
      exact congrArg (fun x => edge.fits.run (r.renameJoin name x)) this⟩ }
/-- What an operation takes, and what it leaves. -/
def Take.needsPlan {Γ needs rest : Ctx} (take : Take Γ needs rest) : { p : Plan T [] Γ [] Γ needs // ∀ e, p.run () e = (take.run e).1 } :=
  ⟨(take.sources .all).1.plan .here .here, fun e => by
    have := congrArg Prod.fst (Take.sources_run (T := T) (Ρ := []) () e take .all)
    rw [Sources.all_run] at this; rw [Sources.plan_run]; exact this⟩
def Take.leftPlan {Γ needs rest : Ctx} (take : Take Γ needs rest) : { p : Plan T [] Γ [] Γ rest // ∀ e, p.run () e = (take.run e).2 } :=
  ⟨(take.sources .all).2.plan .here .here, fun e => by
    have := congrArg Prod.snd (Take.sources_run (T := T) (Ρ := []) () e take .all)
    rw [Sources.all_run] at this; rw [Sources.plan_run]; exact this⟩
def Fits.plan {Γ needs : Ctx} (fits : Fits Γ needs) : { p : Plan T [] Γ [] Γ needs // ∀ e, p.run () e = fits.run e } :=
  ⟨(fits.sources .all).plan .here .here, fun e => by rw [Sources.plan_run, Fits.sources_run, Sources.all_run]⟩

/-- One node: an operation, where it takes what it needs, and an edge for every outcome. -/
structure Block (W : World T) (home : String) (ctxs : Array Ctx) (outs : List (String × Ctx)) (Γ : Ctx) where
  {sig : Sig}
  {rest : Ctx}
  op : Op W home sig
  take : Take Γ sig.needs rest
  /-- The names of the results here. -/
  name : String → String
  next : Table fun i : Fin sig.outs.length => Way T ctxs outs take (sig.outs.get i).2 name
  /-- Where a task ends or begins, nothing is open but what the operation knows of. -/
  closed : (sig.outs.isEmpty || op.forks) = true → rest.noRes = true
  /-- Only a graph without exits may end or double its task, or call a part that has no exits. Whoever
  calls such a part leaves nothing open behind, by `closed`. So nothing open is forgotten in the
  callers either, however many there are. -/
  whole : op.wholeTask = true → outs.isEmpty = true
  needs : { p : Plan T [] Γ [] Γ sig.needs // ∀ e, p.run () e = (take.run e).1 }
  left : { p : Plan T [] Γ [] Γ rest // ∀ e, p.run () e = (take.run e).2 }

structure Body (W : World T) (home : String) (s : Sig) where
  ctxs : Array Ctx
  block : Table fun i : Fin ctxs.size => Block W home ctxs s.outs ctxs[i]
  entry : Edge ctxs s.outs s.needs
  start : { p : Plan T [] s.needs [] s.needs (there ctxs s.outs entry.target) // ∀ e, p.run () e = entry.fits.run e }

def mainSig (far : Bool) : Sig := ⟨if far then [("outside", .val .outside)] else [], []⟩
@[no_expose] def mainEnv : (far : Bool) → Env T (mainSig far).needs | true => (.given, ()) | false => ()

structure Prog (T : Types) where
  world : World T
  body : Table fun i : Fin world.sigs.size => Body world (world.homes i) world.sigs[i]
  main : Fin world.sigs.size
  /-- Whether it asks for `outside`. -/
  far : Bool
  /-- Else the main graph needs nothing, and it has no exits. -/
  plain : world.sigs[main] = mainSig far
  /-- How many threads there are besides the first one. With 0, it does all. -/
  threads : Nat := 0
  /-- Which cells other threads use too, by their place in `world.cells`. -/
  common : List Bool := []
  /-- Which parts go on in the first thread when somebody spawns them, by their place in `world.sigs`. -/
  stays : Array Bool := #[]

/-- **From node to node, nothing open is lost or doubled**: what an operation took and what was left are
all that was there, and the next node has exactly the results and what was left. -/
theorem Block.handles {W : World T} {home ctxs outs Γ} (b : Block W home ctxs outs Γ) (e : Env T Γ)
    (i : Fin b.sig.outs.length) (got : Env T (b.sig.outs.get i).2) :
    ((b.take.run e).1.handles ++ (b.take.run e).2.handles).Perm e.handles ∧
    (((b.next i).fits.run ((got.rename b.name).join (b.take.run e).2)).handles).Perm
      (got.handles ++ (b.take.run e).2.handles) :=
  ⟨b.take.handles e, by
    simpa [Env.handles_join, Env.handles_rename] using
      (b.next i).fits.handles ((got.rename b.name).join (b.take.run e).2)⟩

end Tsunagi.Core
