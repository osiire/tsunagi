module
public import Tsunagi.Run.Std
public import Tsunagi.Linux.Replace
public import Tsunagi.Linux.Children
public import Tsunagi.Linux.More
/-! What each operation asks of the kernel, and the proof that this is right (`perform_safe`): it only
makes calls that it may make, and what it gives is in the state that its type says, whatever Linux
answers. The numbers are those of the outcomes in the type of the operation. -/

@[expose] public section
namespace Tsunagi.Core

variable {T : Types}
open Linux

/-- Why a program serves no longer. -/
inductive Ending
  /-- A task has said so. -/
  | told
  | failed (why : Reason)

inductive Step (T : Types) (s : Sig)
  | did (d : Did T s)
  /-- Epoll will tell. -/
  | wait (until_ : Nat) (ready timeout : Did T s)
  /-- The same, but `tell` can end it too. -/
  | listen (until_ : Nat) (key : Nat) (ready told timeout : Did T s)
  /-- Wakes those who wait with this key. -/
  | tell (key : Nat) (d : Did T s)
  /-- `key`: with it, `tell` ends it. -/
  | serve (listener : Handle) (most : Nat) (key : Option Nat) (connection : Handle → Did T s) (after_ : Ending → Did T s)
  /-- Wants to know how many tasks began with a connection. -/
  | count (d : Nat → Did T s)
  /-- A second task begins. -/
  | split (here new : Did T s)
  | finish
  | exit (status : UInt8)

/-- For names of files. -/
def nameMost : Nat := 4096
/-- For SO_SNDBUF. Without it a slow client seems to be stuck. -/
def sendBuffer : UInt32 := 131072
/-- For `readAt`. -/
def readMost : Nat := 16777216
/-- The first two numbers of `/proc/self/statm`: how many pages of memory are asked for, and how many are there. -/
def pagesOf (data : ByteArray) : Option (Nat × Nat) :=
  match (String.fromUTF8? data).map (·.splitOn " ") with
  | some (asked :: used :: _) => do return (← asked.toNat?, ← used.toNat?)
  | _ => none
/-- Sends something new. What Linux has not taken is in the handle. -/
def pushNew (h : Handle) (data : ByteArray) : Talk (Except Reason Handle) := do
  match ← (Call.send .socket h.fd data 0 true).ask with
  | .ok n => return .ok { h with rest := data, from_ := n.toNat }
  | .error e => return if passing e then .ok { h with rest := data, from_ := 0 } else .error (.of e)
/-- Sends more of what is in the handle. -/
def pushRest (h : Handle) : Talk (Except Reason Handle) := do
  match ← (Call.send .socket h.fd h.rest h.from_ false).ask with
  | .ok n => return .ok { h with from_ := h.from_ + n.toNat }
  | .error e => return if passing e then .ok h else .error (.of e)
/-- `none`: nothing is there yet. -/
def pullSome (h : Handle) (most : Nat) : Talk (Except Reason (Option ByteArray)) := do
  match ← (Call.recv .socket h.fd (piece most)).ask with
  | .ok data => return .ok (some data)
  | .error e => return if passing e then .ok none else .error (.of e)
/-- Something of OpenSSL. It does not touch what is open. -/
def tls {α : Type} (c : Call α) : Talk (Except Reason α) := do
  match ← c.ask with
  | .ok a => return .ok a
  | .error e => return .error (.of e)
def Handle.sent (h : Handle) : Handle := { h with rest := .empty, from_ := 0 }

/-- `id` is the number that epoll will tell when the wait of this task is over. `busy`: the program
serves a port already. -/
def perform (epoll : UInt32) (id : Nat) (busy : Bool) : {s : Sig} → Act s → Env T s.needs → Talk (Step T s)
  | _, .socket, _ => do
    match ← (Call.socket false false).ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .reuse, (h, _) => do
    match ← (Call.setOption h.fd .reuse).ask, ← (Call.setOption h.fd (.sendBuffer sendBuffer)).ask with
    | .ok _, .ok _ => return .did ⟨0, h, ()⟩
    | .error e, _ | .ok _, .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .bind all, (h, port, _) => do
    if port ≥ 65536 then return .did ⟨1, h, .impossible, ()⟩ else
    match ← (Call.bind h.fd (.four (if all then 0 else 0x7f000001)) (.ofNat port)).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .listen, (h, queue, _) => do
    match ← (Call.setNonblocking h.fd).ask with
    | .error e => return .did ⟨1, h, .of e, ()⟩
    | .ok _ => match ← (Call.listen h.fd (.ofNat (min queue 65535))).ask with
      | .ok _ => return .did ⟨0, h, ()⟩
      | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .accept, (h, _) => do
    match ← (Call.accept h.fd).ask with
    | .ok fd => return .did ⟨0, h, { fd }, ()⟩
    | .error e => return .did (if acceptAgain.contains e then ⟨1, h, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .serve, (h, most, _) => do
    if busy then return .did ⟨1, h, .impossible, ()⟩ else
    match ← (Call.epollCtl epoll (if h.known then .change else .add) h.fd 1 0).ask with
    | .ok _ => return .serve { h with known := true } (max 1 most) none (fun c => ⟨0, c, ()⟩) fun
      | .failed why => ⟨1, { h with known := true }, why, ()⟩
      -- Without a key nobody can say so.
      | .told => ⟨1, { h with known := true }, .impossible, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .serveOrTold, (h, most, key, _) => do
    if busy then return .did ⟨2, h, .impossible, ()⟩ else
    match ← (Call.epollCtl epoll (if h.known then .change else .add) h.fd 1 0).ask with
    | .ok _ => return .serve { h with known := true } (max 1 most) (some key) (fun c => ⟨0, c, ()⟩) fun
      | .told => ⟨1, { h with known := true }, ()⟩
      | .failed why => ⟨2, { h with known := true }, why, ()⟩
    | .error e => return .did ⟨2, h, .of e, ()⟩
  | _, .serving, _ => return .count fun n => ⟨0, n, ()⟩
  | _, .connect, (a, _) => do
    match ← (Call.socket true a.ip.isSix).ask with
    | .error e => return .did ⟨1, .of e, ()⟩
    | .ok fd => match ← (Call.connect fd a.ip a.port).ask with
      | .ok _ => return .did ⟨0, { fd }, ()⟩
      | .error e =>
        if e = EINPROGRESS then return .did ⟨0, { fd }, ()⟩ else
        let _ ← (Call.close fd).ask
        return .did ⟨1, .of e, ()⟩
  | _, .connected, (h, _) => do
    match ← (Call.peer h.fd).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error _ => match ← (Call.problem h.fd).ask with
      -- 0: it is still being made.
      | .ok e => return .did ⟨1, h, if e == 0 then .silent else .of e, ()⟩
      | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .endSending, (h, _) => do
    match ← (Call.endSending h.fd).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .receive, (h, most, _) | _, .receiveLast, (h, most, _) | _, .receiveUnsent, (h, most, _) => do
    match ← (Call.recv .socket h.fd (piece most)).ask with
    | .ok data => return .did (if data.isEmpty then ⟨1, h, ()⟩ else ⟨0, h, data, ()⟩)
    | .error e => return .did (if passing e then ⟨2, h, ()⟩ else ⟨3, h, .of e, ()⟩)
  | _, .send, (h, data, _) => do
    match ← (Call.send .socket h.fd data 0 true).ask with
    | .ok n => return .did (if n.toNat ≥ data.size then ⟨0, h, ()⟩ else ⟨1, { h with rest := data, from_ := n.toNat }, ()⟩)
    | .error e => return .did (if passing e then ⟨1, { h with rest := data, from_ := 0 }, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .sendRest, (h, _) => do
    match ← (Call.send .socket h.fd h.rest h.from_ false).ask with
    | .ok n => return .did (if h.from_ + n.toNat ≥ h.rest.size then ⟨0, { h with rest := .empty, from_ := 0 }, ()⟩
        else ⟨1, { h with from_ := h.from_ + n.toNat }, ()⟩)
    | .error e => return .did (if passing e then ⟨1, h, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .trustIn, (data, _) => do
    match ← tls (.tlsTrust data) with
    | .ok t => return .did ⟨0, t, ()⟩
    | .error _ => return .did ⟨1, ()⟩
  | _, .secure, (h, host, trust, _) => do
    if isHost host = false then return .did ⟨1, h, .impossible, ()⟩ else
    match ← tls (.tlsBegin trust host) with
    | .ok s => return .did ⟨0, { h with session := some s }, ()⟩
    | .error why => return .did ⟨1, h, why, ()⟩
  | _, .identityIn, (certificate, key, _) => do
    match ← tls (.tlsIdentity certificate key) with
    | .ok i => return .did ⟨0, i, ()⟩
    | .error _ => return .did ⟨1, ()⟩
  | _, .joinIdentities, (identity, other, _) => do
    match ← tls (.tlsJoin identity other) with
    | .ok i => return .did ⟨0, i, ()⟩
    | .error _ => return .did ⟨1, ()⟩
  | _, .revocationPlaces, (h, _) => do
    let some s := h.session | return .did ⟨0, h, .empty, ()⟩
    match ← tls (.tlsLists s) with
    | .ok data => return .did ⟨0, h, data, ()⟩
    -- Then `checkRevocation` says that it does not know.
    | .error _ => return .did ⟨0, h, .empty, ()⟩
  | _, .checkRevocation, (h, data, _) => do
    let some s := h.session | return .did ⟨2, h, .impossible, ()⟩
    match ← tls (.tlsRevoked s data) with
    | .ok n => return .did (if n = 0 then ⟨0, h, ()⟩ else if n = 23 then ⟨1, h, ()⟩ else ⟨2, h, .untrusted n, ()⟩)
    | .error why => return .did ⟨2, h, why, ()⟩
  | _, .secureAs, (h, identity, _) => do
    match ← tls (.tlsGreet identity) with
    | .ok s => return .did ⟨0, { h with session := some s }, ()⟩
    | .error why => return .did ⟨1, h, why, ()⟩
  | _, .offer _, (h, protocols, _) => do
    let some s := h.session | return .did ⟨1, h, .impossible, ()⟩
    if protocols.any (fun p => p.isEmpty || p.utf8ByteSize > 255) then return .did ⟨1, h, .impossible, ()⟩ else
    match ← tls (.tlsOffer s (protocols.foldl (fun out p => out.push p.utf8ByteSize.toUInt8 ++ p.toUTF8) .empty)) with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error why => return .did ⟨1, h, why, ()⟩
  | _, .agreed _, (h, _) => do
    let some s := h.session | return .did ⟨1, h, ()⟩
    match ← tls (.tlsAgreed s) with
    | .ok name => match String.fromUTF8? name with
      | some name => return .did (if name.isEmpty then ⟨1, h, ()⟩ else ⟨0, h, name, ()⟩)
      | none => return .did ⟨1, h, ()⟩
    | .error _ => return .did ⟨1, h, ()⟩
  | _, .handshake _, (h, _) => do
    let some s := h.session | return .did ⟨3, h, .impossible, ()⟩
    if h.from_ < h.rest.size then
      match ← pushRest h with
      | .ok h => return .did ⟨2, h, ()⟩
      | .error why => return .did ⟨3, h, why, ()⟩
    else
    match ← tls (.tlsShake s) with
    | .error why => match ← tls (.tlsTake s) with
      | .error _ => return .did ⟨3, h, why, ()⟩
      -- Tells the other side what is wrong.
      | .ok out => match ← pushNew h.sent out with
        | .ok h => return .did ⟨3, h, why, ()⟩
        | .error _ => return .did ⟨3, h.sent, why, ()⟩
    | .ok done => match ← tls (.tlsTake s) with
      | .error why => return .did ⟨3, h, why, ()⟩
      | .ok out =>
        if out.isEmpty = false then
          match ← pushNew h.sent out with
          | .ok h => return .did ⟨2, h, ()⟩
          | .error why => return .did ⟨3, h.sent, why, ()⟩
        else if done = 1 then return .did ⟨0, h.sent, ()⟩
        else match ← pullSome h 65536 with
          | .error why => return .did ⟨3, h, why, ()⟩
          | .ok none => return .did ⟨1, h, ()⟩
          | .ok (some data) =>
            if data.isEmpty then return .did ⟨3, h, .reset, ()⟩ else
            match ← tls (.tlsGive s data) with
            -- There may be something to do before anything more comes.
            | .ok _ => return .did ⟨2, h, ()⟩
            | .error why => return .did ⟨3, h, why, ()⟩
  | _, .sendSecure _, (h, data, _) => do
    let some s := h.session | return .did ⟨2, h, .impossible, ()⟩
    match ← tls (.tlsWrite s data) with
    | .error why => return .did ⟨2, h, why, ()⟩
    | .ok _ => match ← tls (.tlsTake s) with
      | .error why => return .did ⟨2, h, why, ()⟩
      | .ok out => match ← pushNew h out with
        | .ok h => return .did (if h.from_ ≥ h.rest.size then ⟨0, h.sent, ()⟩ else ⟨1, h, ()⟩)
        | .error why => return .did ⟨2, h, why, ()⟩
  | _, .sendRestSecure _, (h, _) => do
    match ← pushRest h with
    | .ok h => return .did (if h.from_ ≥ h.rest.size then ⟨0, h.sent, ()⟩ else ⟨1, h, ()⟩)
    | .error why => return .did ⟨2, h, why, ()⟩
  | _, .endSecure _, (h, _) => do
    let some s := h.session | return .did ⟨0, h, ()⟩
    let _ ← tls (.tlsEnd s)
    match ← tls (.tlsTake s) with
    | .error _ => return .did ⟨0, h, ()⟩
    | .ok out => match ← pushNew h out with
      | .ok h => return .did ⟨0, h, ()⟩
      | .error _ => return .did ⟨0, h, ()⟩
  | _, .endSendingSecure _, (h, _) => do
    let some s := h.session | return .did ⟨1, h, .impossible, ()⟩
    let _ ← tls (.tlsEnd s)
    match ← tls (.tlsTake s) with
    | .error why => return .did ⟨1, h, why, ()⟩
    | .ok out => match ← pushNew h out with
      | .error why => return .did ⟨1, h, why, ()⟩
      | .ok h =>
        if h.from_ < h.rest.size then return .did ⟨1, h, .scarce, ()⟩ else
        match ← (Call.endSending h.sent.fd).ask with
        | .ok _ => return .did ⟨0, h.sent, ()⟩
        | .error e => return .did ⟨1, h.sent, .of e, ()⟩
  | _, .receiveSecure _, (h, most, _) | _, .receiveUnsentSecure _, (h, most, _) => do
    let some s := h.session | return .did ⟨4, h, .impossible, ()⟩
    match ← tls (.tlsRead s) with
    | .error why => return .did ⟨4, h, why, ()⟩
    | .ok none => return .did ⟨1, h, ()⟩
    | .ok (some data) =>
      if data.isEmpty = false then return .did ⟨0, h, data, ()⟩ else
      match ← pullSome h most with
      | .error why => return .did ⟨4, h, why, ()⟩
      | .ok none => return .did ⟨3, h, ()⟩
      | .ok (some came) =>
        if came.isEmpty then return .did ⟨2, h, ()⟩ else
        match ← tls (.tlsGive s came) with
        | .error why => return .did ⟨4, h, why, ()⟩
        | .ok _ => match ← tls (.tlsRead s) with
          | .error why => return .did ⟨4, h, why, ()⟩
          | .ok none => return .did ⟨1, h, ()⟩
          | .ok (some data) => return .did (if data.isEmpty then ⟨3, h, ()⟩ else ⟨0, h, data, ()⟩)
  | _, .wait direction _ _, (h, t, _) => do
    match ← watch h direction with
    | .ok _ => return .wait t.ms ⟨0, { h with known := true }, ()⟩ ⟨1, { h with known := true }, ()⟩
    -- EPERM: a file. It is always ready.
    | .error e => return .did (if e == 1 then ⟨0, h, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .waitReadOrTold _ _, (h, key, t, _) => do
    match ← watch h .readable with
    | .ok _ => return .listen t.ms key ⟨0, { h with known := true }, ()⟩ ⟨1, { h with known := true }, ()⟩ ⟨2, { h with known := true }, ()⟩
    | .error e => return .did ⟨3, h, .of e, ()⟩
  | _, .tell, (key, _) => return .tell key ⟨0, ()⟩
  | _, .waitTold, (key, t, _) => return .listen t.ms key ⟨1, ()⟩ ⟨0, ()⟩ ⟨1, ()⟩
  | _, .sleepUntil, (t, _) => return .wait t.ms ⟨0, ()⟩ ⟨0, ()⟩
  | _, .split, _ => return .split ⟨0, ()⟩ ⟨1, ()⟩
  | _, .after, (seconds, _) => do
    match ← Call.now.ask with
    | .ok now => return .did ⟨0, ⟨now + 1000 * seconds⟩, ()⟩
    | .error _ => return .did ⟨0, ⟨0⟩, ()⟩
  | _, .afterMilliseconds, (ms, _) => do
    match ← Call.now.ask with
    | .ok now => return .did ⟨0, ⟨now + ms⟩, ()⟩
    | .error _ => return .did ⟨0, ⟨0⟩, ()⟩
  | _, .now, _ => do
    match ← Call.now.ask with
    | .ok now => return .did ⟨0, ⟨now⟩, ()⟩
    | .error _ => return .did ⟨0, ⟨0⟩, ()⟩
  | _, .elapsed, (t, _) => do
    match ← Call.now.ask with
    | .ok now => return .did ⟨0, now - t.ms, ()⟩
    | .error _ => return .did ⟨0, 0, ()⟩
  | _, .isOver, (t, _) => do
    match ← Call.now.ask with
    | .ok now => return .did (if t.ms ≤ now then ⟨0, ()⟩ else ⟨1, ()⟩)
    | .error _ => return .did ⟨1, ()⟩
  | _, .openFile reach, (path, _) => do
    let path := reach.name path
    if path.size ≥ nameMost then return .did ⟨1, ()⟩ else
    match ← (Call.openFile (path.push 0) reach).ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did (if nameErrors.contains e then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .fileSize, (h, _) => do
    match ← (Call.stat h.fd).ask with
    | .ok (type, size) => return .did (if type == 0x8000 then ⟨0, h, size, ()⟩ else ⟨1, h, ()⟩)
    | .error e => return .did ⟨2, h, .of e, ()⟩
  | _, .readFile, (h, left, _) => do
    if left == 0 then return .did ⟨1, h, ()⟩ else
    match ← (Call.read h.fd (piece left)).ask with
    | .ok data => return .did (if data.isEmpty then ⟨2, h, ()⟩ else ⟨0, h, data, left - data.size, ()⟩)
    | .error e => return .did ⟨3, h, .of e, ()⟩
  | _, .close, (h, _) => do let _ ← (Call.close h.fd).ask; return .did ⟨0, ()⟩
  | _, .loadFile, (name, _) => do
    match ← readAll name.1.toUTF8 with
    | .ok data => return .did ⟨0, data, ()⟩
    | .error e => return .did (if e == 2 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)  -- ENOENT
  | _, .saveFile, (name, data, _) => do
    match ← replaceFile name.1 data false with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .saveToDisk, (name, data, _) => do
    match ← replaceFile name.1 data true with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .clock, _ => do
    match ← Call.clock.ask with
    | .ok milliseconds => return .did ⟨0, milliseconds / 1000, ()⟩
    | .error _ => return .did ⟨0, 0, ()⟩
  | _, .clockMilliseconds, _ => do
    match ← Call.clock.ask with
    | .ok milliseconds => return .did ⟨0, milliseconds, ()⟩
    | .error _ => return .did ⟨0, 0, ()⟩
  | _, .moment, _ => do
    let now ← Call.now.ask
    let clock ← Call.clock.ask
    return .did ⟨0, ⟨now.toOption.getD 0⟩, clock.toOption.getD 0, ()⟩
  | _, .print, (text, _) => do let _ ← (Call.print text.toUTF8).ask; return .did ⟨0, ()⟩
  | _, .write, (text, _) => do
    match ← outputRest text.toUTF8 text.utf8ByteSize 0 with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .writeData, (data, _) => do
    match ← outputRest data data.size 0 with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .openInput, _ => do
    match ← Call.openInput.ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .receiveInput, (h, most, _) => do
    match ← (Call.recv .pipe h.fd (piece most)).ask with
    | .ok data => return .did (if data.isEmpty then ⟨1, h, ()⟩ else ⟨0, h, data, ()⟩)
    | .error e => return .did (if passing e then ⟨2, h, ()⟩ else ⟨3, h, .of e, ()⟩)
  | _, .sendOutput, (h, data, _) => do
    match ← (Call.send .pipe h.fd data 0 true).ask with
    | .ok n => return .did (if n.toNat ≥ data.size then ⟨0, h, ()⟩ else ⟨1, { h with rest := data, from_ := n.toNat }, ()⟩)
    | .error e => return .did (if passing e then ⟨1, { h with rest := data, from_ := 0 }, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .sendRestOutput, (h, _) => do
    match ← (Call.send .pipe h.fd h.rest h.from_ false).ask with
    | .ok n => return .did (if h.from_ + n.toNat ≥ h.rest.size then ⟨0, { h with rest := .empty, from_ := 0 }, ()⟩
        else ⟨1, { h with from_ := h.from_ + n.toNat }, ()⟩)
    | .error e => return .did (if passing e then ⟨1, h, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .arguments, _ => do
    match ← Call.arguments.ask with
    | .ok l => return .did ⟨0, l, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .environment, (name, _) => do
    match ← (Call.environment name).ask with
    | .ok (some s) => return .did ⟨0, s, ()⟩
    | .ok none | .error _ => return .did ⟨1, ()⟩
  | _, .nameSettings, _ => do
    let settings ← readAll "/etc/resolv.conf".toUTF8 .anywhere
    let hosts ← readAll "/etc/hosts".toUTF8 .anywhere
    return .did ⟨0, settings.toOption.getD .empty, hosts.toOption.getD .empty, ()⟩
  | _, .random, (size, _) => do
    if size ≤ 256 then
      match ← (Call.random (.ofNat size)).ask with
      | .ok data => return .did ⟨0, data, ()⟩
      | .error e => return .did ⟨1, .of e, ()⟩
    else return .did ⟨1, .impossible, ()⟩
  | _, .openSignals, _ => do
    match ← Call.signals.ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .nextSignal, (h, _) => do
    match ← (Call.recv .pipe h.fd 1).ask with
    | .ok data => return .did (match data.data.toList.head? with
      | some 1 => ⟨1, h, ()⟩ | some _ => ⟨0, h, ()⟩
      -- Somebody else in the program has opened signals after us.
      | none => ⟨3, h, .impossible, ()⟩)
    | .error e => return .did (if passing e then ⟨2, h, ()⟩ else ⟨3, h, .of e, ()⟩)
  | _, .listDirectory reach, (path, _) => do
    let path := reach.name path
    match ← listDir (if path.isEmpty then ".".toUTF8 else path) reach with
    | .ok l => return .did ⟨0, l, ()⟩
    | .error e => return .did (if nameErrors.contains e then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .fileInfo reach, (path, _) => do
    let path := reach.name path
    match ← info path reach with
    | .ok i => return .did (if i.type == 0x8000 then ⟨0, i.size, i.changed, i.mode.toNat, ()⟩ else if i.type == 0x4000 then ⟨1, i.changed, ()⟩ else ⟨2, ()⟩)
    | .error e => return .did (if nameErrors.contains e then ⟨3, ()⟩ else ⟨4, .of e, ()⟩)
  | _, .makeDirectory reach, (path, _) => do
    let path := reach.name path
    match ← makeDir path reach with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did (if e == 17 then ⟨1, ()⟩ else if e == 2 then ⟨2, ()⟩ else ⟨3, .of e, ()⟩)
  | _, .removeFile reach, (path, _) => do
    let path := reach.name path
    match ← remove path false reach with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did (if e == 2 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .removeDirectory reach, (path, _) => do
    let path := reach.name path
    match ← remove path true reach with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did (if e == 39 then ⟨1, ()⟩ else if e == 2 then ⟨2, ()⟩ else ⟨3, .of e, ()⟩)
  | _, .moveFile reach, (path, new, _) => do
    match ← move (reach.name path) (reach.name new) false reach with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did (if e == 17 then ⟨1, ()⟩ else if e == 2 then ⟨2, ()⟩ else ⟨3, .of e, ()⟩)
  | _, .moveOver reach, (path, new, _) => do
    match ← move (reach.name path) (reach.name new) true reach with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did (if e == 2 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .openDataAt, (path, _) => do
    match ← (Call.openData (path.bytes.push 0) .anywhere).ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .setMode, (h, mode, _) => do
    match ← (Call.setMode h.fd (.ofNat mode)).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .loadAt, (path, _) => do
    match ← readAll path.bytes .anywhere with
    | .ok data => return .did ⟨0, data, ()⟩
    | .error e => return .did (if e == 2 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .saveAt disk, (path, data, _) => do
    match ← replaceAt path.bytes data disk .anywhere with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .openData, (name, _) => do
    match ← (Call.openData (name.1.toUTF8.push 0)).ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .lock, (h, _) => do
    match ← (Call.lock h.fd).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did (if e == EAGAIN then ⟨1, h, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .dataSize, (h, _) => do
    match ← (Call.stat h.fd).ask with
    | .ok (_, size) => return .did ⟨0, h, size, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .readAt, (h, place, most, _) => do
    match ← readAtRest h.fd (readMost + 1) place (min most readMost) .empty with
    | .ok all => return .did ⟨0, h, all, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .writeAt, (h, place, bytes, _) => do
    match ← writeAtRest h.fd bytes place bytes.size 0 with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .resize, (h, size, _) => do
    match ← (Call.resize h.fd (.ofNat size)).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .dataToDisk, (h, _) => do
    match ← (Call.sync h.fd).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .findProgram, (outside, name, _) => do
    if name.contains '/' then return .did (match Place.of outside name.toUTF8 with | some p => ⟨0, p, ()⟩ | none => ⟨1, ()⟩) else
    let path ← (Call.environment "PATH").ask
    match ← firstRunnable Place.bytes (Place.programs outside (path.toOption.getD none) name) with
    | some p => return .did ⟨0, p, ()⟩
    | none => return .did ⟨1, ()⟩
  | _, .start, (program, arguments, _) => do
    -- For Linux a text ends at the first zero byte.
    if arguments.any (·.contains '\x00') then return .did ⟨2, .impossible, ()⟩ else
    match ← startChild program.bytes (arguments.map (·.toUTF8)) with
    | .ok s => return .did ⟨0, { fd := s.child }, { fd := s.input }, { fd := s.output }, ()⟩
    | .error e => return .did (if e == 2 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .startWith, (program, arguments, variables, _) => do
    if arguments.any (·.contains '\x00') || variables.any (fun v => v.contains '\x00' || !v.contains '=' || v.startsWith "=") then return .did ⟨2, .impossible, ()⟩ else
    match ← startWith program.bytes (arguments.map (·.toUTF8)) (variables.map (·.toUTF8)) with
    | .ok (s, errors) => return .did ⟨0, { fd := s.child }, { fd := s.input }, { fd := s.output }, { fd := errors }, ()⟩
    | .error e => return .did (if e == 2 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .childEnded, (h, _) => do
    match ← (Call.outcome h.fd).ask with
    | .ok none => return .did ⟨1, h, ()⟩
    | .ok (some n) => do let _ ← (Call.close h.fd).ask; return .did ⟨0, n, ()⟩
    | .error e => do let _ ← (Call.close h.fd).ask; return .did ⟨2, .of e, ()⟩
  | _, .stopChild, (h, _) => do let _ ← (Call.signal h.fd 15).ask; return .did ⟨0, h, ()⟩
  | _, .killChild, (h, _) => do let _ ← (Call.signal h.fd 9).ask; return .did ⟨0, h, ()⟩
  | _, .noDelay, (h, _) => do
    match ← (Call.setOption h.fd .noDelay).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .keepAlive, (h, seconds, _) => do
    match ← keepAlive h.fd seconds with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .peerAddress, (h, _) | _, .peerAddressSecure _, (h, _) => do
    match ← (Call.peerAddress h.fd).ask with
    | .ok (ip, port) => return .did ⟨0, h, ⟨ip, port⟩, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .peerUser, (h, _) => do
    match ← (Call.peerUser h.fd).ask with
    -- With TCP Linux does not know it, and says -1.
    | .ok user => return .did (if user == 0xffffffff then ⟨1, h, .impossible, ()⟩ else ⟨0, h, user.toNat, ()⟩)
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .listenLocal, (name, _) => do
    match ← listenLocal name.1.toUTF8 1024 with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did (if e == 98 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .connectLocal, (path, _) => do
    match ← connectLocal path.bytes with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .connectOwn, (name, _) => do
    match ← connectLocal name.1.toUTF8 with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .removeOwnFile, (name, _) => do
    match ← remove name.1.toUTF8 false with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did (if e == 2 then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .bindTo share, (a, _) => do
    match ← bindTo a.ip a.port sendBuffer share with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .udpAt, (a, _) => do
    match ← udpAt a.ip a.port with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .openUdp, _ => do
    match ← (Call.udp false).ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .bindUdp all, (h, port, _) => do
    if port ≥ 65536 then return .did ⟨1, h, .impossible, ()⟩ else
    match ← (Call.bindUdp h.fd (.four (if all then 0 else 0x7f000001)) (.ofNat port)).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .sendTo, (h, a, data, _) => do
    match ← (Call.sendTo h.fd a.ip a.port data).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did (if passing e then ⟨1, h, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .receiveFrom, (h, _) => do
    match ← (Call.receiveFrom h.fd 65536).ask with
    | .ok (data, ip, port) => return .did ⟨0, h, data, ⟨ip, port⟩, ()⟩
    | .error e => return .did (if passing e then ⟨1, h, ()⟩ else ⟨2, h, .of e, ()⟩)
  | _, .openTerminal, _ => do
    match ← Call.openTerminal.ask with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .windowSize, (h, _) | _, .screenSize, (h, _) => do
    match ← (Call.windowSize h.fd).ask with
    | .ok (lines, columns) => return .did ⟨0, h, lines.toNat, columns.toNat, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .rawOn, (h, _) => do
    match ← (Call.rawOn h.fd).ask with
    | .ok _ => return .did ⟨0, h, ()⟩
    | .error e => return .did ⟨1, h, .of e, ()⟩
  | _, .rawOff, (h, _) => do let _ ← (Call.rawOff h.fd).ask; return .did ⟨0, h, ()⟩
  | _, .receiveKeys, (h, most, _) => do
    match ← (Call.recv .terminal h.fd (piece most)).ask with
    | .ok data => return .did (if data.isEmpty then ⟨1, h, ()⟩ else ⟨0, h, data, ()⟩)
    | .error e => return .did (if passing e then ⟨2, h, ()⟩ else ⟨3, h, .of e, ()⟩)
  | _, .watchDirectory reach, (path, _) => do
    let path := reach.name path
    match ← watchDirectory (if path.isEmpty then ".".toUTF8 else path) reach with
    | .ok fd => return .did ⟨0, { fd }, ()⟩
    | .error e => return .did (if nameErrors.contains e then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .nextNotices, (h, _) => do
    match ← (Call.recv .pipe h.fd 65536).ask with
    | .ok data => return .did (let (names, lost) := noticesIn data; if lost then ⟨1, h, ()⟩ else ⟨0, h, names, ()⟩)
    | .error e => return .did (if passing e then ⟨2, h, ()⟩ else ⟨3, h, .of e, ()⟩)
  | _, .confine, _ => do
    match ← Call.confine.ask with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .harden, _ => do
    match ← (Call.setProcess .noNewPrivileges).ask, ← (Call.setProcess .notDumpable).ask with
    | .ok _, .ok _ => return .did ⟨0, ()⟩
    | .error e, _ | .ok _, .error e => return .did ⟨1, .of e, ()⟩
  | _, .nameProcess, (name, _) => do let _ ← (Call.setProcess (.name (name.toUTF8.push 0))).ask; return .did ⟨0, ()⟩
  | _, .limit what, (most, _) => do
    match ← (Call.setLimit what (.ofNat (min most 0x7fffffffffffffff))).ask with
    | .ok _ => return .did ⟨0, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .systemInfo, _ => do
    match ← Call.system.ask with
    | .ok s => return .did ⟨0, s.memory, s.free, s.load, s.running, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .usage, _ => do
    match ← Call.usage.ask with
    | .ok (ms, memory) => return .did ⟨0, ms, memory, ()⟩
    | .error e => return .did ⟨1, .of e, ()⟩
  | _, .usageNow, _ => do
    match ← readAll "/proc/self/statm".toUTF8 .anywhere with
    | .error e => return .did ⟨1, .of e, ()⟩
    | .ok data =>
      -- Since 6.2 the size of this directory is how many are open. One of them is only there to ask this.
      match ← info "/proc/self/fd".toUTF8 .anywhere with
      | .error e => return .did ⟨1, .of e, ()⟩
      | .ok i => match pagesOf data with
        | some (asked, used) => return .did ⟨0, used * 4096, asked * 4096, i.size - 1, ()⟩
        | none => return .did ⟨1, .impossible, ()⟩
  | _, .diskSpace reach, (path, _) => do
    let path := reach.name path
    match ← spaceAt (if path.isEmpty then ".".toUTF8 else path) reach with
    | .ok (free, all) => return .did ⟨0, free, all, ()⟩
    | .error e => return .did (if nameErrors.contains e then ⟨1, ()⟩ else ⟨2, .of e, ()⟩)
  | _, .finish, _ => return .finish
  | _, .exit, (status, _) => return .exit (.ofNat (min status 255))
where
  /-- Once, until it is ready. -/
  watch (h : Handle) (direction : Direction) : Talk (Except UInt32 UInt32) :=
    (Call.epollCtl epoll (if h.known then .change else .add) h.fd
      (0x40000000 ||| match direction with | .readable => 1 | .writable => 4 | .either => 5) (.ofNat id)).ask

/-! ## What the types say about the kernel -/

/-- **What each kind of thing promises about its descriptor.** -/
def Thing.holds : Thing → Open → Bool
  | .socket, o => o.phase == .fresh && !o.six
  | .bound, o => o.phase == .bound
  | .listener, o => o.phase == .listening && o.nonblocking
  | .connecting, o => o.phase == .connecting && o.nonblocking && o.pending.isEmpty
  | .connection, o => o.phase == .connected && o.nonblocking && o.pending.isEmpty
  | .receiving, o => o.phase == .receiving && o.nonblocking
  | .unsent, o => o.phase == .connected && o.nonblocking
  | .securing _, o => o.phase == .connected && o.nonblocking
  | .secure _, o => o.phase == .connected && o.nonblocking && o.pending.isEmpty
  | .unsentSecure _, o => o.phase == .connected && o.nonblocking
  | .file, o => o.phase == .file
  | .data, o => o.phase == .data
  | .input, o => o.phase == .pipeIn && o.nonblocking
  | .output, o => o.phase == .pipeOut && o.nonblocking && o.pending.isEmpty
  | .unsentOutput, o => o.phase == .pipeOut && o.nonblocking
  | .signals, o => o.phase == .signals && o.nonblocking
  | .child, o => o.phase == .child
  | .udp, o => o.phase == .udp && o.nonblocking
  | .inbox _, o => o.phase == .inbox && o.nonblocking
  | .terminal, o => o.phase == .terminal && o.nonblocking
  | .screen, o => o.phase == .rawTerminal && o.nonblocking
  | .notices, o => o.phase == .notices && o.nonblocking
  | .handle, o => o.phase != .epoll && o.phase.closable

theorem Thing.closable_of {t : Thing} (c : t.closable = true) {o : Open} (h : t.holds o = true) : Thing.handle.holds o = true := by
  cases t <;> simp_all [Thing.holds, Thing.closable, Phase.closable]
theorem Thing.watchable_of {t : Thing} (c : t.waits = true) {o : Open} (h : t.holds o = true) : o.phase.watchable = true := by
  cases t <;> simp_all [Thing.holds, Thing.waits, Phase.watchable, Phase.isSocket]

/-- `bases` are what the states of libraries are made of. -/
def Res.true (bases : List Res) : Res → Open → Bool
  | .base t, o => t.holds o
  | .own i _, o => match bases[i]? with
    | some (.base t) => t.holds o
    | _ => false

/-- The descriptor is open, in the state of its type, and we know whether epoll knows it and what is still to
be sent. -/
def Holds (bases : List Res) (k : Kernel) (r : Res) (h : Handle) : Prop :=
  ∃ o, k h.fd = some o ∧ r.true bases o = true ∧ o.watched = h.known ∧ o.pending = h.rest.extract h.from_ h.rest.size

/-- Something is true of all that is open in an environment. -/
def Env.all (φ : Res → Handle → Prop) : {Γ : Ctx} → Env T Γ → Prop
  | [], _ => True
  | (_, .val _) :: _, (_, rest) => all φ rest
  | (_, .res r) :: _, (a, rest) => φ r (r.thing a) ∧ all φ rest
  | (_, .later _) :: _, (_, rest) | (_, .duty _ _) :: _, (_, rest) => all φ rest

def Env.fds {Γ : Ctx} (e : Env T Γ) : List UInt32 := e.handles.map (·.fd)

/-- What happened to the kernel between owning `old` and owning `new`: **what is not there any more is
closed, what is new was not open before, and all else is as it was.** -/
structure Changed (k : Kernel) (old : List UInt32) (k' : Kernel) (new : List UInt32) : Prop where
  once : new.Nodup
  closed : ∀ fd ∈ old, fd ∉ new → k' fd = none
  opened : ∀ fd ∈ new, fd ∈ old ∨ k fd = none
  others : ∀ fd, fd ∉ old → fd ∉ new → k' fd = k fd

def Did.good {s : Sig} (bases : List Res) (k : Kernel) (old : List UInt32) (k' : Kernel) (d : Did T s) : Prop :=
  d.env.all (Holds bases k') ∧ Changed k old k' d.env.fds

/-- `busy`: a port is served already. -/
def Step.good {s : Sig} (a : Act s) (bases : List Res) (busy : Bool) (k : Kernel) (old : List UInt32) (k' : Kernel) : Step T s → Prop
  | .did d => d.good bases k old k'
  | .wait _ ready timeout => ready.good bases k old k' ∧ timeout.good bases k old k'
  | .listen _ _ ready told timeout => ready.good bases k old k' ∧ told.good bases k old k' ∧ timeout.good bases k old k'
  | .tell _ d => d.good bases k old k'
  | .count d => ∀ n, (d n).good bases k old k'
  | .serve listener _ _ connection err => (a.forks = true ∧ a.wholeTask = true) ∧ busy = false ∧ listener.known = true ∧ (∀ why, (err why).good bases k old k' ∧ (err why).env.fds = [listener.fd]) ∧
      Holds bases k' .listener listener ∧
      ∀ c, (connection c).env.fds = [c.fd] ∧ ∀ φ : Res → Handle → Prop, φ .connection c → (connection c).env.all φ
  | .split here new => (a.forks = true ∧ a.wholeTask = true) ∧ old = [] ∧ k' = k ∧ (here.env.fds = [] ∧ here.env.all (Holds bases k)) ∧
      new.env.fds = [] ∧ new.env.all (Holds bases k)
  | .finish => (s.outs.isEmpty = true ∧ a.wholeTask = true) ∧ old = [] ∧ k' = k
  | .exit _ => True

/-! ## The proof -/
set_option linter.unusedSimpArgs false
section
variable {bases : List Res} {k : Kernel}

theorem nothing : ByteArray.empty = ByteArray.empty.extract 0 ByteArray.empty.size := by simp
theorem all_sent {b : ByteArray} {i : Nat} (h : b.size ≤ i) : b.extract i b.size = .empty := by
  rw [ByteArray.extract_eq_empty_iff]; omega
theorem isEmpty_iff {b : ByteArray} : b.isEmpty = true ↔ b = .empty := by
  simp [ByteArray.isEmpty, ByteArray.size_eq_zero_iff]

theorem Changed.same (k : Kernel) {fds : List UInt32} (h : fds.Nodup) : Changed k fds k fds :=
  ⟨h, fun _ a b => absurd a b, fun _ a => .inl a, fun _ _ _ => rfl⟩
/-- One descriptor has changed its state. -/
theorem Changed.one (k : Kernel) (fd : UInt32) (o : Option Open) : Changed k [fd] (k.set fd o) [fd] :=
  ⟨by simp, by simp, by simp, fun x a _ => Kernel.set_other k o (by simpa using a)⟩

/-- A step after which the same descriptor is there, perhaps in another state. -/
theorem good_one {s : Sig} {d : Did T s} {k' : Kernel} {fd : UInt32} (o : Option Open) (e : k' = k.set fd o)
    (fds : d.env.fds = [fd]) (all : d.env.all (Holds bases k')) : d.good bases k [fd] k' := by
  subst e; exact ⟨all, fds ▸ Changed.one k fd o⟩
theorem good_same {s : Sig} {d : Did T s} {old : List UInt32} (once : old.Nodup)
    (fds : d.env.fds = old) (all : d.env.all (Holds bases k)) : d.good bases k old k := by
  subst fds; exact ⟨all, Changed.same k once⟩
theorem good_new {s : Sig} {d : Did T s} {fd : UInt32} (o : Option Open) (free : k fd = none)
    (fds : d.env.fds = [fd]) (all : d.env.all (Holds bases (k.set fd o))) : d.good bases k [] (k.set fd o) :=
  ⟨all, by rw [fds]; exact ⟨by simp, by simp, by simp [free], fun x _ a => Kernel.set_other k o (by simpa using a)⟩⟩
theorem good_gone {s : Sig} {d : Did T s} {fd : UInt32} (fds : d.env.fds = []) (all : d.env.all (Holds bases (k.set fd none))) :
    d.good bases k [fd] (k.set fd none) :=
  ⟨all, by rw [fds]; exact ⟨by simp, by simp [Kernel.set], by simp, fun x a _ => Kernel.set_other k _ (by simpa using a)⟩⟩

theorem watchable {epoll fd events : UInt32} {id : UInt64} {o o' : Open} {known : Bool} (eo : k epoll = some o)
    (ep : o.phase = .epoll) (ho : k fd = some o') (w : o'.watched = known) (sock : o'.phase.watchable = true) :
    may k (.epollCtl epoll (if known then .change else .add) fd events id) = true := by
  cases known <;> simp [may.eq_def, Kernel.is, eo, ep, ho, sock, w]

theorem watches (known : Bool) : ((if known then Watch.change else .add) != .remove) = true := by cases known <;> rfl

theorem tr_watched {t : Thing} {o : Open} (h : t.holds o = true) : t.holds { o with watched := true } = true := by
  cases t <;> exact h

/-! ### TLS: OpenSSL touches nothing that is open, and its bytes go the way of all others -/

theorem tls_safe {α : Type} {c : Call α} (m : may k c = true) (same : ∀ a k', after k c a = some k' → k' = k)
    (still : ∀ e, failed k c e = k) : (tls c).safe k fun _ k' => k' = k :=
  ⟨m, fun a k' h => same a k' h, fun e => still e⟩

/-- The descriptor of `h` is the only one that has changed, and what we know of it now. -/
def Pushed (bases : List Res) (k : Kernel) (h : Handle) (r : Except Reason Handle) (k' : Kernel) : Prop :=
  ∃ o', k' = k.set h.fd (some o') ∧ match r with
    | .ok h' => h'.fd = h.fd ∧ Holds bases k' .unsent h'
    | .error _ => Holds bases k' .handle h

theorem pushNew_safe {h : Handle} (all : Holds bases k (.base .connection) h) (data : ByteArray) :
    (pushNew h data).safe k (Pushed bases k h) := by
  obtain ⟨o', ho, tr, w⟩ := all
  have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
  simp only [pushNew, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.sends, Kernel.is, ho, Option.any_some, st, beq_self_eq_true, ite_true, Bool.and_self, after.eq_def, failed, true_and]
  refine ⟨fun n _ x => ?_, fun e => ?_⟩
  · split at x <;> cases x
    rw [change_at ho, Nat.zero_add]
    exact ⟨_, rfl, rfl, _, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w.1, rfl⟩
  · split
    · rw [change_at ho]; exact ⟨_, rfl, rfl, _, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w.1, rfl⟩
    · rw [change_at ho]; exact ⟨_, rfl, _, Kernel.set_same .., rfl, w⟩

theorem pushRest_safe {h : Handle} (all : Holds bases k (.base .unsent) h) : (pushRest h).safe k (Pushed bases k h) := by
  obtain ⟨o', ho, tr, w⟩ := all
  have st : o'.phase = .connected ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
  simp only [pushRest, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.sends, Kernel.is, ho, Option.any_some, st, w.2, beq_self_eq_true, decide_true, Bool.false_eq_true, ite_false, Bool.and_self, after.eq_def, failed, true_and]
  refine ⟨fun n _ x => ?_, fun e => ?_⟩
  · split at x <;> cases x
    rw [change_at ho]
    exact ⟨_, rfl, rfl, _, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w.1, rfl⟩
  · split
    · rw [change_at ho]; exact ⟨_, rfl, rfl, _, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w.1, rfl⟩
    · rw [change_at ho]; exact ⟨_, rfl, _, Kernel.set_same .., rfl, w⟩

theorem pullSome_safe {h : Handle} (all : Holds bases k (.base .unsent) h) (most : Nat) :
    (pullSome h most).safe k fun r k' => match r with
      | .ok _ => k' = k
      | .error _ => ∃ o', k' = k.set h.fd (some o') ∧ Holds bases k' .handle h := by
  obtain ⟨o', ho, tr, w⟩ := all
  have st : o'.phase = .connected ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
  simp only [pullSome, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, beq_self_eq_true, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
  refine ⟨fun data _ x => ?_, fun e => ?_⟩
  · split at x <;> cases x; rfl
  · split
    · rfl
    · rw [change_at ho]; exact ⟨_, rfl, _, Kernel.set_same .., rfl, w⟩

/-- When nothing is left to be sent, this is a connection like any other. -/
theorem Holds.sent {h : Handle} (all : Holds bases k (.base .unsent) h) (full : h.rest.size ≤ h.from_) :
    Holds bases k (.base .connection) h.sent := by
  obtain ⟨o', ho, tr, w⟩ := all
  have st : o'.phase = .connected ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
  have none_ : o'.pending = .empty := by rw [w.2, all_sent full]
  exact ⟨o', ho, by simp [Res.true, Thing.holds, st, none_, ByteArray.isEmpty], w.1, by rw [none_]; exact nothing⟩
theorem Holds.unsent {h : Handle} (all : Holds bases k (.base .connection) h) : Holds bases k (.base .unsent) h := by
  obtain ⟨o', ho, tr, w⟩ := all
  exact ⟨o', ho, by simp only [Res.true, Thing.holds, Bool.and_eq_true] at tr ⊢; exact tr.1, w⟩
theorem Holds.closable {h : Handle} (all : Holds bases k (.base .unsent) h) : Holds bases k .handle h := by
  obtain ⟨o', ho, tr, w⟩ := all
  exact ⟨o', ho, Thing.closable_of (t := .unsent) rfl tr, w⟩

/- `.eq_def` in the proofs: with only the name, Lean makes a function of all the cases for the proof, and
compiles it (40 seconds of C). `tests/all.sh` looks for such functions. -/
theorem perform_safe {epoll : UInt32} {o : Open} (eo : k epoll = some o) (ep : o.phase = .epoll) (id : Nat) (busy : Bool)
    {s : Sig} (a : Act s) (e : Env T s.needs) (all : e.all (Holds bases k)) (once : e.fds.Nodup) :
    (perform epoll id busy a e).safe k fun st k' => st.good a bases busy k e.fds k' := by
  cases a
  case loadFile | loadAt =>
    obtain ⟨name, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (readAll_safe _ _) fun r k' h => ?_
    subst h
    cases r
    · simp only; split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case clock | clockMilliseconds | print =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    exact ⟨fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case moment =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    refine ⟨fun _ _ h => ?_, fun _ => ?_⟩
    · cases h; exact ⟨fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
    · exact ⟨fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case saveAt =>
    obtain ⟨name, data, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (replaceAt_safe _ _ _ _) fun r k' h => ?_
    subst h
    cases r <;> exact good_same once rfl trivial
  case saveFile | saveToDisk =>
    obtain ⟨name, data, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (replaceFile_safe _ _ _) fun r k' h => ?_
    subst h
    cases r <;> exact good_same once rfl trivial
  case finish => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  case exit => trivial
  case socket =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    refine ⟨fun fd k' h => ?_, fun _ => good_same once rfl trivial⟩
    obtain ⟨free, rfl⟩ := give_some h
    exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case after | afterMilliseconds | now | elapsed =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    exact ⟨fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case isOver =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    exact ⟨fun _ _ h => by cases h; split <;> exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case openFile =>
    simp only [perform.eq_def]
    split
    · exact good_same once rfl trivial
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, isName_push, true_and]
    refine ⟨fun fd k' h => ?_, fun e => ?_⟩
    · obtain ⟨free, rfl⟩ := give_some h
      exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
    · split <;> exact good_same once rfl trivial
  case connect =>
    obtain ⟨a, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, true_and]
    refine ⟨fun fd k' h => ?_, fun _ => good_same once rfl trivial⟩
    obtain ⟨free, rfl⟩ := give_some h
    have at_ := Kernel.set_same k fd (some { phase := .fresh, nonblocking := true, six := a.ip.isSix })
    have good : (Did.mk (0 : Fin 2) (({ fd } : Handle), ()) : Did T ⟨[("address", .val .address)],
        [("started", [("conn", .res .connecting)]), ("err", [])]⟩).good bases k [] (k.set fd (some { phase := .connecting, nonblocking := true, six := a.ip.isSix })) :=
      good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
    simp only [Kernel.is, at_, Option.any_some, beq_self_eq_true, Bool.and_self, true_and, change_at at_, set_twice]
    refine ⟨fun _ _ h => by cases h; exact good, fun e => ?_⟩
    simp only [failed, change_at at_, set_twice]
    split
    · exact good
    · next h => 
      simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, Phase.closable, at_, after.eq_def, failed, set_set k fd free, Option.any_some]
      exact ⟨rfl, fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case reuse =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    have sock : o'.phase.isSocket = true := by simp [Res.true, Thing.holds] at tr; simp [tr, Phase.isSocket]
    simp only [Res.thing] at ho
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, sock, after.eq_def, failed, true_and]
    refine ⟨fun _ _ x => ?_, fun _ => ?_⟩ <;> (try cases x) <;> (try simp only [ho, Option.any_some, sock, true_and]) <;>
      (try refine ⟨fun _ _ x => ?_, fun _ => ?_⟩ <;> (try cases x)) <;>
      exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case bind all_ =>
    obtain ⟨h, port, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have fresh : o'.phase = .fresh ∧ o'.six = false := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def]; split
    · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, fresh, Ip.isSix, beq_self_eq_true, Bool.and_self, after.eq_def, failed, true_and, change_at ho]
    exact ⟨fun _ _ x => by cases x; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩,
      fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case listen =>
    obtain ⟨h, queue, _⟩ := e; obtain ⟨⟨⟨p, n, x, q, six⟩, ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have bound : p = .bound := by simpa [Res.true, Thing.holds] using tr
    subst bound
    have now := Kernel.set_same k h.fd (some { phase := .bound, nonblocking := true, watched := x, pending := q, six })
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, Phase.isSocket, Bool.true_or, after.eq_def, failed, true_and, change_at ho]
    refine ⟨fun _ _ x => ?_, fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
    cases x
    simp only [now, Option.any_some, beq_self_eq_true, true_and, change_at now, set_twice]
    exact ⟨fun _ _ x => by cases x; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩,
      fun _ => good_one _ rfl rfl ⟨⟨_, now, rfl, w⟩, trivial⟩⟩
  case accept =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, after.eq_def, failed]
    refine ⟨tr, fun fd _ x => ?_, fun e => ?_⟩
    · obtain ⟨free, rfl⟩ := give_some x
      have ne : h.fd ≠ fd := by rintro rfl; rw [ho] at free; cases free
      refine ⟨⟨⟨_, (Kernel.set_other k _ ne).trans ho, tr, w⟩, ⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩, ?_⟩
      show Changed k [h.fd] _ [h.fd, fd]
      exact ⟨by simp [ne], by simp, by simp [free], fun x _ a => Kernel.set_other k _ (by simp at a; exact a.2)⟩
    · split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case serving => exact fun _ => good_same once rfl trivial
  case serve | serveOrTold =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho w
    simp only [perform.eq_def]; split
    · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    next free =>
    simp only [Talk.safe_bind', Call.safe_ask, after.eq_def, failed, change_at ho, watches]
    refine ⟨watchable eo ep ho w.1 (by simp [Res.true, Thing.holds] at tr; simp [tr, Phase.watchable, Phase.isSocket]), fun _ _ x => ?_,
      fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
    cases x
    exact ⟨⟨rfl, rfl⟩, by simpa using free, rfl, fun why => by cases why <;> exact ⟨good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., tr, rfl, w.2⟩, trivial⟩, rfl⟩, ⟨_, Kernel.set_same .., tr, rfl, w.2⟩,
      fun c => ⟨rfl, fun _ h => ⟨h, trivial⟩⟩⟩
  case connected =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .connecting ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    have given_up (why : Reason) := good_same (T := T) (s := ⟨[("conn", .res .connecting)],
        [("ok", [("conn", .res .connection)]), ("err", [("conn", .res .handle), ("why", .val .reason)])]⟩) (d := ⟨(1 : Fin 2), h, why, ()⟩)
      (bases := bases) (k := k) (old := [h.fd]) (by simp) rfl ⟨⟨_, ho, by simp [Res.true, Thing.holds, Phase.closable, st], w⟩, trivial⟩
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, st, beq_self_eq_true, Bool.true_or, after.eq_def, failed, true_and, change_at ho, Phase.isSocket]
    exact ⟨fun _ _ x => by cases x; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w⟩, trivial⟩,
      fun _ => ⟨fun _ _ x => by cases x; exact given_up _, fun _ => given_up _⟩⟩
  case endSending =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, st, beq_self_eq_true, Bool.and_self, after.eq_def, failed, true_and, change_at ho]
    exact ⟨fun _ _ x => by cases x; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w⟩, trivial⟩,
      fun _ => good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩⟩
  case receive =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun data _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    · split
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case receiveLast =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .receiving ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun data _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    · split
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case receiveUnsent =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .connected ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun data _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    · split
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case send =>
    obtain ⟨h, data, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.sends, Kernel.is, ho, Option.any_some, st, beq_self_eq_true, ite_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun n _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      rw [change_at ho, Nat.zero_add]
      split
      · next full => 
        rw [all_sent full]
        exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st, ByteArray.isEmpty], w.1, by rw [← w.2]; exact (isEmpty_iff.1 st.2).symm⟩, trivial⟩
      · exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
    · split
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case sendRest =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho w
    have st : o'.phase = .connected ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.sends, Kernel.is, ho, Option.any_some, st, w.2, beq_self_eq_true, decide_true, Bool.false_eq_true, ite_false, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun n _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      rw [change_at ho]
      split
      · next full =>
        rw [all_sent full]
        exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st, ByteArray.isEmpty], w.1, nothing⟩, trivial⟩
      · exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
    · split
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case trustIn =>
    obtain ⟨data, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' h => ?_
    subst h; cases r <;> exact good_same once rfl trivial
  case secure =>
    obtain ⟨h, host, trust, _⟩ := e; obtain ⟨all, _⟩ := all
    have H : Holds bases k (.base .unsent) h := Holds.unsent all
    simp only [perform.eq_def]; split
    · exact good_same once rfl ⟨H.closable, trivial⟩
    next good =>
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe (by simpa [may.eq_def] using good) (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    · exact good_same once rfl ⟨H, trivial⟩
  case identityIn =>
    obtain ⟨certificate, key, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' h => ?_
    subst h; cases r <;> exact good_same once rfl trivial
  case joinIdentities =>
    obtain ⟨identity, other, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' h => ?_
    subst h; cases r <;> exact good_same once rfl trivial
  case revocationPlaces =>
    obtain ⟨h, _⟩ := e; obtain ⟨E, _⟩ := all
    replace E : Holds bases k (.base .connection) h := E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨E, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r <;> exact good_same once rfl ⟨E, trivial⟩
  case checkRevocation =>
    obtain ⟨h, data, _⟩ := e; obtain ⟨E, _⟩ := all
    replace E : Holds bases k (.base .connection) h := E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨E, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨E, trivial⟩
    next n =>
    by_cases good : n = 0
    · simp only [good, ite_true]; exact good_same once rfl ⟨E, trivial⟩
    by_cases back : n = 23
    · simp only [good, back, ite_true, ite_false]; exact good_same once rfl ⟨(Holds.unsent E).closable, trivial⟩
    · simp only [good, back, ite_false]; exact good_same once rfl ⟨E, trivial⟩
  case secureAs =>
    obtain ⟨h, identity, _⟩ := e; obtain ⟨all, _⟩ := all
    have H : Holds bases k (.base .unsent) h := Holds.unsent all
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    · exact good_same once rfl ⟨H, trivial⟩
  case offer =>
    obtain ⟨h, protocols, _⟩ := e; obtain ⟨H, _⟩ := all
    replace H : Holds bases k (.base .unsent) h := H
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨H.closable, trivial⟩
    split
    · exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    · exact good_same once rfl ⟨H, trivial⟩
  case agreed =>
    obtain ⟨h, _⟩ := e; obtain ⟨E, _⟩ := all
    replace E : Holds bases k (.base .connection) h := E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨E, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨E, trivial⟩
    next name =>
    dsimp only; split
    · split <;> exact good_same once rfl ⟨E, trivial⟩
    · exact good_same once rfl ⟨E, trivial⟩
  case handshake =>
    obtain ⟨h, _⟩ := e; obtain ⟨H, _⟩ := all
    replace H : Holds bases k (.base .unsent) h := H
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨H.closable, trivial⟩
    split
    · simp only [Talk.safe_bind']
      refine Talk.safe_mono (pushRest_safe H) fun r k' p => ?_
      cases r <;> obtain ⟨o', e, p⟩ := p
      · exact good_one _ e rfl ⟨p, trivial⟩
      · exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2, trivial⟩
    next full =>
    have E := H.sent (Nat.le_of_not_lt full)
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · simp only [Talk.safe_bind']
      refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
      subst e; cases r
      · exact good_same once rfl ⟨H.closable, trivial⟩
      simp only [Talk.safe_bind']
      refine Talk.safe_mono (pushNew_safe E _) fun r k' p => ?_
      cases r <;> obtain ⟨o', e, p⟩ := p
      · exact good_one _ e rfl ⟨p, trivial⟩
      · exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    simp only; split
    · simp only [Talk.safe_bind']
      refine Talk.safe_mono (pushNew_safe E _) fun r k' p => ?_
      cases r <;> obtain ⟨o', e, p⟩ := p
      · exact good_one _ e rfl ⟨p, trivial⟩
      · exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2, trivial⟩
    split
    · exact good_same once rfl ⟨E, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (pullSome_safe H _) fun r k' p => ?_
    match r, p with
    | .error _, ⟨o', e, p⟩ => exact good_one _ e rfl ⟨p, trivial⟩
    | .ok none, p => cases p; exact good_same once rfl ⟨H, trivial⟩
    | .ok (some data), p =>
      cases p; simp only; split
      · exact good_same once rfl ⟨H.closable, trivial⟩
      simp only [Talk.safe_bind']
      refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
      subst e; cases r
      · exact good_same once rfl ⟨H.closable, trivial⟩
      · exact good_same once rfl ⟨H, trivial⟩
  case sendSecure =>
    obtain ⟨h, data, _⟩ := e; obtain ⟨E, _⟩ := all
    replace E : Holds bases k (.base .connection) h := E
    have H := Holds.unsent E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (pushNew_safe E _) fun r k' p => ?_
    cases r <;> obtain ⟨o', e, p⟩ := p
    · exact good_one _ e rfl ⟨p, trivial⟩
    · simp only; split
      · next full => exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2.sent full, trivial⟩
      · exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2, trivial⟩
  case sendRestSecure =>
    obtain ⟨h, _⟩ := e; obtain ⟨H, _⟩ := all
    replace H : Holds bases k (.base .unsent) h := H
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (pushRest_safe H) fun r k' p => ?_
    cases r <;> obtain ⟨o', e, p⟩ := p
    · exact good_one _ e rfl ⟨p, trivial⟩
    · simp only; split
      · next full => exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2.sent full, trivial⟩
      · exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2, trivial⟩
  case endSecure =>
    obtain ⟨h, _⟩ := e; obtain ⟨E, _⟩ := all
    replace E : Holds bases k (.base .connection) h := E
    have H := Holds.unsent E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (pushNew_safe E _) fun r k' p => ?_
    cases r <;> obtain ⟨o', e, p⟩ := p
    · exact good_one _ e rfl ⟨p, trivial⟩
    · exact good_one _ e (congrArg (fun x => [x]) p.1) ⟨p.2.closable, trivial⟩
  case endSendingSecure =>
    obtain ⟨h, _⟩ := e; obtain ⟨E, _⟩ := all
    replace E : Holds bases k (.base .connection) h := E
    have H := Holds.unsent E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e; cases r
    · exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (pushNew_safe E _) fun r k' p => ?_
    match r, p with
    | .error _, ⟨o', e, p⟩ => exact good_one _ e rfl ⟨p, trivial⟩
    | .ok g, ⟨o', e, same, p⟩ =>
      simp only; split
      · exact good_one _ e (congrArg (fun x => [x]) same) ⟨p.closable, trivial⟩
      next full =>
      obtain ⟨o', ho, tr, w⟩ := p.sent (Nat.le_of_not_lt full)
      have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
      have fd : g.sent.fd = h.fd := same
      simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, st, beq_self_eq_true, Bool.and_self, after.eq_def, failed, true_and, change_at ho]
      have twice (x : Option Open) := (congrFun (congr (congrArg Kernel.set e) fd) x).trans (Kernel.set_twice _ _ _ x)
      exact ⟨fun _ _ x => by cases x; exact good_one _ (twice _) (congrArg (fun x => [x]) fd) ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w⟩, trivial⟩,
        fun _ => good_one _ (twice _) (congrArg (fun x => [x]) fd) ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩⟩
  case receiveSecure =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨E, _⟩ := all
    have H : Holds bases k (.base .unsent) h := Holds.unsent E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e
    match r with
    | .error _ => exact good_same once rfl ⟨H.closable, trivial⟩
    | .ok none => exact good_same once rfl ⟨E, trivial⟩
    | .ok (some data) =>
      simp only; split
      · exact good_same once rfl ⟨E, trivial⟩
      simp only [Talk.safe_bind']
      refine Talk.safe_mono (pullSome_safe H _) fun r k' p => ?_
      match r, p with
      | .error _, ⟨o', e, p⟩ => exact good_one _ e rfl ⟨p, trivial⟩
      | .ok none, p => cases p; exact good_same once rfl ⟨E, trivial⟩
      | .ok (some came), p =>
        cases p; simp only; split
        · exact good_same once rfl ⟨H.closable, trivial⟩
        simp only [Talk.safe_bind']
        refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
        subst e; cases r
        · exact good_same once rfl ⟨H.closable, trivial⟩
        simp only [Talk.safe_bind']
        refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
        subst e
        match r with
        | .error _ => exact good_same once rfl ⟨H.closable, trivial⟩
        | .ok none => exact good_same once rfl ⟨E, trivial⟩
        | .ok (some data) => simp only; split <;> exact good_same once rfl ⟨E, trivial⟩
  case receiveUnsentSecure =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨E, _⟩ := all
    have H : Holds bases k (.base .unsent) h := E
    simp only [perform.eq_def]; split
    case h_2 => exact good_same once rfl ⟨H.closable, trivial⟩
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
    subst e
    match r with
    | .error _ => exact good_same once rfl ⟨H.closable, trivial⟩
    | .ok none => exact good_same once rfl ⟨E, trivial⟩
    | .ok (some data) =>
      simp only; split
      · exact good_same once rfl ⟨E, trivial⟩
      simp only [Talk.safe_bind']
      refine Talk.safe_mono (pullSome_safe H _) fun r k' p => ?_
      match r, p with
      | .error _, ⟨o', e, p⟩ => exact good_one _ e rfl ⟨p, trivial⟩
      | .ok none, p => cases p; exact good_same once rfl ⟨E, trivial⟩
      | .ok (some came), p =>
        cases p; simp only; split
        · exact good_same once rfl ⟨H.closable, trivial⟩
        simp only [Talk.safe_bind']
        refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
        subst e; cases r
        · exact good_same once rfl ⟨H.closable, trivial⟩
        simp only [Talk.safe_bind']
        refine Talk.safe_mono (tls_safe rfl (fun _ _ h => by cases h; rfl) fun _ => rfl) fun r k' e => ?_
        subst e
        match r with
        | .error _ => exact good_same once rfl ⟨H.closable, trivial⟩
        | .ok none => exact good_same once rfl ⟨E, trivial⟩
        | .ok (some data) => simp only; split <;> exact good_same once rfl ⟨E, trivial⟩
  case wait direction kind can =>
    obtain ⟨h, t, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho w
    simp only [perform.eq_def, perform.watch, Talk.safe_bind', Call.safe_ask, after.eq_def, failed, change_at ho, watches]
    refine ⟨watchable eo ep ho w.1 (Thing.watchable_of can tr), fun _ _ x => ?_, fun _ => ?_⟩
    · cases x
      exact ⟨good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., (tr_watched tr :), rfl, w.2⟩, trivial⟩,
        good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., (tr_watched tr :), rfl, w.2⟩, trivial⟩⟩
    · split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case waitTold => exact ⟨good_same once rfl trivial, good_same once rfl trivial, good_same once rfl trivial⟩
  case sleepUntil => exact ⟨good_same once rfl trivial, good_same once rfl trivial⟩
  case split => exact ⟨⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, trivial⟩, rfl, trivial⟩
  case nameSettings =>
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (readAll_safe _ _) fun _ k' h => ?_
    subst h
    refine Talk.safe_mono (readAll_safe _ _) fun _ k' h => ?_
    subst h; exact good_same once rfl trivial
  case environment =>
    obtain ⟨name, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    exact ⟨fun a _ h => by cases h; cases a <;> exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case findProgram =>
    obtain ⟨outside, name, _⟩ := e
    simp only [perform.eq_def]; split
    · split <;> exact good_same once rfl trivial
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    refine ⟨fun a _ h => ?_, fun e => ?_⟩
    · cases h
      refine Talk.safe_mono (firstRunnable_safe _ _) fun r k' h => ?_
      subst h; cases r <;> exact good_same once rfl trivial
    · refine Talk.safe_mono (firstRunnable_safe _ _) fun r k' h => ?_
      subst h; cases r <;> exact good_same once rfl trivial
  case arguments | confine | systemInfo | usage =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    exact ⟨fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case random =>
    obtain ⟨size, _⟩ := e
    simp only [perform.eq_def]; split
    · next small =>
      have : UInt32.ofNat size ≤ 256 := by
        rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat']; exact Nat.le_trans (Nat.mod_le ..) small
      simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, this, decide_true, true_and]
      exact ⟨fun _ _ h => by split at h <;> cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
    · exact good_same once rfl trivial
  case write | writeData =>
    obtain ⟨text, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (outputRest_safe _ _ _) fun r k' h => ?_
    subst h; cases r <;> exact good_same once rfl trivial
  case openInput | openSignals | openUdp | openTerminal =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    refine ⟨fun fd k' h => ?_, fun _ => good_same once rfl trivial⟩
    obtain ⟨free, rfl⟩ := give_some h
    exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case openData | openDataAt =>
    obtain ⟨name, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, after.eq_def, failed, true_and]
    refine ⟨fun fd k' h => ?_, fun _ => good_same once rfl trivial⟩
    obtain ⟨free, rfl⟩ := give_some h
    exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case nextSignal =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .signals ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    have big : ((1 : UInt32) != 0) = true := rfl
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, big, beq_self_eq_true, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    have less : Holds bases k .handle h := ⟨_, ho, by simp [Res.true, Thing.holds, Phase.closable, st], w⟩
    refine ⟨fun data _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      split
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · exact good_same once rfl ⟨less, trivial⟩
    · split
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case listDirectory =>
    obtain ⟨path, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (listDir_safe _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case fileInfo =>
    obtain ⟨path, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (info_safe _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split <;> exact good_same once rfl trivial
    · simp only; split
      · exact good_same once rfl trivial
      · split <;> exact good_same once rfl trivial
  case removeFile =>
    obtain ⟨path, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (remove_safe _ _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case makeDirectory =>
    obtain ⟨path, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (makeDir_safe _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split
      · exact good_same once rfl trivial
      · split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case removeDirectory =>
    obtain ⟨path, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (remove_safe _ _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split
      · exact good_same once rfl trivial
      · split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case moveOver =>
    obtain ⟨path, new, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (move_safe _ _ _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case moveFile =>
    obtain ⟨path, new, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (move_safe _ _ _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split
      · exact good_same once rfl trivial
      · split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case lock =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : (o'.phase == .data) = true := tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, tr', after.eq_def, failed, true_and]
    refine ⟨fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun e => ?_⟩
    split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case dataSize | dataToDisk =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : (o'.phase == .data) = true := tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, tr', Bool.or_true, Bool.true_or, after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩,
      fun e => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case resize | setMode =>
    obtain ⟨h, size, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : (o'.phase == .data) = true := tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, tr', Bool.or_true, after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩,
      fun e => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case readAt =>
    obtain ⟨h, place, most, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : o'.phase = .data := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (readAtRest_safe ho tr' _ _ _ _) fun r k' x => ?_
    subst x; cases r <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case writeAt =>
    obtain ⟨h, place, bytes, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : o'.phase = .data := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (writeAtRest_safe ho tr' _ _ _ _) fun r k' x => ?_
    subst x; cases r <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case start =>
    obtain ⟨program, arguments, _⟩ := e
    simp only [perform.eq_def]; split
    · exact good_same once rfl trivial
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (startChild_safe _ _ none none (by simp)) fun r k' h => ?_
    cases r with
    | error e => simp only at h; subst h; simp only; split <;> exact good_same once rfl trivial
    | ok s =>
      obtain ⟨⟨fc, fi, fo⟩, ⟨ci, co, io⟩, rfl⟩ := h
      refine ⟨⟨⟨{ phase := .child }, by simp [Kernel.set, ci, co, Res.thing], rfl, rfl, nothing⟩,
        ⟨{ phase := .pipeOut, nonblocking := true }, by simp [Kernel.set, io, Res.thing], rfl, rfl, nothing⟩,
        ⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩, ?_⟩
      show Changed k [] _ [s.child, s.input, s.output]
      exact ⟨by simp [ci, co, io], by simp, by simp [fc, fi, fo], fun x _ a => by simp at a; simp [Kernel.set, a]⟩
  case startWith =>
    obtain ⟨program, arguments, variables, _⟩ := e
    simp only [perform.eq_def]; split
    · exact good_same once rfl trivial
    simp only [Talk.safe_bind']
    refine Talk.safe_mono (startWith_safe _ _ _) fun r k' h => ?_
    cases r with
    | error e => simp only at h; subst h; simp only; split <;> exact good_same once rfl trivial
    | ok s =>
      obtain ⟨s, errors⟩ := s
      obtain ⟨⟨⟨fc, fi, fo⟩, ⟨ci, co, io⟩, rfl⟩, fe, ec, ei, eo⟩ := h
      refine ⟨⟨⟨{ phase := .child }, by simp [Kernel.set, ci, co, Ne.symm ec, Res.thing], rfl, rfl, nothing⟩,
        ⟨{ phase := .pipeOut, nonblocking := true }, by simp [Kernel.set, io, Ne.symm ei, Res.thing], rfl, rfl, nothing⟩,
        ⟨{ phase := .pipeIn, nonblocking := true }, by simp [Kernel.set, Ne.symm eo, Res.thing], rfl, rfl, nothing⟩,
        ⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩, ?_⟩
      show Changed k [] _ [s.child, s.input, s.output, errors]
      exact ⟨by simp [ci, co, io, Ne.symm ec, Ne.symm ei, Ne.symm eo], by simp, by simp [fc, fi, fo, fe], fun x _ a => by simp at a; simp [Kernel.set, a]⟩
  case childEnded =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : (o'.phase == .child) = true := tr
    have gone (o : Open) : Kernel.set (k.set h.fd (some o)) h.fd none = k.set h.fd none := set_twice ..
    have at_ (o : Open) := Kernel.set_same k h.fd (some o)
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, tr', failed, change_at ho, true_and]
    refine ⟨fun a _ x => ?_, fun _ => ?_⟩
    · cases a <;> cases x
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, change_at ho, at_, Option.any_some, Phase.closable, after.eq_def, failed, gone]
        exact ⟨rfl, fun _ _ x => by cases x; exact good_gone rfl trivial, fun _ => good_gone rfl trivial⟩
    · simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, at_, Option.any_some, Phase.closable, after.eq_def, failed, gone]
      exact ⟨rfl, fun _ _ x => by cases x; exact good_gone rfl trivial, fun _ => good_gone rfl trivial⟩
  case stopChild | killChild =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : (o'.phase == .child) = true := tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, tr', after.eq_def, failed]
    exact ⟨rfl, fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun e => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case receiveInput =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .pipeIn ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun data _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    · split
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case sendOutput =>
    obtain ⟨h, data, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .pipeOut ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.sends, Kernel.is, ho, Option.any_some, st, beq_self_eq_true, ite_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun n _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      rw [change_at ho, Nat.zero_add]
      split
      · next full => 
        rw [all_sent full]
        exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st, ByteArray.isEmpty], w.1, by rw [← w.2]; exact (isEmpty_iff.1 st.2).symm⟩, trivial⟩
      · exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
    · split
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case sendRestOutput =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho w
    have st : o'.phase = .pipeOut ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.sends, Kernel.is, ho, Option.any_some, st, w.2, beq_self_eq_true, decide_true, Bool.false_eq_true, ite_false, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun n _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      rw [change_at ho]
      split
      · next full =>
        rw [all_sent full]
        exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st, ByteArray.isEmpty], w.1, nothing⟩, trivial⟩
      · exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
    · split
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, Phase.closable, st], w.1, rfl⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
  case tell => exact good_same once rfl trivial
  case waitReadOrTold kind can =>
    obtain ⟨h, key, t, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho w
    simp only [perform.eq_def, perform.watch, Talk.safe_bind', Call.safe_ask, after.eq_def, failed, change_at ho, watches]
    refine ⟨watchable eo ep ho w.1 (Thing.watchable_of can tr), fun _ _ x => ?_,
      fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
    cases x
    exact ⟨good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., (tr_watched tr :), rfl, w.2⟩, trivial⟩,
      good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., (tr_watched tr :), rfl, w.2⟩, trivial⟩,
      good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., (tr_watched tr :), rfl, w.2⟩, trivial⟩⟩
  case fileSize =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, after.eq_def, failed]
    have tr' : (o'.phase == .file) = true := tr
    refine ⟨by simp [tr'], fun _ _ x => ?_, fun e => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
    cases x; split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case readFile =>
    obtain ⟨h, left, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : (o'.phase == .file) = true := tr
    simp only [perform.eq_def]; split
    · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, tr', piece_pos, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun data _ x => ?_, fun e => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
    split at x <;> cases x
    split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case close =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have tr' : o'.phase ≠ .epoll ∧ o'.phase.closable = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Kernel.is, ho, Option.any_some, tr', after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; exact good_gone rfl trivial, fun _ => good_gone rfl trivial⟩
  case noDelay | peerAddress | peerAddressSecure =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case peerUser =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case keepAlive =>
    obtain ⟨h, seconds, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : (o'.phase = .connected ∧ o'.nonblocking = true) ∧ o'.pending.isEmpty = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (keepAlive_safe ho (by simp [st, Phase.isSocket]) _) fun r k' x => ?_
    subst x; cases r <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case listenLocal =>
    obtain ⟨name, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (listenLocal_safe _ _) fun r k' h => ?_
    cases r
    · cases h; simp only; split <;> exact good_same once rfl trivial
    · obtain ⟨free, rfl⟩ := h; exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case watchDirectory =>
    obtain ⟨name, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (watchDirectory_safe _ _) fun r k' h => ?_
    cases r
    · cases h; simp only; split <;> exact good_same once rfl trivial
    · obtain ⟨free, rfl⟩ := h; exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case bindTo share =>
    obtain ⟨a, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (bindTo_safe _ _ _ _) fun r k' h => ?_
    cases r
    · cases h; exact good_same once rfl trivial
    · obtain ⟨free, rfl⟩ := h; exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case udpAt =>
    obtain ⟨a, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (udpAt_safe _ _) fun r k' h => ?_
    cases r
    · cases h; exact good_same once rfl trivial
    · obtain ⟨free, rfl⟩ := h; exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case connectLocal | connectOwn =>
    obtain ⟨name, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (connectLocal_safe _) fun r k' h => ?_
    cases r
    · cases h; exact good_same once rfl trivial
    · obtain ⟨free, rfl⟩ := h; exact good_new _ free rfl ⟨⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, trivial⟩
  case removeOwnFile =>
    obtain ⟨path, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (remove_safe _ _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case usageNow =>
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (readAll_safe _ _) fun r k' h => ?_
    subst h; cases r
    · exact good_same once rfl trivial
    · simp only [Talk.safe_bind']
      refine Talk.safe_mono (info_safe _ _) fun r k' h => ?_
      subst h; cases r
      · exact good_same once rfl trivial
      · simp only; split <;> exact good_same once rfl trivial
  case diskSpace =>
    obtain ⟨path, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind']
    refine Talk.safe_mono (spaceAt_safe _ _) fun r k' h => ?_
    subst h; cases r
    · simp only; split <;> exact good_same once rfl trivial
    · exact good_same once rfl trivial
  case harden =>
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    refine ⟨fun _ _ x => ?_, fun _ => ?_⟩ <;> (try cases x) <;> (try refine ⟨fun _ _ x => ?_, fun _ => ?_⟩ <;> (try cases x)) <;>
      exact good_same once rfl trivial
  case nameProcess =>
    obtain ⟨name, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, isName_push, after.eq_def, failed, true_and]
    exact ⟨fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case limit what =>
    obtain ⟨most, _⟩ := e
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, after.eq_def, failed, true_and]
    exact ⟨fun _ _ h => by cases h; exact good_same once rfl trivial, fun _ => good_same once rfl trivial⟩
  case bindUdp all_ =>
    obtain ⟨h, port, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .udp ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def]; split
    · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    simp only [Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case sendTo =>
    obtain ⟨h, a, data, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .udp ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun _ _ x => by split at x <;> cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun _ => ?_⟩
    split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case receiveFrom =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .udp ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    have big : ((65536 : UInt32) != 0) = true := rfl
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, big, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun _ _ x => by split at x <;> cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun _ => ?_⟩
    split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case windowSize =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .terminal ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case screenSize =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .rawTerminal ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    exact ⟨fun _ _ x => by cases x; exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩, fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case rawOn =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .terminal ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    rw [change_at ho]
    exact ⟨fun _ _ x => by cases x; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w⟩, trivial⟩, fun _ => good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩⟩
  case rawOff =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .rawTerminal ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    rw [change_at ho]
    exact ⟨fun _ _ x => by cases x; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w⟩, trivial⟩, fun _ => good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., by simp [Res.true, Thing.holds, st], w⟩, trivial⟩⟩
  case receiveKeys =>
    obtain ⟨h, most, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .rawTerminal ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, piece_pos, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun data _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    · split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
  case nextNotices =>
    obtain ⟨h, _⟩ := e; obtain ⟨⟨o', ho, tr, w⟩, _⟩ := all
    simp only [Res.thing] at ho
    have st : o'.phase = .notices ∧ o'.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    have big : ((65536 : UInt32) != 0) = true := rfl
    simp only [perform.eq_def, Talk.safe_bind', Call.safe_ask, may.eq_def, Way.receives, Way.stays, Bool.or_false, Bool.true_or, Bool.and_true, Kernel.is, ho, Option.any_some, st, big, Phase.isSocket, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.and_self, after.eq_def, failed, true_and]
    refine ⟨fun data _ x => ?_, fun e => ?_⟩
    · split at x <;> cases x
      split <;> exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
    · split
      · exact good_same once rfl ⟨⟨_, ho, tr, w⟩, trivial⟩
      · rw [change_at ho]; exact good_one _ rfl rfl ⟨⟨_, Kernel.set_same .., rfl, w⟩, trivial⟩
end

end Tsunagi.Core
