module
public import TsunagiRedis.Words
public import TsunagiRedis.Box
public import Tsunagi.Linux.Spec
/-! A connection to Redis without anything open: what came goes into `Link.feed`, and `Link.next` says what to do now, which is to send, to wait, or to end. All times are milliseconds of the same clock.

We ask `HELLO` every few seconds. The answer shows that the server is still there, and that it is still the primary one. The second matters as much: a primary that became a replica keeps its connections, takes a `PUBLISH`, says no word of it, and gives it only to those who are connected to itself. -/

@[expose] public section
namespace Tsunagi.redis

/-- Where Redis is, who we are there, and what we want to hear. -/
structure Server where
  /-- A name or an IP address. Without TLS it must be this computer. -/
  host : String
  /-- Most often 6379. -/
  port : Nat := 6379
  /-- More of them, each with its port. `stay` takes them in turn, until one is the primary. -/
  others : List (String × Nat) := []
  user : String := "default"
  /-- Empty: the server wants none. -/
  password : String := ""
  /-- What Redis shows for this connection to whoever looks after it (`CLIENT LIST`). -/
  name : String := ""
  /-- The channels that we hear, by their names. -/
  channels : List String := []
  /-- And those whose names look like this, such as `orders.*`. -/
  patterns : List String := []
  /-- In seconds. We ask that often whether the server is there and still the primary. If nothing came for twice as long, the connection counts as broken. -/
  heartbeat : Nat := 5
  /-- The most bytes in a message. If a larger one comes, the connection breaks. -/
  messageMost : Nat := 1048576
  /-- About how many bytes may wait for each channel until somebody takes them. If there are more, they are thrown away, and `receive` says `missed`. -/
  waitMost : Nat := 16777216
  /-- Whose certificates count. Only over TLS, and there it must be said. -/
  trust : Option Linux.Trust := none

/-- What is wrong with it before anybody is asked. -/
def Server.wrong (s : Server) : Option String :=
  let names := s.channels ++ s.patterns
  if s.heartbeat == 0 || s.heartbeat > 600 then some "a heartbeat is between 1 and 600 seconds" else
  if s.name.any fun c => c.toNat ≤ 32 || c.toNat ≥ 127 then some "the name of the connection has something in it that Redis does not take, such as a space" else
  if s.user.isEmpty then some "the user has no name; without a word it is default" else
  if names.any (·.isEmpty) then some "a channel needs a name" else
  if names.eraseDups.length != names.length then some "a channel or a pattern is there twice" else none

inductive End
  /-- We wanted it. -/
  | closed
  | refused (problem : Problem)
  | failed (why : String)

/-- What has become of something that was published. -/
inductive Fate
  | sent
  | refused (why : String)
  | unknown (why : String)
  deriving DecidableEq

inductive Stage
  /-- We have said who we are. -/
  | begun
  /-- And what we want to hear. So many are not confirmed yet. -/
  | joining (left : Nat)
  | open
  deriving DecidableEq

/-- What an answer will be about. Redis answers in the order in which it was asked. -/
inductive Want
  | hello
  /-- The one who waits has this ticket. -/
  | publish (ticket : Nat)

/-- What has come for somebody. -/
inductive News
  /-- We hear this channel from now on. -/
  | begins (name : String)
  | message (name : String) (m : Received)
  | fate (ticket : Nat) (fate : Fate)

structure Link where
  server : Server
  stage : Stage := .begun
  /-- What came and is no whole value yet. -/
  came : ByteArray := .empty
  out : ByteArray := .empty
  /-- When something last came, and when we last asked `HELLO`. -/
  heard : Nat
  asked : Nat
  /-- Until when all has to be done that is not `open`. -/
  limit : Nat
  wants : Row Want := {}
  /-- What Redis says of itself. -/
  version : String := ""
  /-- The newest first, until somebody takes them. -/
  news : List News := []
  over : Option End := none

def Link.beat (l : Link) : Nat := 1000 * l.server.heartbeat
/-- How long all may take until the connection is open. -/
def beginMost : Nat := 10000
def Link.start (server : Server) (now : Nat) : Link :=
  let who := if server.password.isEmpty then [] else ["AUTH", server.user, server.password]
  let name := if server.name.isEmpty then [] else ["SETNAME", server.name]
  { server, out := ask (["HELLO", "3"] ++ who ++ name), heard := now, asked := now, limit := now + beginMost, wants := { back := [.hello] } }

/-! ## What came -/

def Link.stop (l : Link) (e : End) : Link := { l with over := l.over.or (some e) }
def Link.fail (l : Link) (why : String) : Link := l.stop (.failed why)
def strange : String := "the server does not speak as Redis does"

def Link.join (l : Link) : Link :=
  let { channels, patterns, .. } := l.server
  let out := (if channels.isEmpty then .empty else ask ("SUBSCRIBE" :: channels)) ++ (if patterns.isEmpty then .empty else ask ("PSUBSCRIBE" :: patterns))
  let left := channels.length + patterns.length
  if left == 0 then { l with stage := .open } else { l with stage := .joining left, out := l.out ++ out }

/-- The answer to `HELLO`. -/
def Link.hello (l : Link) (v : Value) : Link := match v with
  | .error text => if l.stage = .begun then l.stop (.refused (.of text)) else l.fail text
  | _ => match v.at "proto", (v.at "role").bind (·.asText) with
    | some (.number 3), some "master" =>
      if l.stage = .begun then { l with version := ((v.at "version").bind (·.asText)).getD "" }.join else l
    | some (.number 3), some _ => l.fail "this server is a replica, and not the primary"
    | _, _ => l.fail strange

/-- What nobody has asked for. -/
def Link.pushed (l : Link) (v : List Value) : Link := match v with
  | .text kind :: rest => match String.fromUTF8Lossy kind, rest with
    | "message", [.text channel, .text body] => let name := String.fromUTF8Lossy channel; { l with news := .message name ⟨name, body⟩ :: l.news }
    | "pmessage", [.text pattern, .text channel, .text body] => { l with news := .message (String.fromUTF8Lossy pattern) ⟨String.fromUTF8Lossy channel, body⟩ :: l.news }
    | "subscribe", .text name :: _ | "psubscribe", .text name :: _ => match l.stage with
      | .joining left => { l with news := .begins (String.fromUTF8Lossy name) :: l.news, stage := if left ≤ 1 then .open else .joining (left - 1) }
      | _ => l.fail strange
    -- There are others, which we have not asked for, and more may come with a new version.
    | _, _ => l
  | _ => l.fail strange

def Link.value (l : Link) (v : Value) : Link := match v with
  | .push v => l.pushed v
  | v => match l.wants.take with
    | some (.hello, wants) => { l with wants }.hello v
    | some (.publish ticket, wants) =>
      let l := { l with wants }
      match v with
      | .number _ => { l with news := .fate ticket .sent :: l.news }
      | .error text => { l with news := .fate ticket (.refused text) :: l.news }
      | _ => l.fail strange
    -- That we hear a channel comes unasked, but that we may not hear it comes as an answer.
    | none => match l.stage, v with
      | .joining _, .error text => l.stop (.refused (.of text))
      | _, _ => l.fail strange

/-- All whole values from `i` on. -/
def Link.values (b : ByteArray) : (fuel i : Nat) → Link → Link
  | 0, _, l => l
  | fuel + 1, i, l =>
    if l.over.isSome || i ≥ b.size then l else
    match valueAt b l.server.messageMost 8 i with
    | .part => if b.size - i > 2 * l.server.messageMost + 100000 then l.fail strange else { l with came := b.extract i b.size }
    | .tooLong => l.fail s!"a message has more than {l.server.messageMost} bytes, see Server.messageMost"
    | .bad => l.fail strange
    | .got v next => Link.values b fuel next (l.value v)

def Link.feed (l : Link) (data : ByteArray) (now : Nat) : Link :=
  if l.over.isSome then l else
  let b := l.came ++ data
  { l with came := .empty, heard := now }.values b (b.size + 1) 0

/-! ## What to do -/

inductive Do
  | send (data : ByteArray)
  /-- Until something comes, but no longer than this. -/
  | wait (until_ : Nat)
  | over

/-- From when on the connection counts as broken. -/
def Link.last (l : Link) : Nat := if l.stage = .open then l.heard + 2 * l.beat else l.limit
/-- When to ask again whether the server is there, and what it is. -/
def Link.turn (l : Link) : Nat := l.asked + l.beat
def Link.late (l : Link) : Link := l.fail (if l.stage = .open then "the server has fallen silent" else "the server has not answered in time")

def Link.next (l : Link) (now : Nat) : Do × Link :=
  if l.over.isSome then (.over, l) else
  if l.last ≤ now then (.over, l.late) else
  if l.stage = .open ∧ l.turn ≤ now then (.send (l.out ++ ask ["HELLO"]), { l with out := .empty, asked := now, wants := l.wants.push .hello }) else
  if l.out.size != 0 then (.send l.out, { l with out := .empty }) else
  (.wait (if l.stage = .open then min l.turn l.last else l.last), l)

/-- Whether there is nothing to do now but to wait. -/
def Link.rests (l : Link) (now : Nat) : Bool := (l.next now).1 matches .wait _

/-- **Nobody waits past the moment when the connection counts as broken, nor past the one when we ask whether the server is still the primary.** -/
theorem Link.next_waits (l : Link) (now until_ : Nat) (h : (l.next now).1 = .wait until_) : now < until_ ∧ until_ ≤ l.last ∧ (l.stage = .open → until_ ≤ l.turn) := by
  unfold Link.next at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Do.wait.injEq] at h
          split at h
          · rename_i o; simp only [o, true_and] at *; omega
          · rename_i o; exact ⟨by omega, by omega, fun x => absurd x o⟩
/-- **When that moment has come, it is over,** whatever there is to send. -/
theorem Link.next_late (l : Link) (now : Nat) (still : l.over = none) (h : l.last ≤ now) : (l.next now).1 = .over ∧ (l.next now).2.over.isSome := by
  simp [Link.next, still, h, Link.late, Link.fail, Link.stop]

/-- Whether we can publish now. Not much may pile up here. -/
def Link.ready (l : Link) : Bool := l.stage = .open && l.over.isNone && l.out.size < 1000000
def Link.publish (l : Link) (ticket : Nat) (channel : String) (body : ByteArray) : Link :=
  { l with out := l.out ++ command ["PUBLISH".toUTF8, channel.toUTF8, body], wants := l.wants.push (.publish ticket) }
/-- **An answer belongs to whoever has waited longest,** and to nobody else. -/
theorem Link.value_first (l : Link) (n : Int) (ticket : Nat) (wants : Row Want) (h : l.wants.take = some (.publish ticket, wants)) :
    (l.value (.number n)).news = .fate ticket .sent :: l.news ∧ (l.value (.number n)).wants = wants := by simp [Link.value, h]
/-- Those who wait for an answer that does not come any more. -/
def Link.orphans (l : Link) : List Nat := l.wants.toList.filterMap fun | .publish ticket => some ticket | .hello => none

end Tsunagi.redis
