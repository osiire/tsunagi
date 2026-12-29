module
public import TsunagiRedis.Session
public import Tsunagi.Data.Bytes
/-! To stay connected. When the connection breaks, `stay` makes a new one, and hears the same channels again, until somebody says `leave`. -/

@[expose] public section
namespace Tsunagi.redis

/-- What may be over soon: the server is just starting, has lost its primary, or has too many clients. -/
def Problem.passing (p : Problem) : Bool := ["LOADING", "MASTERDOWN", "CLUSTERDOWN", "BUSY", "TRYAGAIN"].contains p.code || p.text.startsWith "ERR max number of clients"
/-- Whether to try again. If there was a connection once, all in `Server` was right, and what is wrong now may be over soon. If there never was one, a wrong password stays wrong. -/
def worthwhile (opened : Bool) (p : Problem) : Bool := opened || p.passing
/-- **Whoever was connected once never gives up**, whatever Redis says. -/
theorem worthwhile_opened (p : Problem) : worthwhile true p = true := by simp [worthwhile]
/-- How long to wait before the next try, in milliseconds: one second at first, then twice as long each time, up to 30. Half of it is by chance, so not all come back at the same moment. -/
def pauseMost : Nat := 30000
def pauseFor (tries chance : Nat) : Nat :=
  let most := min pauseMost (1000 * 2 ^ min tries 5)
  most / 2 + chance % (most / 2 + 1)
theorem pauseFor_le (tries chance : Nat) : pauseFor tries chance ≤ pauseMost := by
  have h : chance % (min pauseMost (1000 * 2 ^ min tries 5) / 2 + 1) < _ := Nat.mod_lt _ (Nat.succ_pos _)
  have : min pauseMost (1000 * 2 ^ min tries 5) ≤ pauseMost := Nat.min_le_left ..
  simp only [pauseFor]; omega

tsu function begin_ -> ok (tries : nat, turn : nat) | busy (problem : Problem) writes all :=
  if all.staying || all.link.isSome then busy { code := "", text := "there is a connection already; tsu use makes a copy of redis, for one more" } all else ok 0 0 { all with staying := true }
tsu function problemOf (why : text) -> ok (problem : Problem) := ok { code := "", text := why }
/-- each time the next of the servers -/
tsu function whichOne (server : Server, turn : nat) -> ok (one : Server) :=
  let l := (server.host, server.port) :: server.others
  let (host, port) := l[turn % l.length]?.getD (server.host, server.port)
  ok { server with host, port }
tsu function isLeft -> yes | no reads all := if all.left then yes else no
tsu function isWorthwhile (problem : Problem) -> yes (why : text) | no reads all := if worthwhile all.opened problem then yes problem.text else no
tsu function broke (why : text) -> ok writes all := ok { all with turns := all.turns + 1, broken := some why }
tsu function done_ -> ok writes all := ok { all with staying := false }
/-- one connection, to its end -/
tsu part once (one : Server) -> closed | refused (problem : Problem) | broken (why : text)
  session server=one
    | closed => return closed
    | failed => broke; ring; return broken
    | refused =>
      isWorthwhile
        | yes => broke; ring; return broken
        | no => return refused
tsu function chanceIn (data : bytes) -> ok (chance : nat) := ok (if data.size < 4 then 0 else big.number4At data 0)
tsu function noChance -> ok (chance : nat) := ok 0
/-- A connection that has lasted for a while was a good one, so the next one is tried soon. -/
tsu function howLong (tries : nat, turn : nat, chance : nat, milliseconds : nat) -> ok (tries : nat, turn : nat, milliseconds : nat) :=
  let tries := if milliseconds ≥ 60000 then 0 else tries
  ok (tries + 1) (turn + 1) (pauseFor tries chance)

/-- stays connected to Redis: when the connection breaks, or was not to be had, it tries again after a while, first after about one second, later after no more than 30. So it needs a task of its own. `closed`: somebody has said `leave`. `refused`: there never was a connection, and there will be none, as with a wrong password (`WRONGPASS`), a channel that this user must not hear (`NOPERM`), or something in `Server` that cannot be (no code). After it was connected once it never gives up. Take `watch` to hear how it goes -/
tsu part stay (server : Server) -> closed | refused (problem : Problem)
  check
    | no => problemOf; return refused
  redisDoor.possible
    | no => problemOf; return refused
  begin_
    | busy => return refused
  bells
  repeat
    isLeft
      | yes => done_; return closed
      | no => whichOne
    now
    once
      | closed => done_; return closed
      | refused => done_; ring; return refused
      | broken => elapsed
    random size=4
      | ok => chanceIn
      | err => noChance
    howLong
    afterMilliseconds
    repeat
      isLeft
        | yes => break
        | no =>
          waitTold key=mine
            | told => continue
            | timeout => break

tsu function newsAfter (seen : nat) -> connected (seen : nat) | broken (seen : nat, why : text) | ended | none reads all :=
  if all.turns > seen then match all.broken with | .none => connected all.turns | .some why => broken all.turns why
  else if all.left && all.link.isNone then ended else none
/-- waits until the connection is there or has broken, for whoever wants to write that into the log. `seen` is what it gave the last time, and 0 at first. If there was more than one change since then, it gives the last one. It is also `broken` each time that a try comes to nothing. `ended`: somebody has said `leave` -/
tsu part watch (seen : nat) -> connected (seen : nat) | broken (seen : nat, why : text) | ended
  bells
  repeat
    newsAfter
      | connected => return connected
      | broken => return broken
      | ended => return ended
      | none =>
        after seconds=3600
        waitTold key=state
          | told | timeout => continue

end Tsunagi.redis
