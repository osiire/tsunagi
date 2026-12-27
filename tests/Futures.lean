module
public import Tsunagi
/-! A program for `Fuzz.lean`, with futures in many places. Nobody runs it. -/

public section
open Tsunagi

namespace work
tsu function count (n : nat) -> even (n : nat) | odd apart := if n % 2 == 0 then even (n / 2) else odd
tsu part look (n : nat) -> ok (n : nat) | failed (why : reason) apart
  clock
    | ok => return ok
tsu part both (job : count.future, other : look.future) -> ok (job : count.future) | no
  look.await it=other
    | ok => return ok
    | failed => count.forget it=job; return no
tsu part talk (conn : connection, n : nat) -> ok (conn : connection) | part (conn : unsent, n : nat) | gone (why : reason) apart
  return ok
tsu part ask (conn : connection, n : nat) -> ok (conn : connection) | gone
  talk.begin
  look.begin it=other
  look.await it=other
    | ok | failed => talk.await
        | ok => return ok
        | part => close it=conn; return gone
        | gone => return gone
end work
tsu use work as again

tsu function start -> ok (n : nat) := ok 5
tsu part first (n : nat) -> ok (job : work.count.future) | no
  work.count.begin it=job
  work.look.begin it=other
  work.both
    | ok => return ok
    | no => return no
tsu part second (n : nat) -> ok (job : again.count.future) | no
  again.count.begin it=job
  again.look.begin it=other
  repeat
    again.count
      | odd => break
      | even => continue
  again.both
    | ok => return ok
    | no => return no
tsu main
  start
  first
    | no => finish
  second job=more
    | no => work.count.forget it=job; finish
  socket
    | err =>
      work.count.await it=job
        | even => again.count.forget it=more; finish
        | odd => again.count.await it=more
            | even | odd => exit status=1
  work.count.await it=job
    | even => close it=socket; again.count.forget it=more; finish
    | odd => again.count.await it=more
        | even | odd => close it=socket; finish
