module
public import Tsunagi
/-! A program for `Fuzz.lean`, with inboxes and tasks in many places. Nobody runs it. -/

public section
open Tsunagi

namespace work
tsu queue counts of nat most 3
tsu queue whens of nat most 2
/-- With a connection goes where it is to come back. -/
tsu queue conns of connection most 1
tsu state asked of connection with to : conns.to
tsu queue asks of asked most 2
tsu part answering (inbox : asks.inbox) -> never
  repeat
    asks.receive
    asked.open
    conns.send
      | ok => continue
      | full | gone => close; continue
tsu part lend (conn : connection, to : asks.to) -> ok (conn : connection) | gone
  conns.open to=mine
  asked.make it=conn to=mine
  asks.send it=conn
    | full | gone => asked.open it=conn; conns.close; return ok
  after seconds=1
  conns.receiveBy it=conn
    | late => conns.close; return gone
  conns.close
  return ok
tsu function count (n : nat) -> even (n : nat) | odd apart := if n % 2 == 0 then even (n / 2) else odd
tsu part look (to : whens.to) -> done
  clock
  whens.send data=seconds
    | ok | full | gone => return done
tsu part counting (n : nat, to : counts.to) -> done
  count
    | odd => return done
    | even => counts.send data=n
        | ok | full | gone => return done
tsu part both (inbox : counts.inbox, other : whens.inbox) -> ok (inbox : counts.inbox, n : nat) | no
  whens.receive inbox=other
  whens.close inbox=other
  after seconds=1
  counts.receiveBy data=n
    | got => return ok
    | late => counts.close; return no
tsu part talk (conn : connection, to : counts.to) -> ok (conn : connection) | part (conn : unsent, n : nat) | gone (why : reason) apart
  return ok
tsu part ask (conn : connection, to : counts.to) -> ok (conn : connection) | gone
  talk
    | ok =>
      asks.open to=there
      answering.spawn
      lend to=there
        | ok => return ok
        | gone => return gone
    | part => close it=conn; return gone
    | gone => return gone
end work
tsu use work as again

tsu function start -> ok (n : nat) := ok 5
tsu part first (n : nat) -> ok (job : work.counts.inbox, n : nat) | no
  work.counts.open inbox=job
  work.counting.spawn
  work.whens.open inbox=other to=when_
  work.look.spawn to=when_
  work.both inbox=job
    | ok => return ok
    | no => return no
tsu main
  start
  first
    | no => finish
  again.counts.open inbox=more to=away
  again.counting.spawn to=away
  socket
    | err =>
      work.counts.receive inbox=job data=m
      work.counts.close inbox=job
      again.counts.close inbox=more
      exit status=1
  work.counts.close inbox=job
  after seconds=1
  again.counts.receiveBy inbox=more
    | got | late => again.counts.close inbox=more; close it=socket; finish
