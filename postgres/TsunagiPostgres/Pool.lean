module
public import TsunagiPostgres.Client
public import TsunagiPostgres.Listen
public import TsunagiPostgres.Door
public import Std.Data.TreeMap
/-! Connections that are used again. To make one takes time, and PostgreSQL allows only some (100, if nothing else is said). So a server with
many clients calls `setUpPool` once, and then asks with `poolQuery` and `poolBegin`: they take a connection, and give it back themselves. Nobody
gets one into their hands, so nobody can forget to give it back, also not after an error.

`none` is new here: there was no connection, so **nothing was done**, and one may ask again. After `lost` and `unknown` nobody knows. -/

@[expose] public section
namespace Tsunagi.postgres

/-- Where the server is, and who we are there. -/
structure Server where
  place : Where
  user : String
  database : String
  password : String := ""
  /-- How many connections there may be at once, at most 100. Who wants one more waits. -/
  most : Nat := 10
  /-- How many bytes an answer may have, see `postgres.limitAnswers`. -/
  answer : Nat := 16777216
  /-- Settings of PostgreSQL that every connection begins with, such as `[("statement_timeout", "5000"), ("application_name", "shop")]`. A wrong one
  is noticed only when a connection is made: then there is `none`. -/
  settings : Settings := []

abbrev MaybeServer := Option Server
tsu cell server : MaybeServer := none

/-! A connection that nobody uses is with a task of its own, which waits until somebody wants it. So what lies in the cell is only where these tasks can be reached. -/

tsu queue handed of ready most 1
tsu queue wishes of handed.to most 1
abbrev Holders := List To
/-- What somebody in the line is told when it is their turn. `here`: a connection lies in their inbox already. `make`: there is a place for a new one. -/
inductive Turn where | here | make
tsu queue turns of Turn most 1

/-- before all else, and once. It does not connect yet -/
tsu function setUpPool (server_ : Server) -> ok writes server := ok (some server_)

tsu function itsOwn -> ok (place : Where, user : text, database : text, password : text, settings : Settings, most : nat) | bad (why : text) reads server :=
  match server with | none => bad "postgres.setUpPool was not called" | some s => ok s.place s.user s.database s.password s.settings s.answer
/-! Whoever finds no connection stands in the line with two inboxes of their own, and sleeps. Whoever has one to give away gives it to the first in the line, and wakes nobody else. So they are served as they came, and it costs the same however many there are.

As long as somebody stands there, there are as many connections as there may be, and none of them is free: who comes in looks and stands there in one step, and so does who gives back. -/

structure Waiter where
  conn : To
  turn : To
structure Line where
  next : Nat := 0
  waiting : Std.TreeMap Nat Waiter := ∅
  /-- How many connections there are, idle ones and used ones, and those that are just being made. -/
  connections : Nat := 0
  /-- Who has one that nobody uses. The last one comes first, so that what is not needed stays idle. -/
  free : Holders := []
tsu cell line : Line := {}
/-- The first one, and the line without them. -/
def Line.first (line : Line) : Option (Waiter × Line) := line.waiting.minEntry?.map fun (ticket, w) => (w, { line with waiting := line.waiting.erase ticket })

/-- `lies`: somebody has one that is free. `make`: there is a place for a new one, and it is ours now -/
tsu update look_ -> lies (holder : wishes.to) | make | full | bad (why : text) of line reads server :=
  match server, line.free with
  | none, _ => bad "postgres.setUpPool was not called" line
  | _, holder :: free => lies holder { line with free }
  | some s, [] => if line.connections < min s.most 100 then make { line with connections := line.connections + 1 } else full line
/-- the same, but who finds nothing stands in the line -/
tsu update comeIn (conn : handed.to, turn : turns.to) -> lies (holder : wishes.to) | make | stands (ticket : nat) | bad (why : text) of line reads server :=
  match server, line.free with
  | none, _ => bad "postgres.setUpPool was not called" line
  | _, holder :: free => lies holder { line with free }
  | some s, [] =>
    if line.connections < min s.most 100 then make { line with connections := line.connections + 1 }
    else stands line.next { line with next := line.next + 1, waiting := line.waiting.insert line.next ⟨conn, turn⟩ }
/-- `comes`: somebody has just called us, so there is a letter soon -/
tsu update goOut (ticket : nat) -> ok (why : text) | comes of line :=
  if line.waiting.contains ticket then ok "all connections to the database are in use" { line with waiting := line.waiting.erase ticket } else comes line
/-- for a connection that comes back: who gets it, or if nobody waits, it lies with `holder` -/
tsu update comesBack (holder : wishes.to) -> waits (conn : handed.to, turn : turns.to) | lies of line :=
  match line.first with | some (w, rest) => waits w.conn w.turn rest | none => lies { line with free := holder :: line.free }
/-- for a connection that is closed: who gets its place, or there is one less -/
tsu update oneLess -> waits (turn : turns.to) | ok of line :=
  match line.first with | some (w, rest) => waits w.turn rest | none => ok { line with connections := line.connections - 1 }
tsu function here_ -> ok (turn : Turn) := ok .here
tsu function make_ -> ok (turn : Turn) := ok .make
tsu function which_ (turn : Turn) -> here | make := match turn with | .here => here | .make => make

/-! The next ones are for the parts below, and not for programs. -/

/-- one is closed, so another may be made -/
tsu part poolLess -> done
  oneLess
    | ok => return done
    | waits => make_ turn=what
  turns.send to=turn data=what
    -- Who stands in the line keeps the inbox until the letter is there.
    | ok | full | gone => return done
/-- has a connection until somebody wants it -/
tsu part holder (conn : ready, inbox : wishes.inbox) -> done
  wishes.receive data=to
  wishes.close
  handed.send it=conn
    | ok => return done
    -- This does not happen, as whoever asks waits for it.
    | full | gone => postgres.close; poolLess; return done
tsu part poolGive (conn : ready) -> done
  wishes.open to=mine
  comesBack holder=mine conn=there
    | lies => holder.spawn; return done
    | waits => wishes.close
  handed.send it=conn to=there
    -- Nor does this.
    | full | gone => postgres.close; make_ turn=what
    | ok => here_ turn=what
  turns.send to=turn data=what
    | ok | full | gone => return done

tsu function usedBefore -> ok (old : Bool) := ok true
tsu function justMade -> ok (old : Bool) := ok false
tsu function wasOld (old : Bool) -> yes | no := if old then yes else no
/-- makes one. There is a place for it -/
tsu part poolMake (wait : nat) -> ok (conn : ready) | none (why : text)
  itsOwn
    | bad => poolLess; return none
  postgresDoor.go seconds=wait
    | failed => poolLess; return none
  agreeWith seconds=wait
    | refused => poolLess; whyOf; return none
    | failed => poolLess; return none
  postgres.limitAnswers
  return ok
/-- gets the one that `holder` has -/
tsu part poolFetch (holder : wishes.to) -> ok (conn : ready) | no
  handed.open to=mine
  wishes.send to=holder data=mine
    -- This does not happen: each of them is asked once.
    | full | gone => handed.close; return no
  handed.receive it=conn
  handed.close
  return ok
/-- stands in the line until `deadline` -/
tsu part poolWait (deadline : time) -> here (conn : ready) | lies (holder : wishes.to) | make | none (why : text)
  handed.open inbox=box to=conn
  turns.open inbox=calls to=turn
  comeIn
    | bad => handed.close inbox=box; turns.close inbox=calls; return none
    | lies => handed.close inbox=box; turns.close inbox=calls; return lies
    | make => handed.close inbox=box; turns.close inbox=calls; return make
    | stands =>
  turns.receiveBy inbox=calls data=turn
    | got =>
    | late => goOut
        | ok => handed.close inbox=box; turns.close inbox=calls; return none
        | comes => turns.receive inbox=calls data=turn
  turns.close inbox=calls
  which_
    | make => handed.close inbox=box; return make
    | here =>
  handed.receive inbox=box it=conn
  handed.close inbox=box
  return here
/-- `old`: it was used before, so it may have broken without anybody knowing -/
tsu part poolTake (wait : nat) -> ok (conn : ready, old : Bool) | none (why : text)
  after seconds=wait
  repeat
    look_
      | bad => return none
      | make => break
      | lies => poolFetch
          | no => break
      | full => poolWait
          | none => return none
          | make => break
          | here =>
          | lies => poolFetch
              | no => break
    postgres.look
      -- Its place is still ours.
      | gone => break
      | ok => usedBefore; return ok
  poolMake
    | none => return none
  justMade
  return ok

/-- a connection to the server of the pool that listens, see `postgres.listen`. It is one of its own, does not go back to the pool, and is not counted there. `seconds` is for connecting, for the agreement, and once more -/
tsu part poolListen (channels : texts, seconds : nat) -> ok (conn : listening) | none (why : text)
  itsOwn
    | bad => return none
  postgresDoor.go
    | failed => return none
  agreeWith
    | refused => whyOf; return none
    | failed => return none
  postgres.limitAnswers
  postgres.listen
    | lost => return none
    | refused => whyOf; postgres.close; return none
  return ok

/-- asks one thing outside of a transaction, see `postgres.query`. `seconds` is also for waiting until a connection is free, and for connecting -/
tsu part poolQuery (sql : Sql, seconds : nat) -> rows (rows : Rows) | refused (problem : Problem) | none (why : text) | lost (why : text)
  poolTake wait=seconds
    | none => return none
  postgres.query
    | lost => poolLess; return lost
    | refused => poolGive; return refused
  poolGive
  return rows

/-- In a transaction. The connection goes back when it ends. -/
tsu state pooled of connection with session : Session
/-- In a transaction in which something was refused, so there is only `poolUndo`. -/
tsu state pooledSpoilt of connection with session : Session

/-- begins a transaction. If a connection from before turns out to be broken, it takes another: nothing was asked yet. `seconds` is as in `query` -/
tsu part poolBegin (seconds : nat) -> ok (conn : pooled) | none (why : text)
  after
  repeat
    poolTake wait=seconds
      | none => return none
    postgres.begin
      | ok => begun.open it=conn; pooled.make it=conn; return ok
      | lost =>
        poolLess
        wasOld
          | no => return none
        isOver
          | yes => return none
          | no => continue

/-- begins a transaction with its first question, see `postgres.beginWith`. `none`: there was no connection, or it broke before that -/
tsu part poolBeginWith (sql : Sql, seconds : nat) -> rows (conn : pooled, rows : Rows) | refused (conn : pooledSpoilt, problem : Problem) | none (why : text) | lost (why : text)
  after
  repeat
    poolTake wait=seconds
      | none => return none
    postgres.beginWith
      | rows => begun.open it=conn; pooled.make it=conn; return rows
      | refused => spoilt.open it=conn; pooledSpoilt.make it=conn; return refused
      | lost => poolLess; return lost
      | none =>
        poolLess
        wasOld
          | no => return none
        isOver
          | yes => return none
          | no => continue

/-- asks one thing in a transaction, see `postgres.queryIn` -/
tsu part poolQueryIn (conn : pooled, sql : Sql, seconds : nat) -> rows (conn : pooled, rows : Rows) | refused (conn : pooledSpoilt, problem : Problem) | lost (why : text)
  pooled.open it=conn
  begun.make it=conn
  postgres.queryIn
    | lost => poolLess; return lost
    | refused => spoilt.open it=conn; pooledSpoilt.make it=conn; return refused
  begun.open it=conn
  pooled.make it=conn
  return rows

/-- sets a mark, see `postgres.mark` -/
tsu part poolMark (conn : pooled, seconds : nat) -> ok (conn : pooled) | lost (why : text)
  pooled.open it=conn
  begun.make it=conn
  postgres.mark
    | lost => poolLess; return lost
  begun.open it=conn
  pooled.make it=conn
  return ok
/-- takes the mark away, see `postgres.unmark` -/
tsu part poolUnmark (conn : pooled, seconds : nat) -> ok (conn : pooled) | lost (why : text)
  pooled.open it=conn
  begun.make it=conn
  postgres.unmark
    | lost => poolLess; return lost
  begun.open it=conn
  pooled.make it=conn
  return ok
/-- takes back all since the mark, see `postgres.undoToMark` -/
tsu part poolUndoToMark (conn : pooledSpoilt, seconds : nat) -> ok (conn : pooled) | lost (why : text)
  pooledSpoilt.open it=conn
  spoilt.make it=conn
  postgres.undoToMark
    | lost => poolLess; return lost
  begun.open it=conn
  pooled.make it=conn
  return ok

/-- keeps all of the transaction, see `postgres.commit`. `unknown`: nobody knows whether it is kept -/
tsu part poolCommit (conn : pooled, seconds : nat) -> ok | refused (problem : Problem) | unknown (why : text)
  pooled.open it=conn
  begun.make it=conn
  postgres.commit
    | unknown => poolLess; return unknown
    | refused => poolGive; return refused
  poolGive
  return ok

/-- keeps nothing of the transaction. That is so in any case, so there is no other outcome -/
tsu part poolRollback (conn : pooled, seconds : nat) -> done
  pooled.open it=conn
  begun.make it=conn
  postgres.rollback
    | lost => poolLess; return done
  poolGive
  return done
/-- the same for a transaction in which something was refused -/
tsu part poolUndo (conn : pooledSpoilt, seconds : nat) -> done
  pooledSpoilt.open it=conn
  spoilt.make it=conn
  postgres.undo
    | lost => poolLess; return done
  poolGive
  return done

end Tsunagi.postgres
