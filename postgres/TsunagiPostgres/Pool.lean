module
public import TsunagiPostgres.Client
public import TsunagiPostgres.Listen
public import TsunagiPostgres.Door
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
/-- How many there are, idle ones and used ones, and those that are just being made. -/
tsu cell connections : nat := 0
tsu pool idle of ready most 100

/-- before all else, and once. It does not connect yet -/
tsu function setUpPool (server_ : Server) -> ok writes server := ok (some server_)

/-- Who waits for a connection is told with this number. If somebody else takes the same, the one or the other is only woken for nothing. -/
def bell : Nat := 5432_5432
tsu function theBell -> ok (key : nat) := ok bell
tsu function oneMore -> ok (place : Where, user : text, database : text, password : text, settings : Settings, most : nat) | full | bad (why : text) reads server writes connections :=
  match server with
  | none => bad "postgres.setUpPool was not called" connections
  | some s => if connections ≥ min s.most 100 then full connections else ok s.place s.user s.database s.password s.settings s.answer (connections + 1)
tsu function oneLess -> ok writes connections := ok (connections - 1)
tsu function noneFree -> ok (why : text) := ok "all connections to the database are in use"

/-! The next three are for the parts below, and not for programs. -/

/-- one is closed, so another may be made -/
tsu part poolLess -> done
  oneLess
  theBell
  tell
  return done
tsu part poolGive (conn : ready) -> done
  theBell
  idle.put it=conn
    | full =>
      postgres.close
      poolLess
      return done
  tell
  return done

tsu function usedBefore -> ok (old : Bool) := ok true
tsu function justMade -> ok (old : Bool) := ok false
tsu function wasOld (old : Bool) -> yes | no := if old then yes else no
/-- `old`: it was used before, so it may have broken without anybody knowing -/
tsu part poolTake (wait : nat) -> ok (conn : ready, old : Bool) | none (why : text)
  after seconds=wait
  theBell
  repeat
    idle.take it=conn
      | ok => postgres.look
          | gone => poolLess; continue
          | ok => usedBefore; return ok
      | none =>
        oneMore
          | bad => return none
          | full =>
            isOver
              | yes => noneFree; return none
            waitTold
              | told | timeout => continue
        postgresDoor.go seconds=wait
          | failed => poolLess; return none
        agreeWith seconds=wait
          | refused => poolLess; whyOf; return none
          | failed => poolLess; return none
        postgres.limitAnswers
        justMade
        return ok

tsu function itsOwn -> ok (place : Where, user : text, database : text, password : text, settings : Settings, most : nat) | bad (why : text) reads server :=
  match server with | none => bad "postgres.setUpPool was not called" | some s => ok s.place s.user s.database s.password s.settings s.answer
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
tsu part poolQuery (sql : text, values : Values, seconds : nat) -> rows (rows : Rows) | refused (problem : Problem) | none (why : text) | lost (why : text)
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
tsu part poolBeginWith (sql : text, values : Values, seconds : nat) -> rows (conn : pooled, rows : Rows) | refused (conn : pooledSpoilt, problem : Problem) | none (why : text) | lost (why : text)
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
tsu part poolQueryIn (conn : pooled, sql : text, values : Values, seconds : nat) -> rows (conn : pooled, rows : Rows) | refused (conn : pooledSpoilt, problem : Problem) | lost (why : text)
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
