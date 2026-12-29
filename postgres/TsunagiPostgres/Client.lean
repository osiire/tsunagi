module
public import Tsunagi.Net
public import TsunagiPostgres.Login
public import TsunagiPostgres.Sql
/-! Questions, answers and transactions. A connection is `ready`, or `begun` while a transaction is open, or `spoilt` if something in it went
wrong. What cannot be done in a state does not build, and a transaction that was begun cannot be forgotten.

After `lost` the connection is closed. If it breaks, or the server does not answer in time, nobody knows whether the server has still done
what it was asked. For `commit` this is called `unknown`.

`seconds` is for sending each piece, and then once for the whole answer. If they are over, the server may still work on it for a while.

All goes through `net`, and how a connection is made is in `Connect.lean`. -/

@[expose] public section
namespace Tsunagi.postgres

/-- It can be asked; there is no transaction. -/
tsu state ready of connection with session : Session
/-- In a transaction, which only `commit` and `rollback` end. -/
tsu state begun of connection with session : Session
/-- In a transaction in which something was refused. PostgreSQL does nothing more in it, so there is only `undo`. -/
tsu state spoilt of connection with session : Session

tsu function helloOf (user : text, database : text, settings : Settings) -> ok (data : bytes, login : Login) | bad (why : text) :=
  match hello user database settings with | .ok b => ok b {} | .error why => bad why
tsu function noSettings -> ok (settings : Settings) := ok []
tsu function nonceOf (data : bytes) -> ok (nonce : text) := ok (base64.encode data)
tsu function stepOf (login : Login, password : text, nonce : text, data : bytes)
    -> more (login : Login) | say (login : Login, data : bytes) | done (rest : bytes) | refused (problem : Problem) | bad (why : text) :=
  match login.step password nonce data with
  | .more l => more l
  | .send l b => say l b
  | .ready b => done b
  | .refused p => refused p
  | .bad s => bad s
tsu function newSession (rest : bytes) -> ok (session : Session) := ok { rest }
tsu function nothing -> ok (data : bytes) := ok .empty
tsu function textOf (why : reason) -> ok (why : text) := ok why.text
tsu function wentAway -> ok (why : text) := ok "the server has ended the connection"
tsu function tooSlow -> ok (why : text) := ok "the server has not answered in time"

/-- `agree` with settings of PostgreSQL for this connection -/
tsu part agreeWith (conn : connection, user : text, database : text, password : text, settings : Settings, seconds : nat)
    -> ok (conn : ready) | refused (problem : Problem) | failed (why : text)
  helloOf
    | bad => close it=conn; return failed
  random size=18 data=number
    | err => close it=conn; textOf; return failed
  nonceOf data=number
  after
  net.sendAll
    | failed => close it=conn; textOf; return failed
  nothing
  repeat
    stepOf
      | done => newSession; ready.make it=conn; return ok
      | refused => close it=conn; return refused
      | bad => close it=conn; return failed
      | say =>
        net.sendAll
          | failed => close it=conn; textOf; return failed
        nothing
        continue
      | more =>
        isOver
          | yes => close it=conn; tooSlow; return failed
        net.receiveBy most=65536
          | got => continue
          | eof => close it=conn; wentAway; return failed
          | late => close it=conn; tooSlow; return failed
          | failed => close it=conn; textOf; return failed

/-- says who we are on a new connection. **It does not ask where the connection goes**, so better take `connect` or
`connectLocal`. `seconds` is for all of it -/
tsu part agree (conn : connection, user : text, database : text, password : text, seconds : nat)
    -> ok (conn : ready) | refused (problem : Problem) | failed (why : text)
  noSettings
  agreeWith
    | refused => return refused
    | failed => return failed
  return ok

/-- How the log shows a value: all of it, or the first 10000 bytes and how many there are. A few long ones could else take the room of all other lines. -/
def Value.logged (v : Value) : Tsunagi.json.Value := match v.written with
  | some b => if b.size > 10000 then .text s!"{String.fromUTF8Lossy (b.extract 0 10000)}... ({b.size} bytes)" else whole v
  | none => .null
where whole : Value → Tsunagi.json.Value
  | .null => .null
  | .text s => .text s
  | .nat n => .int n
  | .int n => .int n
  | .bool b => .bool b
  | .bytes b => .text ("\\x" ++ hex.text b)
  | .list l => .list (l.map whole)
/-- What the server is asked, for the log. -/
structure Asked where
  sql : String
  values : Values := []
instance : log.Spread Asked := ⟨fun a => ("sql", .text a.sql) :: if a.values.isEmpty then [] else [("values", .list (a.values.map Value.logged))]⟩
/-- With `level postgres = debug` in `.log.conf` there is a line for all that the server is asked, just before it is sent. It has the text with `$1` and so on, and what these stand for. **So what is secret in a question is in the log then.** -/
tsu log asks debug "asks the database" (said : Asked)
/-- `said`: what `data` asks, for the log -/
tsu function questionOf (sql : Sql) -> ok (data : bytes, said : Asked) | bad (problem : Problem) :=
  let text := sql.text; let values := sql.values; match question text values with | .ok b => ok b { sql := text, values } | .error p => bad p
tsu function word (sql : text) -> ok (data : bytes, said : Asked) := match question sql [] with | .ok b => ok b { sql } | .error _ => ok .empty { sql }
tsu function noAnswer (session : Session) -> ok (answer : Answer, data : bytes) := ok { most := session.most, heard := session.heard } session.rest
/-- `idle` and `inside`: whether there is a transaction now -/
tsu function answerIn (answer : Answer, data : bytes)
    -> more (answer : Answer) | idle (session : Session, rows : Rows) | inside (session : Session, rows : Rows) | refused (session : Session, problem : Problem)
    | spoilt (session : Session, problem : Problem) | bad (why : text) :=
  match answer.read data with
  | .more a => more a
  | .whole session .idle (.ok rows) => idle session rows
  | .whole session .inside (.ok rows) => inside session rows
  | .whole session .idle (.error p) => refused session p
  | .whole session .failed (.error p) => spoilt session p
  | .whole _ _ _ => bad "the server does not say rightly how it stands with the transaction"
  | .bad why => bad why
/-- The last that the server has said may tell why it went away. -/
tsu function lastWords (answer : Answer) -> ok (why : text) :=
  ok (match answer.problem with | some p => s!"the server has ended the connection: {p.text}" | none => "the server has ended the connection")
tsu function lastWordsOr (answer : Answer, why : reason) -> ok (why : text) :=
  ok (match answer.problem with | some p => s!"the server has ended the connection: {p.text}" | none => why.text)

/-- the whole answer to one question that was sent; `lost`: the connection is closed -/
tsu part hear (conn : connection, session : Session, seconds : nat)
    -> idle (conn : connection, session : Session, rows : Rows) | inside (conn : connection, session : Session, rows : Rows)
    | refused (conn : connection, session : Session, problem : Problem) | spoilt (conn : connection, session : Session, problem : Problem) | lost (why : text)
  after
  noAnswer
  repeat
    answerIn
      | idle => return idle
      | inside => return inside
      | refused => return refused
      | spoilt => return spoilt
      | bad => close it=conn; return lost
      | more =>
        isOver
          | yes => close it=conn; tooSlow; return lost
        net.receiveBy most=65536
          | got => continue
          | eof => close it=conn; lastWords; return lost
          | late => close it=conn; tooSlow; return lost
          | failed => close it=conn; lastWordsOr; return lost

/-- one question, which is in `data`, and its whole answer. All that is asked goes through here, so all of it is logged -/
tsu part exchange (conn : connection, session : Session, data : bytes, said : Asked, seconds : nat)
    -> idle (conn : connection, session : Session, rows : Rows) | inside (conn : connection, session : Session, rows : Rows)
    | refused (conn : connection, session : Session, problem : Problem) | spoilt (conn : connection, session : Session, problem : Problem) | lost (why : text)
  asks
  net.sendAll
    | failed => close it=conn; textOf; return lost
  hear
    | idle => return idle
    | inside => return inside
    | refused => return refused
    | spoilt => return spoilt
    | lost => return lost

tsu function outOfStep -> ok (why : text) := ok "a transaction was begun or ended with a question; there is `begin`, `commit` and `rollback` for that"
tsu function whyOf (problem : Problem) -> ok (why : text) := ok problem.text

/-- asks one thing outside of a transaction. A function of yours makes `sql`, with `sql!".."`. What it changes is saved at once -/
tsu part query (conn : ready, sql : Sql, seconds : nat) -> rows (conn : ready, rows : Rows) | refused (conn : ready, problem : Problem) | lost (why : text)
  questionOf
    | bad => return refused
  ready.open it=conn
  exchange
    | lost => return lost
    | inside | spoilt => close it=conn; outOfStep; return lost
    | refused => ready.make it=conn; return refused
    | idle => ready.make it=conn; return rows

/-- begins a transaction -/
tsu part begin (conn : ready, seconds : nat) -> ok (conn : begun) | lost (why : text)
  word sql="BEGIN"
  ready.open it=conn
  exchange
    | lost => return lost
    | idle => close it=conn; outOfStep; return lost
    | refused | spoilt => close it=conn; whyOf; return lost
    | inside => begun.make it=conn; return ok

tsu function same (problem : Problem) -> ok (problem : Problem) := ok problem
/-- asks one thing in a transaction. After `refused` nothing of the transaction can be kept -/
tsu part queryIn (conn : begun, sql : Sql, seconds : nat) -> rows (conn : begun, rows : Rows) | refused (conn : spoilt, problem : Problem) | lost (why : text)
  begun.open it=conn
  questionOf
    | bad => spoilt.make it=conn; return refused
  exchange
    | lost => return lost
    | idle | refused => close it=conn; outOfStep; return lost
    | spoilt => spoilt.make it=conn; return refused
    | inside => begun.make it=conn; return rows

/-- PostgreSQL can also answer `COMMIT` with `ROLLBACK`. -/
tsu function kept (rows : Rows) -> yes | no (problem : Problem) :=
  if rows.tag == "COMMIT" then yes else no { message := s!"the server has answered COMMIT with {rows.tag}" }
/-- ends the transaction, and keeps all of it. `refused`: nothing is kept. `unknown`: the connection broke, and nobody knows which of the two it is -/
tsu part commit (conn : begun, seconds : nat) -> ok (conn : ready) | refused (conn : ready, problem : Problem) | unknown (why : text)
  word sql="COMMIT"
  begun.open it=conn
  exchange
    | lost => return unknown
    | inside | spoilt => close it=conn; outOfStep; return unknown
    | refused => ready.make it=conn; return refused
    | idle => ready.make it=conn
  kept
    | no => return refused
  return ok

tsu part goBack (conn : connection, session : Session, seconds : nat) -> ok (conn : ready) | lost (why : text)
  word sql="ROLLBACK"
  exchange
    | lost => return lost
    | inside => close it=conn; outOfStep; return lost
    | refused | spoilt => close it=conn; whyOf; return lost
    | idle => ready.make it=conn; return ok
/-- ends the transaction, and keeps nothing of it. Nothing is kept after `lost` either -/
tsu part rollback (conn : begun, seconds : nat) -> ok (conn : ready) | lost (why : text)
  begun.open it=conn
  goBack
    | lost => return lost
  return ok
/-- the same for a transaction in which something was refused -/
tsu part undo (conn : spoilt, seconds : nat) -> ok (conn : ready) | lost (why : text)
  spoilt.open it=conn
  goBack
    | lost => return lost
  return ok

/-! A mark in a transaction: if something is refused after it, what was before it can still be kept. There is one at a time. -/

tsu part marking (conn : begun, sql : text, seconds : nat) -> ok (conn : begun) | lost (why : text)
  word
  begun.open it=conn
  exchange
    | lost => return lost
    | idle => close it=conn; outOfStep; return lost
    | refused | spoilt => close it=conn; whyOf; return lost
    | inside => begun.make it=conn; return ok
/-- sets the mark -/
tsu part mark (conn : begun, seconds : nat) -> ok (conn : begun) | lost (why : text)
  marking sql="SAVEPOINT tsunagi_mark"
    | lost => return lost
  return ok
/-- takes the mark away, and keeps what came after it as a part of the transaction. Without a mark the connection is `lost` -/
tsu part unmark (conn : begun, seconds : nat) -> ok (conn : begun) | lost (why : text)
  marking sql="RELEASE SAVEPOINT tsunagi_mark"
    | lost => return lost
  return ok
/-- after something was refused: takes back all since the mark, and the mark too, and the transaction goes on. Without a mark the connection is `lost` -/
tsu part undoToMark (conn : spoilt, seconds : nat) -> ok (conn : begun) | lost (why : text)
  word sql="ROLLBACK TO SAVEPOINT tsunagi_mark"
  spoilt.open it=conn
  exchange
    | lost => return lost
    | idle => close it=conn; outOfStep; return lost
    | refused | spoilt => close it=conn; whyOf; return lost
    | inside => begun.make it=conn
  unmark
    | lost => return lost
  return ok

tsu function beginning (sql : Sql) -> ok (data : bytes, said : Asked) | bad (problem : Problem) :=
  let text := sql.text; let values := sql.values; match question "BEGIN" [], question text values with | .ok a, .ok b => ok (a ++ b) { sql := "BEGIN; " ++ text, values } | .error p, _ | _, .error p => bad p
/-- `begin` and then `queryIn`, but both are sent at once, so it takes no longer than one of them.
`none`: it broke before it had begun. Nothing is kept after `lost` either -/
tsu part beginWith (conn : ready, sql : Sql, seconds : nat)
    -> rows (conn : begun, rows : Rows) | refused (conn : spoilt, problem : Problem) | none (why : text) | lost (why : text)
  ready.open it=conn
  beginning
    -- Nothing was sent. `ROLLBACK` is answered in the same way if nothing has begun.
    | bad => spoilt.make it=conn; return refused
  exchange
    | lost => return none
    | idle => close it=conn; outOfStep; return none
    | refused | spoilt => close it=conn; whyOf; return none
    | inside => hear
        | lost => return lost
        | idle | refused => close it=conn; outOfStep; return lost
        | inside => begun.make it=conn; return rows
        | spoilt => spoilt.make it=conn; return refused

tsu function limited (session : Session, most : nat) -> ok (session : Session) := ok { session with most }
/-- from now on, an answer on this connection may have `most` bytes, counted as the server sends it; at first it is 16777216 (16 MB). With a longer one the connection is `lost`. All of an answer is kept in memory -/
tsu part limitAnswers (conn : ready, most : nat) -> ok (conn : ready)
  ready.open it=conn
  limited
  ready.make it=conn
  return ok

/-- What came unasked: `bad` if the server has said that it goes away, or if it is no end of it. -/
def quiet (b : ByteArray) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, i => match take b i 65536 with
      | .part => true
      | .message kind _ next => (kind == 0x4e || kind == 0x53 || kind == 0x41) && go fuel next
      | _ => false
  b.size < 262144 && go (b.size / 5 + 1) 0
tsu function unasked (session : Session, data : bytes) -> ok (session : Session) | bad :=
  let rest := session.rest ++ data; if quiet rest then ok { session with rest } else bad
/-- whether a connection that was not used for a while is still there. It asks nothing, but looks whether the server has ended it: so it costs no time,
and it can still break at the next moment. `gone`: it is closed -/
tsu part look (conn : ready) -> ok (conn : ready) | gone
  ready.open it=conn
  after seconds=0
  repeat
    net.receiveBy most=65536
      | late => ready.make it=conn; return ok
      | eof | failed => close it=conn; return gone
      | got => unasked
          | bad => close it=conn; return gone
          | ok => continue

tsu function goodbye -> ok (data : bytes) := ok (message 0x58 .empty)
/-- says goodbye, and closes -/
tsu part close (conn : ready) -> closed
  ready.open it=conn
  goodbye
  net.sendAll seconds=1
    | failed => Tsunagi.close it=conn; return closed
  net.close
  return closed

end Tsunagi.postgres
