/-! One letter for each connection: `q` asks, `t` makes a transaction, `b` one that is refused, `r` one that is given up, `s` asks and waits only a second. At most 3 connections to the database. -/
tsu function serverIn (text : text) -> ok (server_ : postgres.Server) | bad :=
  match Address.read text with | some a => ok { place := .here a, user := "u", database := "d", most := 3, settings := [("statement_timeout", "5000"), ("application_name", "pool")] } | none => bad
tsu function safely (text : text, trust : trust) -> ok (server_ : postgres.Server) | bad :=
  match Address.read text with | some a => ok { place := .secure "127.0.0.1" a.port.toNat a trust, user := "u", database := "d", most := 3, settings := [("statement_timeout", "5000"), ("application_name", "pool")] } | none => bad
tsu function bytesOf_ (pem : text) -> ok (data : bytes) := ok pem.toUTF8
tsu function letter (data : bytes) -> ask | transaction | refused | givenUp | short :=
  if data[0]! == 0x71 then ask else if data[0]! == 0x73 then short else if data[0]! == 0x74 then transaction else if data[0]! == 0x62 then refused else givenUp
tsu function asked -> ok (sql : postgres.Sql, in_ : postgres.Sql, bad : postgres.Sql) := ok sql!"select" sql!"in" sql!"bad"
tsu function say (word : text, why : text) -> ok (data : bytes) := ok s!"{word} {why}".toUTF8
tsu function rowsText (rows : postgres.Rows) -> ok (why : text) := ok rows.tag
tsu function codeOf (problem : postgres.Problem) -> ok (why : text) := ok problem.code
namespace asker
tsu part work (data : bytes) -> done (data : bytes)
  asked
  letter
    | ask => postgres.poolQuery seconds=2
        | rows => rowsText; say word="rows"; return done
        | refused => codeOf; say word="refused"; return done
        | none => say word="none"; return done
        | lost => say word="lost"; return done
    | short => postgres.poolQuery seconds=1
        | rows => rowsText; say word="rows"; return done
        | refused => codeOf; say word="refused"; return done
        | none => say word="none"; return done
        | lost => say word="lost"; return done
    | transaction =>
      postgres.poolBegin seconds=2
        | none => say word="none"; return done
      postgres.poolQueryIn sql=in_ seconds=2
        | lost => say word="lost"; return done
        | refused => postgres.poolUndo seconds=2; codeOf; say word="refused"; return done
      postgres.poolCommit seconds=2
        | ok => say word="kept" why=""; return done
        | refused => codeOf; say word="refused"; return done
        | unknown => say word="unknown"; return done
    | refused =>
      postgres.poolBegin seconds=2
        | none => say word="none"; return done
      postgres.poolQueryIn sql=bad seconds=2
        | lost => say word="lost"; return done
        | refused => postgres.poolUndo seconds=2; codeOf; say word="refused"; return done
        | rows => postgres.poolRollback seconds=2; say word="wrong" why=""; return done
    | givenUp =>
      postgres.poolBegin seconds=2
        | none => say word="none"; return done
      postgres.poolRollback seconds=2
      say word="given up" why=""
      return done

/-- one client -/
tsu part client (conn : connection) -> done
  net.receiveSome seconds=5
    | eof | failed => close it=conn; return done
  work
  net.sendAll seconds=5
    | failed => close it=conn; return done
  net.close
  return done
end asker
tsu use asker as safeAsker with postgres as postgresTls

tsu function portIn (text : text) -> ok (port : nat) := ok (text.toNat?.getD 0)
tsu part listen_ -> ok (socket : listener) | failed
  environment name="PORT"
    | missing => return failed
  portIn
  net.listenOn
    | failed => return failed
  return ok
tsu part guest (conn : connection, seat : door.seat) -> done
  asker.client
  door.leave
  return done
tsu part safeGuest (conn : connection, seat : door.seat) -> done
  safeAsker.client
  door.leave
  return done
tsu main
  environment name="DATABASE"
    | missing => exit status=9
  environment name="TRUST" text=pem
    | missing =>
      serverIn
        | bad => exit status=9
      postgres.setUpPool
      listen_
        | failed => exit status=9
      repeat
        door.next most=100
          | over | failed => exit status=9
        guest.spawn
  bytesOf_
  trustIn
    | bad => exit status=9
  safely
    | bad => exit status=9
  postgresTls.setUpPool
  listen_
    | failed => exit status=9
  repeat
    door.next most=100
      | over | failed => exit status=9
    safeGuest.spawn
