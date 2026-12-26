/-! One letter for each connection: `q` asks, `t` makes a transaction, `b` one that is refused, `r` one that is given up. At most 3 connections to the database. -/
tsu function serverIn (text : text) -> ok (server_ : postgres.Server) | bad :=
  match Address.read text with | some a => ok { place := .inr a, user := "u", database := "d", most := 3 } | none => bad
tsu function letter (data : bytes) -> ask | transaction | refused | givenUp :=
  if data[0]! == 0x71 then ask else if data[0]! == 0x74 then transaction else if data[0]! == 0x62 then refused else givenUp
tsu function noValues -> ok (values : postgres.Values) := ok []
tsu function say (word : text, why : text) -> ok (data : bytes) := ok s!"{word} {why}".toUTF8
tsu function rowsText (rows : postgres.Rows) -> ok (why : text) := ok rows.tag
tsu function codeOf (problem : postgres.Problem) -> ok (why : text) := ok problem.code
tsu part work (data : bytes) -> done (data : bytes)
  noValues
  letter
    | ask => postgres.poolQuery sql="select" seconds=2
        | rows => rowsText; say word="rows"; return done
        | refused => codeOf; say word="refused"; return done
        | none => say word="none"; return done
        | lost => say word="lost"; return done
    | transaction =>
      postgres.poolBegin seconds=2
        | none => say word="none"; return done
      postgres.poolQueryIn sql="in" seconds=2
        | lost => say word="lost"; return done
        | refused => postgres.poolUndo seconds=2; codeOf; say word="refused"; return done
      postgres.poolCommit seconds=2
        | ok => say word="kept" why=""; return done
        | refused => codeOf; say word="refused"; return done
        | unknown => say word="unknown"; return done
    | refused =>
      postgres.poolBegin seconds=2
        | none => say word="none"; return done
      postgres.poolQueryIn sql="bad" seconds=2
        | lost => say word="lost"; return done
        | refused => postgres.poolUndo seconds=2; codeOf; say word="refused"; return done
        | rows => postgres.poolRollback seconds=2; say word="wrong" why=""; return done
    | givenUp =>
      postgres.poolBegin seconds=2
        | none => say word="none"; return done
      postgres.poolRollback seconds=2
      say word="given up" why=""
      return done

tsu function portIn (text : text) -> ok (port : nat) := ok (text.toNat?.getD 0)
tsu main
  environment name="DATABASE"
    | missing => exit status=9
  serverIn
    | bad => exit status=9
  postgres.setUpPool
  environment name="PORT"
    | missing => exit status=9
  portIn
  net.listenOn
    | failed => exit status=9
  serve most=100
    | err => close it=socket; exit status=9
  net.receiveSome seconds=5
    | eof | failed => close it=conn; finish
  work
  net.sendAll seconds=5
    | failed => close it=conn; finish
  net.close
  finish
