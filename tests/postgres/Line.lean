/-- `/40/5`: sleeps 40 ms in the database, and waits 5 s at most. The pool has `MOST` connections. -/
tsu function route (request : http.Request) -> ok (sql : postgres.Sql, seconds : nat) :=
  let l := (request.path.splitOn "/").map fun s => (s.toNat?).getD 0
  ok sql!"select pg_sleep({l.getD 1 0}::bigint / 1000.0)::text" (l.getD 2 0)
tsu function said (text : text) -> ok (answer : http.Answer) := ok (.text text)
tsu function number (text : text) -> ok (most : nat) := ok ((text.toNat?).getD 1)
tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    route
    postgres.poolQuery
      | rows => said text="rows"
      | none => said text="none"
      | refused => said text="refused"
      | lost => said text="lost"
    http.reply seconds=10
      | over => return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main (outside : outside)
  environment name="MOST"
    | missing => exit status=8
  number
  postgresSettings.setUp answer=100000
    | failed => exit status=8
  net.listenOn port=PORT
    | failed => exit status=9
  repeat
    door.next most=100
      | over | failed => exit status=1
    guest.spawn
