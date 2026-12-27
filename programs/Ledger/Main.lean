module
public import Tsunagi
public import TsunagiPostgres
public import TsunagiPostgres.Tls
/-! Accounts in PostgreSQL: `ledger open NAME AMOUNT`, `ledger move FROM TO AMOUNT` and `ledger list`. A move changes two rows, and both or
none are kept. `DATABASE` is a socket such as `/run/postgresql/.s.PGSQL.5432`, or an address of this computer such as `127.0.0.1:5432`. If `PGSSLROOTCERT`
names a file with certificates to trust, then it goes over TLS, and `DATABASE` can be any computer, such as `db.example.com:5432`.
`PGUSER`, `PGDATABASE` and `PGPASSWORD` say the rest. The status is 0 if it is done, 1 if not, and 2 if nobody knows. -/

@[expose] public section
open Tsunagi

def usage_ : String := "ledger open NAME AMOUNT | move FROM TO AMOUNT | list\n"
tsu function wanted (arguments : texts) -> open_ (name : text, amount : nat) | move (name : text, to : text, amount : nat) | list | wrong (text : text) :=
  match arguments with
  | ["open", name, n] => match n.toNat? with | some n => open_ name n | none => wrong usage_
  | ["move", a, b, n] => match n.toNat? with | some n => move a b n | none => wrong usage_
  | ["list"] => list
  | _ => wrong usage_

tsu function table -> ok (sql : text, values : postgres.Values) :=
  ok "create table if not exists account (name text primary key, amount bigint not null constraint enough check (amount >= 0))" []
tsu function opening (name : text, amount : nat) -> ok (sql : text, values : postgres.Values) := ok "insert into account values ($1, $2)" [.text name, .nat amount]
def changeBy (name : String) (amount : Int) : postgres.Values := [.text name, .int amount]
/-- Both changes, that of the name which comes first before the other: else a move from A to B and one from B to A could wait for each other. -/
tsu function changes (name : text, to : text, amount : nat) -> ok (sql : text, first : postgres.Values, second : postgres.Values) :=
  let less := changeBy name (-amount); let more := changeBy to amount
  let sql := "update account set amount = amount + $2 where name = $1"
  if name ≤ to then ok sql less more else ok sql more less
tsu function listing -> ok (sql : text, values : postgres.Values) := ok "select name, amount from account order by name" []

tsu function oneRow (rows : postgres.Rows) -> yes | no := if rows.count == 1 then yes else no
tsu function show_ (rows : postgres.Rows) -> ok (text : text) | bad :=
  match rows.all fun row => do let name : String ← row.get 0; let amount : Nat ← row.get 1; return s!"{name} {amount}\n" with
  | some l => ok (String.join l)
  | none => bad
tsu function line (why : text) -> ok (text : text) := ok (why ++ "\n")
tsu function because (problem : postgres.Problem) -> ok (text : text) := ok (if problem.constraint == "enough" then "there is not so much\n" else problem.text ++ "\n")

tsu function noAccount -> ok (text : text) := ok "there is no such account\n"

tsu function nothing -> ok (text : text) := ok ""
tsu function notOurs -> ok (text : text) := ok "the table is not ours\n"

/-! What needs a connection. Below it is there once more, for one over TLS. -/
namespace bank

/-- One of the two changes; `no`: there is no such account, or not so much in it, and nothing was kept. -/
tsu part changeOne (conn : postgres.begun, sql : text, values : postgres.Values) -> done (conn : postgres.begun) | no (conn : postgres.ready, text : text) | lost (why : text)
  postgres.queryIn seconds=10
    | lost => return lost
    | refused =>
      because
      postgres.undo seconds=10
        | lost => return lost
      return no
  oneRow
    | yes => return done
    | no =>
      postgres.rollback seconds=10
        | lost => return lost
      noAccount
      return no

/-- `unknown`: the connection broke while it was being kept. -/
tsu part transfer (conn : postgres.ready, name : text, to : text, amount : nat) -> done (conn : postgres.ready) | no (conn : postgres.ready, text : text) | lost (why : text) | unknown (why : text)
  postgres.begin seconds=10
    | lost => return lost
  changes
  changeOne values=first
    | no => return no
    | lost => return lost
  changeOne values=second
    | no => return no
    | lost => return lost
  postgres.commit seconds=10
    | refused => because; return no
    | unknown => return unknown
  return done

/-- all that is asked for, on a connection to the database, which is closed then -/
tsu part work (conn : postgres.ready, arguments : texts) -> good (text : text) | bad (text : text) | unknown (text : text)
  table
  postgres.query seconds=10
    | refused => because; postgres.close; return bad
    | lost => line; return bad
  wanted
    | wrong => postgres.close; return bad
    | open_ =>
      opening
      postgres.query seconds=10
        | refused => because; postgres.close; return bad
        | lost => line; return unknown
      postgres.close
      nothing
      return good
    | list =>
      listing
      postgres.query seconds=10
        | refused => because; postgres.close; return bad
        | lost => line; return bad
      postgres.close
      show_
        | bad => notOurs; return bad
      return good
    | move =>
      transfer
        | no => postgres.close; return bad
        | lost => line; return bad
        | unknown => line; return unknown
      postgres.close
      nothing
      return good

end bank
tsu use bank as safeBank with postgres as postgresTls

tsu function badPlace -> ok (text : text) := ok "DATABASE is neither an address nor a socket\n"
tsu function noText -> ok (password : text) := ok ""
tsu function nowhere -> ok (text : text) := ok "with PGSSLROOTCERT, DATABASE must be NAME:PORT\n"
tsu function noTrust -> ok (text : text) := ok "PGSSLROOTCERT names no file with certificates\n"
/-- `db.example.com:5432` or `[2001:db8::1]:5432` -/
tsu function hostIn (where_ : text) -> ok (host : text, port : nat) | bad :=
  let port := ((where_.splitOn ":").getLast?).getD ""
  let host := (where_.dropEnd (port.length + 1)).toString
  let host := if host.startsWith "[" && host.endsWith "]" then ((host.drop 1).dropEnd 1).toString else host
  match Linux.Ip.number port 65536 with | some n => if host.isEmpty then bad else ok host n | none => bad

tsu part connectAny (outside : outside, where_ : text, user : text, database : text, password : text) -> ok (conn : postgres.ready) | failed (text : text)
  address text=where_
    | bad =>
      placeOf text=where_
        | bad => badPlace; return failed
      postgres.connectLocal seconds=5
        | refused => because; return failed
        | failed => line; return failed
      return ok
  postgres.connect seconds=5
    | refused => because; return failed
    | failed => line; return failed
  return ok

tsu part connectSafely (outside : outside, file : text, where_ : text, user : text, database : text, password : text) -> ok (conn : postgresTls.ready) | failed (text : text)
  hostIn
    | bad => nowhere; return failed
  placeOf text=file
    | bad => noTrust; return failed
  loadFile
    | missing | err => noTrust; return failed
  trustIn
    | bad => noTrust; return failed
  dns.server
    | bad => nowhere; return failed
  postgresTls.connect seconds=5
    | refused => because; return failed
    | failed => line; return failed
  return ok

tsu main (outside : outside)
  arguments
    | err => exit status=1
  environment name="DATABASE" text=where_
    | missing => print text="DATABASE is not set\n"; exit status=1
  environment name="PGUSER" text=user
    | missing => print text="PGUSER is not set\n"; exit status=1
  environment name="PGDATABASE" text=database
    | missing => print text="PGDATABASE is not set\n"; exit status=1
  environment name="PGPASSWORD" text=password
    | missing => noText
  environment name="PGSSLROOTCERT" text=file
    | missing =>
      connectAny
        | failed => print; exit status=1
      bank.work
        | good => write
            | ok => exit status=0
            | err => exit status=1
        | bad => print; exit status=1
        | unknown => print; exit status=2
    | ok =>
      connectSafely
        | failed => print; exit status=1
      safeBank.work
        | good => write
            | ok => exit status=0
            | err => exit status=1
        | bad => print; exit status=1
        | unknown => print; exit status=2
