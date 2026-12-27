module
public import TsunagiPostgres.Pool
/-! Which database a program takes: `DATABASE` is a socket such as `/run/postgresql/.s.PGSQL.5432` or an address such as `127.0.0.1:5432`, and `PGUSER`, `PGDATABASE` and perhaps `PGPASSWORD` are as for `psql`. An address must be of this computer, as nothing is hidden on the way: over TLS a program makes its `postgres.Server` itself. -/

@[expose] public section
namespace Tsunagi.postgresSettings

tsu function serverOf (outside : outside, where_ : text, user : text, database : text, password : text, most : nat, answer : nat) -> ok (server_ : postgres.Server) | bad (why : text) :=
  let server (place : postgres.Where) : postgres.Server := { place, user, database, password, most, answer }
  match Address.read where_, Place.of outside where_.toUTF8 with
  | some a, _ => ok (server (.here a))
  | none, some p => if where_.startsWith "/" then ok (server (.socket p)) else bad "DATABASE is neither a socket nor an address"
  | none, none => bad "DATABASE is neither a socket nor an address"
tsu function noText -> ok (password : text) := ok ""
tsu function unset -> ok (why : text) := ok "DATABASE, PGUSER and PGDATABASE must be set"

/-- sets up the pool of `postgres`, without asking the database yet. `most`: how many connections, `answer`: how many bytes an answer may have, see `postgres.Server` -/
tsu part setUp (outside : outside, most : nat, answer : nat) -> ok | failed (why : text)
  environment name="DATABASE" text=where_
    | missing => unset; return failed
  environment name="PGUSER" text=user
    | missing => unset; return failed
  environment name="PGDATABASE" text=database
    | missing => unset; return failed
  environment name="PGPASSWORD" text=password
    | missing => noText
  serverOf
    | bad => return failed
  postgres.setUpPool
  return ok

end Tsunagi.postgresSettings
