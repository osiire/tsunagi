module
public import TsunagiPostgres.Pool
public import Tsunagi.Config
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

/-! ## The same from the settings of the program, see `Tsunagi/Config.lean` -/

/-- Where the database is: on this computer, as nothing is hidden on the way. -/
inductive Where
  | socket (path : String)
  | here (address : Address)
def Where.read (s : String) : Except String Where :=
  if s.startsWith "/" then .ok (.socket s) else match Address.read s with
  | some a => if postgres.onlyHere a.ip then .ok (.here a) else .error s!"{a.text} is another computer, and that needs TLS"
  | none => .error s!"'{s}' is neither a socket such as /run/postgresql/.s.PGSQL.5432 nor an address such as 127.0.0.1:5432"
instance : config.Setting Where := ⟨Where.read, fun | .socket p => some p | .here a => some a.text⟩

/-- For a field `database : postgresSettings.Config` in the settings of a program. For other values without a word in the file, `extends` it. -/
structure Config where
  /-- A socket such as /run/postgresql/.s.PGSQL.5432, or an address of this computer such as 127.0.0.1:5432. -/
  place : Where
  user : String
  /-- The name of the database. -/
  name : String
  /-- Not needed if PostgreSQL asks for none. -/
  password : Secret := ⟨""⟩
  /-- How many connections there may be at once, at most 100. -/
  most : Nat := 10
  /-- How large an answer may be. -/
  answer : Size := ⟨16777216⟩

/-- What cannot be seen in one setting alone, for `check`. -/
def Config.wrong (c : Config) : List String := if 1 ≤ c.most ∧ c.most ≤ 100 then [] else [s!"there can be 1 to 100 connections to the database, and not {c.most}"]
tsu function serverIn (outside : outside, config : Config) -> ok (server_ : postgres.Server) | bad (why : text) :=
  let server (place : postgres.Where) : postgres.Server := { place, user := config.user, database := config.name, password := config.password.reveal, most := config.most, answer := config.answer.bytes }
  match config.place with
  | .here a => ok (server (.here a))
  | .socket p => match Place.of outside p.toUTF8 with
    | some p => ok (server (.socket p))
    | none => bad "this cannot be the name of a socket"
/-- sets up the pool of `postgres` with these settings, without asking the database yet -/
tsu part take (outside : outside, config : Config) -> ok | failed (why : text)
  serverIn
    | bad => return failed
  postgres.setUpPool
  return ok

end Tsunagi.postgresSettings
