module
public import TsunagiPostgres.Tls
public import Tsunagi.Config
/-! `postgresSettings` for a server on any computer, over TLS. It stands in a file of its own, so that a program without TLS needs none. The server must have a certificate for the name that is asked for, and there is no setting that leaves that out. -/

@[expose] public section
namespace Tsunagi.postgresTlsSettings

/-- A computer and a port there. -/
structure Where where
  /-- A name or an IP address, for which the server must have a certificate. -/
  host : String
  port : Nat
def Where.read (s : String) : Except String Where :=
  let port := ((s.splitOn ":").getLast?).getD ""
  let host := (s.dropEnd (port.length + 1)).toString
  let inside := host.startsWith "[" && host.endsWith "]"
  let host := if inside then ((host.drop 1).dropEnd 1).toString else host
  let bad := host.isEmpty || host.any (fun c => c.isWhitespace || c == '/' || c == '[' || c == ']') || (!inside && host.contains ':')
  match Linux.Ip.number port 65536 with
  | some n => if bad || n == 0 then no else .ok ⟨host, n⟩
  | none => no
where no := .error s!"'{s}' is not a computer and a port such as db.example.com:5432 or [2001:db8::1]:5432"
def Where.text (w : Where) : String := if w.host.contains ':' then s!"[{w.host}]:{w.port}" else s!"{w.host}:{w.port}"
instance : config.Setting Where := ⟨Where.read, fun w => some w.text⟩

/-- For a field `database : postgresTlsSettings.Config` in the settings of a program. For other values without a word in the file, `extends` it. -/
structure Config where
  /-- The computer and the port, such as db.example.com:5432. -/
  place : Where
  /-- A file with the certificates to trust, such as /etc/shop/ca.pem. The provider of the database has it. -/
  trust : String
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

tsu function trustOf (config : Config) -> ok (text : text) := ok config.trust
tsu function noTrust (text : text) -> ok (why : text) := ok s!"there are no certificates to trust in the file '{text}'"
tsu function serverIn (config : Config, server : address, trust : trust) -> ok (server_ : postgres.Server) :=
  ok { place := .secure config.place.host config.place.port server trust, user := config.user, database := config.name, password := config.password.reveal, most := config.most, answer := config.answer.bytes }
/-- sets up the pool of `postgresTls` with these settings, without asking the database yet. It reads the certificates, so say it before `confine` -/
tsu part take (outside : outside, config : Config) -> ok | failed (why : text)
  trustOf
  placeOf
    | bad => noTrust; return failed
  loadFile path=path
    | missing | err => noTrust; return failed
  trustIn
    | bad => noTrust; return failed
  dns.server
  serverIn
  postgresTls.setUpPool
  return ok

tsu function configOf (where_ : text, user : text, database : text, password : text, file : text, most : nat, answer : nat) -> ok (config : Config) | bad (why : text) :=
  match Where.read where_ with
  | .ok place => ok { place, trust := file, user, name := database, password := ⟨password⟩, most, answer := ⟨answer⟩ }
  | .error e => bad s!"DATABASE: {e}"
tsu function noText -> ok (password : text) := ok ""
tsu function unset -> ok (why : text) := ok "DATABASE, PGUSER, PGDATABASE and PGSSLROOTCERT must be set"

/-- the same from the environment: `DATABASE` is such as `db.example.com:5432`, `PGSSLROOTCERT` the file with the certificates to trust, and `PGUSER`, `PGDATABASE` and perhaps `PGPASSWORD` are as for `psql`. `most`: how many connections, `answer`: how many bytes an answer may have, see `postgres.Server` -/
tsu part setUp (outside : outside, most : nat, answer : nat) -> ok | failed (why : text)
  environment name="DATABASE" text=where_
    | missing => unset; return failed
  environment name="PGUSER" text=user
    | missing => unset; return failed
  environment name="PGDATABASE" text=database
    | missing => unset; return failed
  environment name="PGSSLROOTCERT" text=file
    | missing => unset; return failed
  environment name="PGPASSWORD" text=password
    | missing => noText
  configOf
    | bad => return failed
  take
    | failed => return failed
  return ok

end Tsunagi.postgresTlsSettings
