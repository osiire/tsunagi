module
public import TsunagiPostgres.Client
public import TsunagiPostgres.Door
/-! Connections to a PostgreSQL on this computer. For all others there is `Tls.lean`. -/

@[expose] public section
namespace Tsunagi.postgres

tsu function hereAt (address : address) -> ok (place : Where) := ok (.here address)
tsu function socketAt (path : place) -> ok (place : Where) := ok (.socket path)

/-- a new connection over TCP to a server on this computer, such as `127.0.0.1:5432`. The password is needed only if the server asks for one.
`refused`: the server does not want us. `seconds` is for connecting, and once more for the agreement -/
tsu part connect (address : address, user : text, database : text, password : text, seconds : nat)
    -> ok (conn : ready) | refused (problem : Problem) | failed (why : text)
  hereAt
  postgresDoor.go
    | failed => return failed
  agree
    | refused => return refused
    | failed => return failed
  return ok

/-- the same over a socket in the file system, most often `/run/postgresql/.s.PGSQL.5432`. There the server can know from Linux which user we
are, and need not ask for a password -/
tsu part connectLocal (path : place, user : text, database : text, password : text, seconds : nat)
    -> ok (conn : ready) | refused (problem : Problem) | failed (why : text)
  socketAt
  postgresDoor.go
    | failed => return failed
  agree
    | refused => return refused
    | failed => return failed
  return ok

end Tsunagi.postgres
