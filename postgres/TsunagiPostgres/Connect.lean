module
public import TsunagiPostgres.Client
/-! Connections to a PostgreSQL on this computer. There is no TLS yet, so all others are refused: what goes over the network, anybody on the
way could read and change. -/

@[expose] public section
namespace Tsunagi.postgres

def onlyHere : Linux.Ip → Bool
  | .four n => n >>> 24 == 127
  | .six high low _ => high == 0 && low == 1
tsu function isHere (address : address) -> yes | no (why : text) :=
  if onlyHere address.ip then yes else no s!"{address.text} is another computer, and there is no TLS yet"

/-- a new connection over TCP to a server on this computer, such as `127.0.0.1:5432`. The password is needed only if the server asks for one.
`refused`: the server does not want us. `seconds` is for connecting, and once more for the agreement -/
tsu part connect (address : address, user : text, database : text, password : text, seconds : nat)
    -> ok (conn : ready) | refused (problem : Problem) | failed (why : text)
  isHere
    | no => return failed
  net.connectTo
    | failed => textOf; return failed
  noDelay
    | err => Tsunagi.close it=conn; textOf; return failed
  agree
    | refused => return refused
    | failed => return failed
  return ok

/-- the same over a socket in the file system, most often `/run/postgresql/.s.PGSQL.5432`. There the server can know from Linux which user we
are, and need not ask for a password -/
tsu part connectLocal (path : place, user : text, database : text, password : text, seconds : nat)
    -> ok (conn : ready) | refused (problem : Problem) | failed (why : text)
  Tsunagi.connectLocal
    | err => textOf; return failed
  agree
    | refused => return refused
    | failed => return failed
  return ok

end Tsunagi.postgres
