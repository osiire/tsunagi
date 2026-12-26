module
public import Tsunagi.Net
/-! How to get to a server, before anybody says who they are. All else goes through this, so with another door in its place it goes over TLS: see
`Tls.lean`. -/

@[expose] public section
namespace Tsunagi.postgres

/-- Where a server is. The first two are for `postgres`, and the last one for `postgresTls`. -/
inductive Where
  /-- In the file system, most often `/run/postgresql/.s.PGSQL.5432`. -/
  | socket (path : Place)
  /-- Over TCP on this computer: nothing is hidden on the way, so any other is refused. -/
  | here (address : Address)
  /-- Over TLS, anywhere. `host` is a name or an IP address, and the certificate must be for it. `dns` is a server that knows names, see `dns.server`. -/
  | secure (host : String) (port : Nat) (dns : Address) (trust : Linux.Trust)

def onlyHere : Linux.Ip → Bool
  | .four n => n >>> 24 == 127
  | .six high low _ => high == 0 && low == 1

end Tsunagi.postgres
namespace Tsunagi.postgresDoor

tsu function way (place : postgres.Where) -> socket (path : place) | here (address : address) | no (why : text) :=
  match place with
  | .socket p => socket p
  | .here a => if postgres.onlyHere a.ip then here a else no s!"{a.text} is another computer, and that needs TLS: take postgresTls"
  | .secure .. => no "this needs TLS: take postgresTls"
tsu function textOf (why : reason) -> ok (why : text) := ok why.text

/-- a connection to the server, over which nothing was said yet -/
tsu part go (place : postgres.Where, seconds : nat) -> ok (conn : connection) | failed (why : text)
  way
    | no => return failed
    | socket =>
      connectLocal
        | err => textOf; return failed
      return ok
    | here =>
      net.connectTo
        | failed => textOf; return failed
      noDelay
        | err => close it=conn; textOf; return failed
      return ok

end Tsunagi.postgresDoor
