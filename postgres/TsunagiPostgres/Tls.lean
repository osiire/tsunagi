module
public import TsunagiPostgres.Pool
public import Tsunagi.Tls
public import Tsunagi.Dns
/-! `postgres` once more, over TLS, so the server can be on any computer. It must have a certificate for the name that is asked for, from somebody
in `trust`, and there is no way to leave that out. If the server does not do TLS, there is no connection: it never goes on in the clear. -/

@[expose] public section
/-! `tls` for `postgres`. That a connection was cut off without a word is for it the same as any other failure: PostgreSQL itself says where an answer ends. -/
namespace Tsunagi.postgresTlsNet

tsu part sendAll (conn : secure, data : bytes, seconds : nat) -> done (conn : secure) | failed (conn : handle, why : reason)
  tls.sendAll
    | failed => return failed
  return done
tsu part receiveBy (conn : secure, most : nat, deadline : time) -> got (conn : secure, data : bytes) | eof (conn : secure) | late (conn : secure) | failed (conn : handle, why : reason)
  repeat
    receive
      | got => return got
      | eof => return eof
      | cut => tlsServer.brokenOff; return failed
      | err => return failed
    waitRead
      | timeout => return late
      | err => return failed
tsu part close (conn : secure) -> closed
  tls.close
  return closed

end Tsunagi.postgresTlsNet
namespace Tsunagi.postgresTlsDoor

tsu function way (place : postgres.Where) -> ok (host : text, port : nat, server : address, trust : trust) | no (why : text) :=
  match place with
  | .secure host port dns trust => ok host port dns trust
  | _ => no "this is without TLS: take postgres"
tsu function textOf (why : reason) -> ok (why : text) := ok why.text
tsu function line (text : text) -> ok (why : text) := ok text.trimAsciiEnd.toString
/-- SSLRequest: eight bytes that ask for TLS. -/
tsu function asking -> ok (data : bytes) := ok ⟨#[0, 0, 0, 8, 4, 210, 22, 47]⟩
/-- One byte, `S` or `N`. Before TLS anybody on the way could have written what comes, so nothing else of it is shown. -/
tsu function answer (data : bytes) -> yes | no (why : text) :=
  if data == ⟨#[0x53]⟩ then yes else no (if data == ⟨#[0x4e]⟩ then "the server does not do TLS" else "the server does not speak as PostgreSQL does")
tsu function tooSlow -> ok (why : text) := ok "the server has not answered in time"
tsu function wentAway -> ok (why : text) := ok "the server has ended the connection"

/-- a connection to the server, which has shown its certificate. `seconds` is for each address, for the answer, and for the agreement -/
tsu part go (place : postgres.Where, seconds : nat) -> ok (conn : secure) | failed (why : text)
  way
    | no => return failed
  dns.connectTo
    | failed => line; return failed
  -- Whatever is on the way may forget a connection that is silent for long. So Linux asks after a minute, and breaks it after two if nobody answers.
  keepAlive seconds=60
    | err => close it=conn; textOf; return failed
  asking
  net.sendAll
    | failed => close it=conn; textOf; return failed
  after
  -- Just one byte: what comes behind it belongs to TLS, or was put there by somebody else.
  net.receiveBy most=1
    | eof => close it=conn; wentAway; return failed
    | late => close it=conn; tooSlow; return failed
    | failed => close it=conn; textOf; return failed
  answer
    | no => close it=conn; return failed
  tls.agree
    | failed => textOf; return failed
  return ok

end Tsunagi.postgresTlsDoor
namespace Tsunagi

tsu use postgres as postgresTls with net as postgresTlsNet, postgresDoor as postgresTlsDoor, connection as secure

end Tsunagi
namespace Tsunagi.postgresTls

tsu function secureAt (host : text, port : nat, server : address, trust : trust) -> ok (place : postgres.Where) := ok (.secure host port server trust)
/-- a new connection to a server anywhere, most often at port 5432. It must have a certificate for `host`, which is a name or an IP address, from
somebody in `trust`; `server` is the one for names, see `dns.server`. `refused`: the server does not want us. Whether the certificate was called
back is not asked -/
tsu part connect (host : text, port : nat, server : address, trust : trust, user : text, database : text, password : text, seconds : nat)
    -> ok (conn : ready) | refused (problem : postgres.Problem) | failed (why : text)
  secureAt
  postgresTlsDoor.go
    | failed => return failed
  agree
    | refused => return refused
    | failed => return failed
  return ok

end Tsunagi.postgresTls
