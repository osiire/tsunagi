module
public import TsunagiGrpc.Calls
public import Tsunagi.Tls
/-! `grpc` twice more, over TLS: `grpcTls` for servers and `grpcTlsClient` for who asks. Both sides say with the secret that they speak HTTP/2 (`h2`, ALPN). A client goes on only with a server that has a certificate for its name from somebody in `trust`, and there is no way to leave that out. -/

@[expose] public section
namespace Tsunagi.grpcServedDoor

tsu function no -> ok (why : text) := ok "this is for servers: take grpcTlsClient"
tsu function scheme -> ok (scheme : text) := ok "https"
tsu part reach (server : grpc.Server) -> ok (conn : served) | failed (why : text)
  no
  return failed
tsu function done -> yes | no := yes
/-- All of this was done before TLS. -/
tsu part prepare (conn : served) -> ok (conn : served) | failed (why : text)
  done
    | no => close it=conn; no; return failed
  return ok

end Tsunagi.grpcServedDoor

/-! `tls` for `grpc`. That a connection was cut off without a word is for it the same as any other failure: HTTP/2 itself says where a call ends. -/
namespace Tsunagi.grpcSecureNet

tsu part receiveOrTold (conn : secure, most : nat, key : nat, deadline : time) -> got (conn : secure, data : bytes) | told (conn : secure) | eof (conn : secure) | late (conn : secure) | failed (conn : handle, why : reason)
  repeat
    receive
      | got => return got
      | eof => return eof
      | cut => tlsServer.brokenOff; return failed
      | err => return failed
    waitReadOrTold
      | told => return told
      | timeout => return late
      | err => return failed
tsu part receiveWhileSending (conn : unsentSecure, most : nat, deadline : time) -> sent (conn : secure) | got (conn : unsentSecure, data : bytes) | eof (conn : unsentSecure) | late (conn : unsentSecure) | failed (conn : handle, why : reason)
  tls.receiveWhileSending
    | sent => return sent
    | got => return got
    | eof => return eof
    | late => return late
    | cut => tlsServer.brokenOff; return failed
    | failed => return failed
tsu part closeGently (conn : secure, seconds : nat) -> closed
  tls.close
  return closed

end Tsunagi.grpcSecureNet
namespace Tsunagi.grpcSecureDoor

tsu function scheme -> ok (scheme : text) := ok "https"
tsu function placeOf (server : grpc.Server) -> ok (host : text, port : nat, trust : trust) | no (why : text) :=
  match server.trust with | some t => ok server.host server.port t | none => no "nobody to trust: say it in Server.trust"
tsu function h2 -> ok (protocols : texts) := ok ["h2"]
/-- a new connection to the server, which has shown its certificate -/
tsu part reach (server : grpc.Server) -> ok (conn : secure) | failed (why : text)
  placeOf
    | no => return failed
  dns.server server=names
    | bad => grpcDoor.noNames; return failed
  dns.connectTo server=names seconds=10
    | failed => grpcDoor.line; return failed
  grpcDoor.prepare
    | failed => return failed
  h2
  tls.agreeOn seconds=10
    | failed => grpcDoor.textOf; return failed
  return ok

tsu function done -> yes | no (why : text) := yes
/-- All of this was done before TLS. -/
tsu part prepare (conn : secure) -> ok (conn : secure) | failed (why : text)
  done
    | no => close it=conn; return failed
  return ok

end Tsunagi.grpcSecureDoor
namespace Tsunagi

tsu use grpc as grpcTls with net as tlsServer, grpcDoor as grpcServedDoor, connection as served
tsu use grpc as grpcTlsClient with net as grpcSecureNet, grpcDoor as grpcSecureDoor, connection as secure

end Tsunagi
namespace Tsunagi.grpcTls

/-- for a server: a new connection of a client, from the agreement on a secret to its end. The calls over it go to whoever does `waitCall` of `grpcTls` -/
tsu part serveSecure (conn : connection, identity : identity) -> over
  grpcDoor.prepare
    | failed => return over
  grpcSecureDoor.h2
  tlsServer.agreeOn seconds=10
    | failed => return over
    -- A balancer may not say what it speaks. What comes first shows whether it is HTTP/2.
    | silent => serveOn; return over
  serveOn
  return over

end Tsunagi.grpcTls
