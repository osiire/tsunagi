module
public import Tsunagi.Syntax
public import Tsunagi.Net
public import Tsunagi.Dns
public import Tsunagi.Data.Protobuf
/-! How to get to a server. All else goes through this and `net`, so with others in their place it goes over TLS: see `Tls.lean`. -/

@[expose] public section
namespace Tsunagi.grpc

/-- Whom to ask. -/
structure Server where
  /-- A name or an IP address. -/
  host : String
  port : Nat
  /-- Whose certificates count. Only over TLS, and there it must be said. -/
  trust : Option Linux.Trust := none

def Server.name (s : Server) : String := (if s.host.contains ':' then s!"[{s.host}]" else s.host) ++ s!":{s.port}"

end Tsunagi.grpc
namespace Tsunagi.grpcDoor

tsu function placeOf (server : grpc.Server) -> ok (host : text, port : nat) := ok server.host server.port
tsu function textOf (why : reason) -> ok (why : text) := ok why.text
tsu function line (text : text) -> ok (why : text) := ok text.trimAsciiEnd.toString
tsu function noNames -> ok (why : text) := ok "DNS_SERVER is no address"

tsu function scheme -> ok (scheme : text) := ok "http"
/-- small pieces go out at once. Whatever is on the way may forget a connection that is silent for long, so Linux asks after a minute, and breaks it if nobody answers -/
tsu part prepare (conn : connection) -> ok (conn : connection) | failed (why : text)
  noDelay
    | err => close it=conn; textOf; return failed
  keepAlive seconds=60
    | err => close it=conn; textOf; return failed
  return ok
/-- a new connection to the server. The name is looked up each time, since what is behind it may have moved -/
tsu part reach (server : grpc.Server) -> ok (conn : connection) | failed (why : text)
  placeOf
  dns.server server=names
    | bad => noNames; return failed
  dns.connectTo server=names seconds=10
    | failed => line; return failed
  prepare
    | failed => return failed
  return ok

end Tsunagi.grpcDoor
