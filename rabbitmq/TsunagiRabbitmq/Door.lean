module
public import TsunagiRabbitmq.Link
public import Tsunagi.Net
/-! How to get to a server. All else goes through this and `net`, so with others in their place it goes over TLS: see `Tls.lean`. -/

@[expose] public section
namespace Tsunagi.rabbitmq

def onlyHere : Linux.Ip → Bool
  | .four n => n >>> 24 == 127
  | .six high low _ => high == 0 && low == 1
/-- The password goes over it as it is, so any other computer is refused. -/
def Server.here (s : Server) : Except String Address :=
  let host := if s.host == "localhost" then "127.0.0.1" else s.host
  match Address.read (if host.contains ':' then s!"[{host}]:{s.port}" else s!"{host}:{s.port}") with
  | some a => if onlyHere a.ip then .ok a else .error s!"{s.host} is another computer, and that needs TLS: take rabbitmqTls"
  | none => .error s!"{s.host} is not an address of this computer, and all others need TLS: take rabbitmqTls"

end Tsunagi.rabbitmq
namespace Tsunagi.rabbitmqDoor

tsu function way (server : rabbitmq.Server) -> ok (address : address) | no (why : text) :=
  match server.here with | .ok a => ok a | .error why => no why
tsu function textOf (why : reason) -> ok (why : text) := ok why.text

/-- whether it makes sense to try -/
tsu function possible (server : rabbitmq.Server) -> ok | no (why : text) :=
  match (server.host :: server.others.map (·.1)).findSome? fun host => match { server with host }.here with | .ok _ => none | .error why => some why with
  | some why => no why
  | none => ok

/-- a connection to the server, over which nothing was said yet -/
tsu part reach (server : rabbitmq.Server) -> ok (conn : connection) | failed (why : text)
  way
    | no => return failed
  net.connectTo seconds=10
    | failed => textOf; return failed
  noDelay
    | err => close it=conn; textOf; return failed
  return ok

end Tsunagi.rabbitmqDoor
