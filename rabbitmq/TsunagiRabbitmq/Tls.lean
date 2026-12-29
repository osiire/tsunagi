module
public import TsunagiRabbitmq.Publish
public import TsunagiRabbitmq.Receive
public import TsunagiRabbitmq.Stay
public import Tsunagi.Tls
public import Tsunagi.Dns
/-! `rabbitmq` once more, over TLS, so the server can be on any computer. It must have a certificate for the name that is asked for, from somebody in `trust`, and there is no way to leave that out. -/

@[expose] public section
/-! `tls` for `rabbitmq`. That a connection was cut off without a word is for it the same as any other failure: AMQP itself says goodbye. -/
namespace Tsunagi.rabbitmqTlsNet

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

end Tsunagi.rabbitmqTlsNet
namespace Tsunagi.rabbitmqTlsDoor

tsu function placeOf (server : rabbitmq.Server) -> ok (host : text, port : nat, trust : trust) | no (why : text) :=
  match server.trust with | some t => ok server.host server.port t | none => no "nobody to trust: say it in Server.trust"
/-- whether it makes sense to try -/
tsu function possible (server : rabbitmq.Server) -> ok | no (why : text) := if server.trust.isNone then no "nobody to trust: say it in Server.trust" else ok
tsu function line (text : text) -> ok (why : text) := ok text.trimAsciiEnd.toString

/-- a connection to the server, which has shown its certificate. The name is looked up each time, since what is behind it may have moved -/
tsu part reach (server : rabbitmq.Server) -> ok (conn : secure) | failed (why : text)
  placeOf
    | no => return failed
  dns.server server=names
  dns.connectTo server=names seconds=10
    | failed => line; return failed
  noDelay
    | err => close it=conn; rabbitmqDoor.textOf; return failed
  tls.agree seconds=10
    | failed => rabbitmqDoor.textOf; return failed
  return ok

end Tsunagi.rabbitmqTlsDoor
namespace Tsunagi

tsu use rabbitmq as rabbitmqTls with net as rabbitmqTlsNet, rabbitmqDoor as rabbitmqTlsDoor, connection as secure

end Tsunagi
