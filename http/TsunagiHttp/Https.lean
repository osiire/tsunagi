module
public import TsunagiHttp.Session
public import Tsunagi.Tls
/-! `http` once more, over TLS. First `tlsServer.agree`, then all is as there. -/

@[expose] public section
namespace Tsunagi

/-- `tlsServer.agree` has done it -/
tsu part httpsDoor.atOnce (conn : served) -> done (conn : served)
  return done

tsu use http as https with net as tlsServer, httpDoor as httpsDoor, connection as served

end Tsunagi

namespace Tsunagi.https

/-- passes on the answer of a server behind, from its first piece to its end; closes both. The connection to that server is a plain one. If that server fails now, the answer is cut off, and the client can see that. The client has `seconds` for each piece, the server behind `wait` -/
tsu part relay (conn : owing, back : connection, piece : bytes, seconds : nat, wait : nat) -> done
  owing.open it=conn
  repeat
    tlsServer.sendAll data=piece
      | failed => break
    net.receiveSome conn=back data=piece seconds=wait
      | eof => close it=back; tlsServer.close; return done
      | failed => break
  close it=back
  close it=conn
  return done

end Tsunagi.https
