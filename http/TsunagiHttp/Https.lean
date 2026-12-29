module
public import TsunagiHttp.Uploads
public import Tsunagi.Tls
/-! `http` once more, over TLS. First `tlsServer.agree`, then all is as there. -/

@[expose] public section
namespace Tsunagi

/-- `tlsServer.agree` has done it -/
tsu part httpsDoor.atOnce (conn : served) -> done (conn : served)
  return done
tsu part httpsDoor.who (conn : served) -> ok (conn : served, peer : log.Fields)
  httpLog.used
    | no => httpLog.nobody; return ok
  peerAddress
    | err => httpLog.nobody; return ok
  httpLog.someone
  return ok

tsu use http as https with net as tlsServer, httpDoor as httpsDoor, connection as served

end Tsunagi

namespace Tsunagi.https

/-- passes on the answer of a server behind, from its first piece to its end; closes both. The connection to that server is a plain one. If that server fails now, the answer is cut off, and the client can see that. The client has `seconds` for each piece, the server behind `wait` -/
tsu part relay (conn : owing, back : connection, piece : bytes, seconds : nat, wait : nat) -> done
  owing.open it=conn
  http.passedNone
  repeat
    tlsServer.sendAll data=piece
      | failed => break
    http.passed
    net.receiveSome conn=back data=piece seconds=wait
      | eof => http.passedAll; httpLog.answered; close it=back; tlsServer.close; return done
      | failed => break
  close it=back
  close it=conn
  httpLog.answered
  return done

end Tsunagi.https
