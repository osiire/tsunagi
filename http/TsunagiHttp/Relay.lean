module
public import TsunagiHttp.Server
/-! For servers with others behind them. `Https.lean` has one of its own, since there the other side can see that something is cut off. -/

@[expose] public section
namespace Tsunagi.http

/-- passes on the answer of a server behind, from its first piece to its end; closes both; if that server fails now, the answer just ends. The client has `seconds` for each piece, the server behind `wait` -/
tsu part relay (conn : owing, back : connection, piece : bytes, seconds : nat, wait : nat) -> done
  owing.open it=conn
  repeat
    net.sendAll data=piece
      | failed => break
    net.receiveSome conn=back data=piece seconds=wait
      | eof | failed => break
  close it=back
  close it=conn
  return done

end Tsunagi.http
