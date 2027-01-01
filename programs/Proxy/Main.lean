module
public import TsunagiHttp
public import Tsunagi.Net
/-! passes GET requests on to another server; `conn` is the client, `back` the server behind -/

public section
open Tsunagi

/-- The lines of a head, without what one server says to the next one only. -/
def isHop (l : String) : Bool :=
  ["connection:", "keep-alive:", "proxy-connection:"].any (l.toLower.startsWith ·)

/-- The request for the server behind. It is asked to close the connection, since that ends the answer. -/
def passed (request : String) : String :=
  let head := (request.splitOn "\r\n\r\n").headD ""
  "\r\n".intercalate ((head.splitOn "\r\n").filter (!isHop ·) ++ ["Connection: close", "", ""])

/-- the request for the server behind; asks it to close the connection, since that ends the answer -/
tsu function passOn (request : bytes) -> ok (data : bytes) | bad :=
  match String.fromUTF8? request with | some s => ok (passed s).toUTF8 | none => bad

tsu part visit (conn : connection, address : address) -> done
  http.readHead seconds=2
    | tooLong => http.refuse status=431 body="too long\n"; return done
    | late => http.answer status=408 body="too slow\n"; return done
    | gone => close it=conn; return done
  startsWith data=request start="GET "
    | yes =>
      passOn data=question
        | bad => http.answer status=400 body="bad request\n"; return done
      net.connectTo conn=back seconds=2
        | failed => http.answer status=502 body="no answer\n"; return done
      net.sendAll conn=back data=question seconds=2
        | failed => close it=back; http.answer status=502 body="no answer\n"; return done
      net.receiveSome conn=back data=piece seconds=3
        | eof | failed => close it=back; http.answer status=502 body="no answer\n"; return done
      http.relay seconds=2 wait=3
      return done
  http.answer status=405 body="only GET\n"
  return done
tsu part guest (conn : connection, seat : door.seat, address : address) -> done
  visit
  door.leave
  return done

tsu main
  address text="127.0.0.1:18081"
    | bad => exit status=1
  net.listenOn port=18080
    | failed => exit status=1
  repeat
    door.next most=200
      | over | failed => exit status=1
    guest.spawn
