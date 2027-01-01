module
public import TsunagiHttp
public import Front.Lines
/-! HTTP in front of a server that answers lines: GET /ask/WORD sends WORD and passes on the answer. -/

public section
open Tsunagi

/-- the word as a line; a safe path has no newline -/
tsu function lineOf (path : path) -> ok (line : bytes) := ok (path.1.push 10)
tsu function textOf (answer : bytes) -> ok (body : text) | bad :=
  match String.fromUTF8? answer with | some s => ok s | none => bad

tsu part visit (conn : connection, address : address) -> done
  http.readHead seconds=10
    | tooLong => http.refuse status=431 body="too long"; return done
    | late => http.answer status=408 body="too slow"; return done
    | gone => close it=conn; return done
  http.pathIn start="GET /ask/"
    | no => http.answer status=404 body="ask what?"; return done
  lineOf
  lines.ask seconds=5
    | failed => http.answer status=502 body="no answer"; return done
  textOf
    | bad => http.answer status=502 body="no text"; return done
  http.answer status=200
  return done
tsu part guest (conn : connection, seat : door.seat, address : address) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=18084
    | failed => exit status=1
  address text="127.0.0.1:18085"
    | bad => close it=socket; exit status=1
  repeat
    door.next most=500
      | over | failed => exit status=1
    guest.spawn
