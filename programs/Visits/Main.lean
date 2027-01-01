module
public import TsunagiHttp
public import Shared.Counts
public import Tsunagi.Net
/-! serves the files of the directory -/

public section
open Tsunagi

tsu use counts as lost
tsu use counts as served


tsu cell asked : nat := 0

tsu function ask -> ok writes asked :=
  ok (asked + 1)

tsu function total -> ok (body : text) reads served.table, asked :=
  ok s!"{table.total} files, asked {asked} times\n"

tsu part visit (conn : connection) -> done
  http.readHead seconds=2
    | tooLong => http.refuse status=431 body="too long\n"; return done
    | late => http.answer status=408 body="too slow\n"; return done
    | gone => close it=conn; return done
  ask
  startsWith data=request start="GET "
    | yes =>
      startsWith data=request start="GET /lost "
        | yes =>
          lost.text text=body
            | tooLong => http.answer status=500 body="error\n"; return done
          http.answer status=200
          return done
      startsWith data=request start="GET /served "
        | yes =>
          served.text text=body
            | tooLong => http.answer status=500 body="error\n"; return done
          http.answer status=200
          return done
      startsWith data=request start="GET /total "
        | yes => total; http.answer status=200; return done
      startsWith data=request start="GET / "
        | yes =>
          openFile path="index.html"
            | missing => http.answer status=404 body="not found\n"; return done
            | err => http.answer status=500 body="error\n"; return done
          fileSize
            | regular =>
              http.sendFile path="index.html" seconds=2
                | failed => return done
              return done
            | err => close it=file; http.answer status=500 body="error\n"; return done
          close it=file
          http.answer status=404 body="not found\n"
          return done
      http.pathIn start="GET /"
        | no => http.answer status=404 body="not found\n"; return done
      openFile
        | missing => lost.count; http.answer status=404 body="not found\n"; return done
        | err => http.answer status=500 body="error\n"; return done
      fileSize
        | other => close it=file; http.answer status=404 body="not found\n"; return done
        | err => close it=file; http.answer status=500 body="error\n"; return done
      atMost number=size most=100000000
        | no => close it=file; http.answer status=403 body="too big\n"; return done
      served.count
      http.sendFile seconds=2
        | failed => return done
      return done
  http.answer status=405 body="only GET\n"
  return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=18080
    | failed => exit status=1
  served.load name=".served"
    | failed => close it=socket; exit status=1
  lost.load name=".lost"
    | failed => close it=socket; exit status=1
  repeat
    door.next most=50
      | over | failed => exit status=1
    guest.spawn
