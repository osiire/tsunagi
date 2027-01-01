module
public import TsunagiHttp
public import Tsunagi.Net
/-! serves the files of the directory -/

public section
open Tsunagi

tsu part visit (conn : connection) -> done
  http.readHead seconds=2
    | tooLong => http.refuse status=431 body="too long\n"; return done
    | late => http.answer status=408 body="too slow\n"; return done
    | gone => close it=conn; return done
  startsWith data=request start="GET "
    | yes =>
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
        | missing => http.answer status=404 body="not found\n"; return done
        | err => http.answer status=500 body="error\n"; return done
      fileSize
        | other => close it=file; http.answer status=404 body="not found\n"; return done
        | err => close it=file; http.answer status=500 body="error\n"; return done
      atMost number=size most=100000000
        | no => close it=file; http.answer status=403 body="too big\n"; return done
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
  repeat
    door.next most=50
      | over | failed => exit status=1
    guest.spawn
