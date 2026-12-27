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

tsu main
  net.listenOn port=18080
    | failed => exit status=1
  served.load name=".served"
    | failed => close it=socket; exit status=1
  lost.load name=".lost"
    | failed => close it=socket; exit status=1
  serve most=50
    | err => close it=socket; exit status=1
  http.readHead seconds=2
    | tooLong => http.refuse status=431 body="too long\n"; finish
    | late => http.answer status=408 body="too slow\n"; finish
    | gone => close it=conn; finish
  ask
  startsWith data=request start="GET "
    | yes =>
      startsWith data=request start="GET /lost "
        | yes =>
          lost.text text=body
            | tooLong => http.answer status=500 body="error\n"; finish
          http.answer status=200
          finish
      startsWith data=request start="GET /served "
        | yes =>
          served.text text=body
            | tooLong => http.answer status=500 body="error\n"; finish
          http.answer status=200
          finish
      startsWith data=request start="GET /total "
        | yes => total; http.answer status=200; finish
      startsWith data=request start="GET / "
        | yes =>
          openFile path="index.html"
            | missing => http.answer status=404 body="not found\n"; finish
            | err => http.answer status=500 body="error\n"; finish
          fileSize
            | regular =>
              http.sendFile path="index.html" seconds=2
                | failed => finish
              finish
            | err => close it=file; http.answer status=500 body="error\n"; finish
          close it=file
          http.answer status=404 body="not found\n"
          finish
      http.pathIn start="GET /"
        | no => http.answer status=404 body="not found\n"; finish
      openFile
        | missing => lost.count name=".lost"; http.answer status=404 body="not found\n"; finish
        | err => http.answer status=500 body="error\n"; finish
      fileSize
        | other => close it=file; http.answer status=404 body="not found\n"; finish
        | err => close it=file; http.answer status=500 body="error\n"; finish
      atMost number=size most=100000000
        | no => close it=file; http.answer status=403 body="too big\n"; finish
      served.count name=".served"
      http.sendFile seconds=2
        | failed => finish
      finish
  http.answer status=405 body="only GET\n"
  finish
