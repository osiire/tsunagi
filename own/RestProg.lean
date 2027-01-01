module
public import Tsunagi public import TsunagiHttp
public section
open Tsunagi

tsu threads 1
/-- So that there are so many threads, whoever uses them. -/
tsu function one -> ok (n : nat) := ok 1
tsu function answer -> ok (data : bytes) := ok "HTTP/1.1 200 OK\r\nContent-Length: 13\r\n\r\nhello, world\n".toUTF8
tsu part client (conn : connection) -> never
  repeat
    net.receiveSome seconds=60 data=asked
      | eof => net.close; finish
      | failed => close it=conn; finish
    answer
    net.sendAll seconds=10
      | failed => close it=conn; finish
tsu main
  one
  net.listenOn port=18391
    | failed => exit status=1
  repeat
    after seconds=600
    waitRead conn=socket
      | timeout | err => close it=socket; exit status=2
    accept
      | again => continue
      | err => close it=socket; exit status=3
    client.spawn
