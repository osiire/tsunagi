module
public import Memo.App
/-! Memos in the browser: write, change, search and throw away. For one person on this computer: nobody else can connect. All of it is in memory, and each change goes to the file .memos in the directory where the program runs. `mkdir ~/memo && cd ~/memo && /path/to/memo`, then open http://127.0.0.1:18088/

The port and the time zone are in `Pages.lean`. With `Postgres.lean` the memos are in PostgreSQL. -/

public section
open Tsunagi

tsu use app as safeApp with http as https, connection as served

tsu part guest (conn : connection, seat : door.seat, scheme : text) -> ok
  app.client
  door.leave
  return ok
tsu part safeGuest (conn : connection, seat : door.seat, scheme : text) -> ok
  tlsServer.currentIdentity
    | missing => close it=conn; door.leave; return ok
  tlsServer.agree seconds=10
    | failed => door.leave; return ok
  safeApp.client
  door.leave
  return ok

tsu logged main
  untilStopped.spawn
  memoFile.remember
    | failed => giveUp
  tlsFiles.load
    | bad => giveUp
    | none =>
      plain
      startOn
        | failed => giveUp
      repeat
        door.next most=200
          | over => door.rest
          | failed => reasonText text=why; giveUp
        guest.spawn
    | tls =>
      tlsFiles.renew.spawn
      overTls
      startOn
        | failed => giveUp
      memo.secured library=version
      repeat
        door.next most=200
          | over => door.rest
          | failed => reasonText text=why; giveUp
        safeGuest.spawn
