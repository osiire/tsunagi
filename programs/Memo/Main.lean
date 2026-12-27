module
public import Memo.App
/-! Memos in the browser: write, change, search and throw away. For one person on this computer: nobody else can connect. All of it is in memory, and each change goes to the file .memos in the directory where the program runs. `mkdir ~/memo && cd ~/memo && /path/to/memo`, then open http://127.0.0.1:18088/

The port and the time zone are in `Pages.lean`. With `Postgres.lean` the memos are in PostgreSQL. -/

public section
open Tsunagi

tsu use app as safeApp with http as https, connection as served

tsu logged main
  split
    | new =>
      untilStopped
  memoFile.remember
    | failed => giveUp
  tlsFiles.load
    | bad => giveUp
    | none =>
      plain
      startOn
        | failed => giveUp
      serveOrTold most=200 key=9
        | told => close it=socket; finish
        | err => close it=socket; reasonText text=why; giveUp
      app.client
      finish
    | tls =>
      split
        | new =>
          tlsFiles.renew
      overTls
      startOn
        | failed => giveUp
      memo.secured library=version
      serveOrTold most=200 key=9
        | told => close it=socket; finish
        | err => close it=socket; reasonText text=why; giveUp
      tlsServer.currentIdentity
        | missing => close it=conn; finish
      tlsServer.agree seconds=10
        | failed => finish
      safeApp.client
      finish
