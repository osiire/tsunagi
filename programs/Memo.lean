module
public import MemoApp
/-! Memos in the browser: write, change, search and throw away. For one person on this computer: nobody else can connect. All of it is in memory, and each change goes to the file .memos in the directory where the program runs. `mkdir ~/memo && cd ~/memo && /path/to/memo`, then open http://127.0.0.1:18088/

The port and the time zone are in `MemoPages.lean`. With `MemoPostgres.lean` the memos are in PostgreSQL. -/

public section
open Tsunagi

tsu use app as safeApp with http as https, connection as served

tsu main
  memoFile.remember
    | failed => print; exit status=1
  tlsFiles.load
    | bad => print; exit status=1
    | none =>
      plain
      startOn
        | failed => print; exit status=1
      serve most=200
        | err => cannotStart; print; close it=socket; exit status=1
      app.client
      finish
    | tls =>
      split
        | new =>
          tlsFiles.renew
          finish
      overTls
      startOn
        | failed => print; exit status=1
      tlsFiles.securedBy
      print
      serve most=200
        | err => cannotStart; print; close it=socket; exit status=1
      tlsServer.currentIdentity
        | missing => close it=conn; finish
      tlsServer.agree seconds=10
        | failed => finish
      safeApp.client
      finish
