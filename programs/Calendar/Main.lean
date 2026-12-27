module
public import Calendar.App
/-! Calendars that several people share in the browser: what one writes, the others see at once. `mkdir ~/calendars && cd ~/calendars && /path/to/calendar`, then open http://127.0.0.1:18090/ and make one. Its address holds a key that nobody can guess: whoever has the address can read and change the calendar, all others cannot. So give it only to those who should.

`calendar 0.0.0.0:18090` lets other computers in, or `[::]:18090` over IPv6 too. Put `.certificate.pem` and `.key.pem` into the directory then: without them it is HTTP, and who sits on the way can read the addresses.

The log goes to the standard output, see `Log.lean` for what is in it: who has asked for what, and what went wrong, but never the address of a calendar. A file `.log.conf` in the directory changes how it looks and how much there is: `format = json`, or `level access = warn` for a log without those who ask.

All is in the file `.calendars` there. With `Postgres.lean` it is in PostgreSQL. `Data.lean` has the rules, `Desk.lean` keeps the calendars, `App.lean` answers the browsers, and `Page.lean` is what they get. -/

public section
open Tsunagi

tsu use app as safeApp with http as https, connection as served

tsu logged main
  nameProcess name="calendar"
  arguments
    | err => reasonText text=why; giveUp
  where_
    | bad => usage_; print; exit status=2
  split
    | new =>
      untilStopped
  split
    | new =>
      desk.keep
      giveUp
  desk.waitOpen
  tlsFiles.load
    | bad => giveUp
    | none =>
      startOn
        | failed => giveUp
      sayPlain
      serveOrTold most=1000 key=9
        | told => close it=socket; finish
        | err => close it=socket; breakDown
      noDelay
        | err => close it=conn; finish
      -- Without an address the client has gone already.
      peerAddress address=client
        | err => close it=conn; finish
      access.ofClient
      app.client
      finish
    | tls =>
      split
        | new =>
          tlsFiles.renew
      startOn
        | failed => giveUp
      sayTls
      serveOrTold most=1000 key=9
        | told => close it=socket; finish
        | err => close it=socket; breakDown
      noDelay
        | err => close it=conn; finish
      -- Without an address the client has gone already.
      peerAddress address=client
        | err => close it=conn; finish
      tlsServer.currentIdentity
        | missing => close it=conn; finish
      -- Another thread signs, so that who listens already does not wait.
      tlsServer.agreeApart seconds=10
        | failed => access.noTls; finish
      access.ofClient
      safeApp.client
      finish
