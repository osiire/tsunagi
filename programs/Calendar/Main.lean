module
public import Calendar.App
/-! Calendars that several people share in the browser: what one writes, the others see at once. `mkdir ~/calendars && cd ~/calendars && /path/to/calendar`, then open http://127.0.0.1:18090/ and make one. Its address holds a key that nobody can guess: whoever has the address can read and change the calendar, all others cannot. So give it only to those who should.

`calendar 0.0.0.0:18090` lets other computers in, or `[::]:18090` over IPv6 too. Put `.certificate.pem` and `.key.pem` into the directory then: without them it is HTTP, and who sits on the way can read the addresses.

The log goes to the standard output, see `Log.lean` for what is in it: who has asked for what, and what went wrong, but never the address of a calendar. A file `.log.conf` in the directory changes how it looks and how much there is: `format = json`, or `level httpLog = error` for a log without those who ask.

All is in the file `.calendars` there. With `Postgres.lean` it is in PostgreSQL. `Data.lean` has the rules, `Desk.lean` keeps the calendars, `App.lean` answers the browsers, and `Page.lean` is what they get. -/

public section
open Tsunagi

tsu use app as safeApp with http as https, connection as served

/-- It comes back only if it cannot go on. -/
tsu part keeper -> never
  desk.keep
  giveUp

tsu part guest (conn : connection, seat : door.seat) -> ok
  noDelay
    | err => close it=conn; door.leave; return ok
  app.client
  door.leave
  return ok
tsu part safeGuest (conn : connection, seat : door.seat) -> ok
  noDelay
    | err => close it=conn; door.leave; return ok
  -- Without an address the client has gone already.
  peerAddress address=client
    | err => close it=conn; door.leave; return ok
  tlsServer.currentIdentity
    | missing => close it=conn; door.leave; return ok
  -- Another thread signs, so that who listens already does not wait.
  tlsServer.agreeApart seconds=10
    | failed => access.noTls; door.leave; return ok
  safeApp.client
  door.leave
  return ok

tsu logged main
  nameProcess name="calendar"
  arguments
    | err => reasonText text=why; giveUp
  where_
    | bad => usage_; print; exit status=2
  untilStopped.spawn
  keeper.spawn
  desk.waitOpen
  tlsFiles.load
    | bad => giveUp
    | none =>
      startOn
        | failed => giveUp
      sayPlain
      repeat
        door.next most=1000
          | over => door.rest
          | failed => breakDown
        guest.spawn
    | tls =>
      tlsFiles.renew.spawn
      startOn
        | failed => giveUp
      sayTls
      repeat
        door.next most=1000
          | over => door.rest
          | failed => breakDown
        safeGuest.spawn
