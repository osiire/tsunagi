module
public import Tsunagi.Log
public import Tsunagi.TlsFiles
public import Tsunagi.Data.Sha256
public import TsunagiHttp
/-! What the calendar programs log: who has asked for what, which the library writes (`httpLog`), and what went wrong. **The address of a calendar is its secret**, so no line has a path, a key, or anything that people have written. A calendar has a sign instead, from which nobody gets the key: it is the same in all lines, so one can see what belongs together, and whoever knows a key can find its lines. Only `level postgres = debug`, or `level = debug` for all, puts everything that the database is asked into the log, with the keys and what people have written. -/

@[expose] public section
open Tsunagi

/-- The sign of a calendar: `printf %s KEY | sha256sum | cut -c1-8`. What cannot be a key has none. -/
def signOf (key : String) : String := if key.utf8ByteSize == 32 then ((hex.text (sha256.hash key.toUTF8)).take 8).toString else ""

namespace access

/-- What a request is about, in a word of ours, and the key in it. -/
def about (r : http.Request) : String × String := match r.path.splitOn "/" with
  | ["", ""] => ("start", "")
  | ["", "app.js"] => ("script", "")
  | ["", "style.css"] => ("style", "")
  | ["", "new"] => ("new", "")
  | ["", "c", key] => ("page", key)
  | ["", "c", key, what] => (if ["events", "calendar.ics", "put", "remove", "name"].contains what then what else "unknown", key)
  | _ => ("unknown", "")

/-- what the access log of the library shows of a request, in place of its path. The sign takes longer than all else in a line, and is made only if one is written -/
tsu function what -> ok (what : httpLog.Show) := ok fun r => let (what, key) := about r; [("what", log.shown what), ("calendar", log.shown (signOf key))]

/-- anybody can cause it, and scanners do so all the time -/
tsu log noTls debug "no agreement over TLS" (client : address)

end access

namespace calendar
tsu log started info "the calendars are here" (at_ : text)
tsu log open_ warn "others can connect, but there is no certificate: who sits on the way can read everything, also the addresses of the calendars"
tsu log secured info "answers over TLS" (library : text)
tsu log stops info "was asked to stop"
tsu log leaves warn "some had no whole answer when the time was over" (tasks : nat)
tsu log cannotStart error "cannot start" (why : text)
tsu log broken error "cannot go on" (why : text)
/-- there is no chance for a new key -/
tsu log noKey error "Linux gives no random bytes" (why : reason)
end calendar
