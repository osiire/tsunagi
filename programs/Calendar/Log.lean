module
public import Tsunagi.Log
public import Tsunagi.TlsFiles
public import Tsunagi.Data.Sha256
public import TsunagiHttp
/-! What the calendar programs log: who has asked for what, and what went wrong. **The address of a calendar is its secret**, so no line has a path, a key, or anything that people have written. A calendar has a sign instead, from which nobody gets the key: it is the same in all lines, so one can see what belongs together, and whoever knows a key can find its lines. Only `level postgres = debug`, or `level = debug` for all, puts everything that the database is asked into the log, with the keys and what people have written. -/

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

/-- what all lines about a client show -/
tsu function ofClient (client : address) -> ok (context : log.Fields) := ok (({} : log.Fields).and "client" client)
/-- what all lines about a request show. The sign takes longer than all else in a line, and is made only if one is written -/
tsu function asked (request : http.Request) -> ok (request : http.Request) :=
  ok { request with context := request.context.also fun _ =>
    let (what, key) := about request
    [("method", log.shown (request.method.take 10).toString), ("what", log.shown what), ("calendar", log.shown (signOf key))] }

/-- `status` is what the client got, which is 304 if it has the same already. `milliseconds`: from the end of the head of the request until Linux had all of the answer, or the client has gone. If the connection does not stay, the time to close it is in it too -/
tsu log answered info "answered" (request : http.Request, sent : http.Sent, milliseconds : nat)
tsu log listens info "somebody listens" (request : http.Request)
tsu log left info "listens no more" (request : http.Request, sent : http.Sent, milliseconds : nat)
/-- with the status 0 the client has gone before it was told anything -/
tsu log unread warn "the body was too long, too late or made no sense, or the client has gone" (request : http.Request, status : nat)
/-- no request that anybody could answer. Anybody can cause it, so it is no warning -/
tsu log refused info "this was no request, or it took too long" (context : log.Fields, status : nat)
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
