module
public import Tsunagi.Log
public import Tsunagi.TlsFiles
public import Tsunagi.Data.Sha256
public import TsunagiHttp
/-! What the calendar programs log: who has asked for what, and what went wrong. **The address of a calendar is its secret**, so no line has a path, a key, or anything that people have written. A calendar has a sign instead, from which nobody gets the key: it is the same in all lines, so one can see what belongs together, and whoever knows a key can find its lines. -/

@[expose] public section
open Tsunagi

/-- The sign of a calendar: `printf %s KEY | sha256sum | cut -c1-8`. What cannot be a key has none. -/
def signOf (key : String) : String := if key.utf8ByteSize == 32 then ((hex.text (sha256.hash key.toUTF8)).take 8).toString else ""
/-- A key, of which a line shows only the sign. The sign takes longer than all else in a line, and is made only if the line is written. -/
structure Secret where
  key : String
instance : log.Shown Secret := ⟨fun s => .text (signOf s.key)⟩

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

/-- `status`: what the client gets, which is 304 if it has the same already -/
tsu function tally (request : http.Request, answer : http.Answer) -> ok (method : text, what : text, calendar : Secret, status : nat) :=
  let (what, key) := about request
  ok (request.method.take 10).toString what ⟨key⟩ (request.fresh (http.sound answer)).status
tsu function asked (request : http.Request) -> ok (what : text, calendar : Secret) := let (what, key) := about request; ok what ⟨key⟩
tsu function between (began : time, ended : time) -> ok (milliseconds : nat, seconds : nat) := let ms := ended.ms - began.ms; ok ms (ms / 1000)

/-- `milliseconds`: from the end of the head of the request until Linux had all of the answer, or the client has gone -/
tsu log answered info "answered" (client : address, method : text, what : text, calendar : Secret, status : nat, milliseconds : nat)
tsu log listens info "somebody listens" (client : address, calendar : Secret)
tsu log left info "listens no more" (client : address, calendar : Secret, seconds : nat)
tsu log unread warn "the body was too long, too late or made no sense, or the client has gone" (client : address, what : text, calendar : Secret)
/-- anybody can cause it, and scanners do so all the time -/
tsu log noTls debug "no agreement over TLS" (client : address)

end access

namespace calendar
tsu log started info "the calendars are here" (at_ : text)
tsu log open_ warn "others can connect, but there is no certificate: who sits on the way can read everything, also the addresses of the calendars"
tsu log secured info "answers over TLS" (library : text)
tsu log stops info "was asked to stop"
tsu log cannotStart error "cannot start" (why : text)
tsu log broken error "cannot go on" (why : text)
/-- there is no chance for a new key -/
tsu log noKey error "Linux gives no random bytes" (why : reason)
end calendar

/-! What `tlsFiles` has to say about the certificate goes into the log too. -/
namespace certificate
tsu log renewed info "certificate" (what : text)
tsu log bad error "certificate" (what : text)
end certificate
namespace certificateNews
tsu function lineOf (text : text) -> ok (what : text) := ok text.trimAscii.toString
tsu part good (text : text) -> ok
  lineOf
  certificate.renewed
  return ok
tsu part bad (text : text) -> ok
  lineOf
  certificate.bad
  return ok
end certificateNews
tsu use tlsFiles as certificates with tlsNews as certificateNews
