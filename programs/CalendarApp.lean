module
public import CalendarDesk
public import CalendarPage
public import Certificate
public import TsunagiHttp.Https
/-! What the calendar programs have in common: the clients, and how it begins. Calendars are kept by `desk`, if nothing else is said. -/

@[expose] public section
open Tsunagi

tsu function route (request : http.Request) -> page | script | style | make | events (key : text, name : text, seen : nat) | change (act : text, key : text) | feed (key : text) | nowhere | foreign | bad :=
  let r := request
  -- The key is a secret that other sites do not know, but anybody can ask for a new calendar.
  if r.method == "POST" && !(r.all "origin").all (fun o => o.toLower == "http://" ++ r.host || o.toLower == "https://" ++ r.host) then foreign else
  match r.path.splitOn "/", r.method == "POST", r.reads with
  | ["", ""], false, true | ["", "c", _], false, true => page
  | ["", "app.js"], false, true => script
  | ["", "style.css"], false, true => style
  | ["", "new"], true, _ => make
  | ["", "c", key, "events"], false, true => match r.fields with
    | .none => bad
    | .some f =>
      let name := calendar.line ((f.lookup "name").getD "")
      -- Who was cut off says what it has heard last.
      events key (String.ofList (name.toList.take 40)) (((r.header "last-event-id").bind (·.toNat?)).getD 0)
  | ["", "c", key, "calendar.ics"], false, true => feed key
  | ["", "c", key, act], true, _ => if ["put", "remove", "name"].contains act then change act key else nowhere
  | _, _, _ => nowhere

/-- Changes with what is in the page, so that a browser asks again but need not load it again. -/
def tagOf (s : String) : String := s!"\"{(calendar.checksum s.toUTF8).toNat}\""
def fixedAnswer (type body : String) : http.Answer :=
  { type := type ++ "; charset=utf-8", body := body.toUTF8, packs := true, headers := [("ETag", tagOf body), ("Cache-Control", "no-cache"), ("X-Content-Type-Options", "nosniff"),
    -- The address of a calendar must not go to other sites.
    ("Referrer-Policy", "same-origin"),
    ("Content-Security-Policy", "default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self'; img-src data:; form-action 'none'; base-uri 'none'; frame-ancestors 'none'")] }
def thePage : http.Answer := fixedAnswer "text/html" calendar.page
def theScript : http.Answer := fixedAnswer "text/javascript" calendar.script
def theStyle : http.Answer := fixedAnswer "text/css" calendar.style
tsu function page -> ok (answer : http.Answer) := ok thePage
tsu function script -> ok (answer : http.Answer) := ok theScript
tsu function style -> ok (answer : http.Answer) := ok theStyle

tsu function nothingHere -> ok (answer : http.Answer) := ok (calendar.private_ (.text "There is nothing here.\n" 404))
tsu function notFromThere -> ok (answer : http.Answer) := ok (calendar.private_ (.text "This cannot be used from another site.\n" 403))
tsu function noSense -> ok (answer : http.Answer) := ok (calendar.private_ (.text "This request makes no sense.\n" 400))
tsu function noKey (why : reason) -> ok (answer : http.Answer) := ok (calendar.private_ (.text s!"There is no key: {why.text}\n" 503))

tsu function newOne (body : bytes, data : bytes) -> ok (wish : desk.Wish, key : text) | bad :=
  let name := (http.formOf body).bind (·.lookup "name") |>.map calendar.line
  let key := String.ofList (data.toList.flatMap fun b => [http.hexDigit (b.toNat / 16), http.hexDigit (b.toNat % 16)])
  match name with
  | some name => if name.isEmpty || name.length > 100 then bad else ok (.new key name) key
  | none => bad
tsu function made (outcome : desk.Outcome, key : text) -> ok (answer : http.Answer) :=
  ok (match outcome with | .done _ => calendar.private_ (http.Json.answer (.object [("key", key)])) | o => o.answer)
tsu function wishIn (act : text, key : text, body : bytes) -> ok (wish : desk.Wish) | bad :=
  match calendar.readWish act key body with | some w => ok w | none => bad
tsu function said (outcome : desk.Outcome) -> ok (answer : http.Answer) := ok outcome.answer
tsu function feedOf (kept : room.Calendar, seconds : nat) -> ok (answer : http.Answer) apart :=
  ok (calendar.private_ { type := "text/calendar; charset=utf-8", body := (kept.ical seconds).toUTF8 })

tsu function beginning -> ok (answer : http.Answer, shown : text) :=
  ok (calendar.private_ { type := "text/event-stream", body := http.quietEvent }) ""
tsu function quiet -> ok (data : bytes) := ok http.quietEvent

/-! What a browser may ask for. Taken once more for TLS. -/
namespace app

/-- tells one browser all that is new, until it goes -/
tsu part listen (conn : http.owing, key : text, seen : nat) -> over
  beginning
  http.replyStream seconds=10
    | over => return over
  repeat
    room.news
      | gone => http.breakOff; return over
      | none =>
        after seconds=15
        http.waitTold key=3
          | told => continue
          | over => return over
          | timeout => quiet
    http.more seconds=10
      | tooMuch => http.breakOff; return over
      | failed => return over

/-- the same, and the others see that somebody is here -/
tsu part events (conn : http.owing, key : text, name : text, seen : nat) -> over
  room.enter
  tell key=3
  listen
  room.leave
  tell key=3
  return over

/-- the answer to a request -/
tsu part answer (conn : http.owing, request : http.Request) -> done (conn : http.owing, answer : http.Answer) | over
  route
    | page => page; return done
    | script => script; return done
    | style => style; return done
    | nowhere => nothingHere; return done
    | foreign => notFromThere; return done
    | bad => noSense; return done
    | make =>
      http.takeBody most=2000 seconds=10
        | over => return over
      random size=16
        | err => noKey; return done
      newOne
        | bad => noSense; return done
      desk.settle
      made
      return done
    | change =>
      -- A note of 4000 letters, each written as nine or twelve bytes.
      http.takeBody most=60000 seconds=20
        | over => return over
      wishIn
        | bad => noSense; return done
      desk.settle
      said
      return done
    | feed =>
      desk.known
        | no => nothingHere; return done
        | failed => return done
      clock
      feedOf
      return done
    | events =>
      desk.known
        | no => nothingHere; return done
        | failed => return done
      events
      return over

/-- one client, from its first word to the end -/
tsu part client (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    answer
      | over => return done
    http.reply seconds=20
      | over => return done

end app

/-! ## The begin -/

tsu function where_ (arguments : texts) -> ok (address : address) | bad :=
  match arguments with
  | [] => match Address.read "127.0.0.1:18090" with | some a => ok a | none => bad
  | [s] => match Address.read s with | some a => ok a | none => bad
  | _ => bad
tsu function usage_ -> ok (text : text) := ok "usage: calendar [ADDRESS:PORT], such as 127.0.0.1:18090 (only this computer) or 0.0.0.0:18090 (others too)\n"
tsu function cannotStart (why : reason) -> ok (text : text) := ok s!"calendar cannot start: {why.text}\n"
def isHere (a : Address) : Bool := a.text.startsWith "127." || a.text.startsWith "[::1]"
tsu function plain (address : address) -> ok (text : text) :=
  ok (s!"calendar: http://{address.text}/\n" ++ if isHere address then "" else "Others can connect, but there is no certificate: who sits on the way can read everything, also the addresses of the calendars.\n")
tsu function overTls (address : address) -> ok (text : text) := ok s!"calendar: https://{address.text}/\n"

/-- takes the port, and gives away the rights that are not needed from now on -/
tsu part startOn (address : address, text : text) -> ok (socket : listener) | failed (text : text)
  net.listenAt
    | failed => cannotStart; return failed
  print
  harden
    | err => close it=socket; cannotStart; return failed
  -- No file outside of this directory, and no other program.
  confine
    | err => close it=socket; cannotStart; return failed
  limitOpen most=1300
    | err => close it=socket; cannotStart; return failed
  -- Most of the places are for browsers that listen.
  http.limitIdle most=200
  https.limitIdle most=200
  return ok

/-- ends the program at Ctrl-C and SIGTERM -/
tsu part untilStopped -> never
  openSignals
    | err => cannotStart; print; exit status=1
  repeat
    after seconds=3600
    waitRead conn=signals
      | timeout => continue
      | err => close it=signals; exit status=1
    nextSignal
      | again | reload => continue
      | err => close it=signals; exit status=1
      -- What somebody was told is on the disk. So there is nothing to do.
      | stop => close it=signals; exit status=0
