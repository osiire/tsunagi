module
public import Calendar.Desk
public import Calendar.Page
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
  let key := hex.text data
  match name with
  | some name => if name.isEmpty || name.length > 100 then bad else ok (.new key name) key
  | none => bad
tsu function made (outcome : desk.Outcome, key : text) -> ok (answer : http.Answer) :=
  ok (match outcome with | .done _ => calendar.private_ (json.Value.answer (.object [("key", key)])) | o => o.answer)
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
tsu part events (conn : http.owing, key : text, name : text, seen : nat, client : address, calendar : Secret) -> over
  afterMilliseconds milliseconds=0 deadline=began
  access.listens
  room.enter
  tell key=3
  listen
  room.leave
  tell key=3
  afterMilliseconds milliseconds=0 deadline=ended
  access.between
  access.left
  return over

/-- the answer to a request. `over` is in the log already -/
tsu part answer (conn : http.owing, request : http.Request, client : address) -> done (conn : http.owing, answer : http.Answer) | over
  access.asked
  route
    | page => page; return done
    | script => script; return done
    | style => style; return done
    | nowhere => nothingHere; return done
    | foreign => notFromThere; return done
    | bad => noSense; return done
    | make =>
      http.takeBody most=2000 seconds=10
        | over => access.unread; return over
      random size=16
        | err => calendar.noKey; noKey; return done
      newOne
        | bad => noSense; return done
      desk.settle
      made
      return done
    | change =>
      -- A note of 4000 letters, each written as nine or twelve bytes.
      http.takeBody most=60000 seconds=20
        | over => access.unread; return over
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

/-- one client, from its first word to the end. What `http` refuses itself, since it is no request, is not in the log -/
tsu part client (conn : connection, client : address) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    afterMilliseconds milliseconds=0 deadline=began
    answer
      | over => return done
    access.tally
    http.reply seconds=20
      -- Most often since the client did not want to stay.
      | over => afterMilliseconds milliseconds=0 deadline=ended; access.between; access.answered; return done
    afterMilliseconds milliseconds=0 deadline=ended
    access.between
    access.answered

end app

/-! ## The begin -/

tsu function where_ (arguments : texts) -> ok (address : address) | bad :=
  match arguments with
  | [] => match Address.read "127.0.0.1:18090" with | some a => ok a | none => bad
  | [s] => match Address.read s with | some a => ok a | none => bad
  | _ => bad
tsu function usage_ -> ok (text : text) := ok "usage: calendar [ADDRESS:PORT], such as 127.0.0.1:18090 (only this computer) or 0.0.0.0:18090 (others too)\n"
def isHere (a : Address) : Bool := a.text.startsWith "127." || a.text.startsWith "[::1]"
tsu function placeOf_ (address : address) -> here (at_ : text) | everywhere (at_ : text) := if isHere address then here address.text else everywhere address.text
tsu function overHttp (at_ : text) -> ok (at_ : text) := ok s!"http://{at_}/"
tsu function overTls (address : address) -> ok (at_ : text) := ok s!"https://{address.text}/"
tsu function plainly (text : text) -> ok (why : text) := ok text.trimAscii.toString

/-- says in the log where the calendars are. `library`: whose secrets it has -/
tsu part sayPlain (address : address) -> ok
  placeOf_
    | everywhere => calendar.open_
  overHttp
  calendar.started
  return ok
tsu part sayTls (address : address, version : text) -> ok
  calendar.secured library=version
  overTls
  calendar.started
  return ok

/-- ends the program, once the log says why -/
tsu part giveUp (why : text) -> never
  calendar.cannotStart
  log.exit status=1 seconds=5
  return never
tsu part breakDown (why : reason) -> never
  reasonText text=why
  calendar.broken
  log.exit status=1 seconds=5
  return never

/-- takes the port, and gives away the rights that are not needed from now on -/
tsu part startOn (address : address) -> ok (socket : listener) | failed (why : text)
  net.listenAt
    | failed => reasonText text=why; return failed
  harden
    | err => close it=socket; reasonText text=why; return failed
  -- No file outside of this directory, and no other program.
  confine
    | err => close it=socket; reasonText text=why; return failed
  limitOpen most=1300
    | err => close it=socket; reasonText text=why; return failed
  -- Most of the places are for browsers that listen.
  http.limitIdle most=200
  https.limitIdle most=200
  return ok

/-- ends the program at Ctrl-C and SIGTERM -/
tsu part untilStopped -> never
  openSignals
    | err => breakDown; return never
  repeat
    after seconds=3600
    waitRead conn=signals
      | timeout => continue
      | err => close it=signals; breakDown; return never
    nextSignal
      | again | reload => continue
      | err => close it=signals; breakDown; return never
      -- What somebody was told is on the disk. So there is nothing to do but to write the log.
      | stop => close it=signals; calendar.stops; log.exit status=0 seconds=5; return never
