module
public import Memo.File
public import Tsunagi.Log
public import Tsunagi.TlsFiles
public import TsunagiHttp.Https
/-! What the memo programs have in common: the clients. Memos are kept by `memoFile`, if nothing else is said. -/

@[expose] public section
open Tsunagi

/-- over TLS or not; `scheme` is how addresses begin then -/
tsu function plain -> ok (scheme : text) := ok "http://"
tsu function overTls -> ok (scheme : text) := ok "https://"
tsu function thePort (scheme : text) -> ok (port : nat, at_ : text) := ok port s!"{scheme}127.0.0.1:{port}/"

/-! What the log says, besides what `tlsFiles` has to say. What people wrote is never in it. -/
namespace memo
tsu log started info "the memos are here" (at_ : text)
tsu log secured info "answers over TLS" (library : text)
tsu log cannotStart error "cannot start" (why : text)
tsu log stops info "was asked to stop"
tsu log leaves warn "some had no whole answer when the time was over" (tasks : nat)
end memo
/-- ends the program, once the log says why -/
tsu part giveUp (why : text) -> never
  memo.cannotStart
  log.exit status=1

/-- Ends the program at Ctrl-C and SIGTERM. Requests that are here have eight seconds, since Docker kills after ten. -/
tsu part untilStopped -> never
  http.untilStopped
    | failed => reasonText text=why; giveUp
  memo.stops
  tell key=9
  https.retire
  http.drain seconds=8
    | late => memo.leaves
  log.exit status=0

/-- `untilStopped` ends the program, and `main` waits for that: if it were over, the program would be too. -/
tsu part rest -> never
  repeat
    after seconds=3600
    sleepUntil

/-- `foreign`: another site made the browser send this -/
tsu function route (request : http.Request, scheme : text) -> look (view : View) | post (action : text) | style | nowhere | foreign | bad :=
  let r := request
  if !ours.contains r.host || r.foreign scheme then foreign
  else if r.method == "POST" then
    if ["/add", "/save", "/trash", "/restore", "/purge"].contains r.target then post r.target else nowhere
  else if !r.reads then bad
  else match r.fields with
  | none => bad
  | some f =>
    let number (x : String) := (f.lookup x).bind (·.toNat?)
    match r.path with
    | "/" => look (.home (cleaned ((f.lookup "q").getD "")) ((number "skip").getD 0) (number "gone"))
    | "/edit" => match number "id" with | some id => look (.edit id) | none => nowhere
    | "/trash" => look (.trash ((number "skip").getD 0))
    | "/style.css" => style
    | _ => nowhere

tsu function styleSheet -> ok (answer : http.Answer) := ok (reply 200 "text/css" "max-age=3600" style)

tsu function actionOf (action : text, body : bytes) -> ok (act : Action) | bad :=
  match http.formOf body with
  | none => bad
  | some f =>
    let number (x : String) := (f.lookup x).bind (·.toNat?)
    match action, number "id", (f.lookup "text").map cleaned with
    | "/add", _, some text => ok (.add text)
    | "/save", some id, some text => match number "rev" with | some rev => ok (.save id rev text) | none => bad
    | "/trash", some id, _ => ok (.trash id)
    | "/restore", some id, _ => ok (.restore id)
    | "/purge", some id, _ => ok (.purge id)
    | _, _, _ => bad

/-- 303: the browser asks for the page now, and to load it again sends nothing twice -/
tsu function goTo (to : text) -> ok (answer : http.Answer) := ok (.goTo to)
tsu function nothingHere -> ok (answer : http.Answer) := ok (.text "There is nothing here.\n" 404)
tsu function notFromThere -> ok (answer : http.Answer) := ok (.text "This cannot be used from another site.\n" 403)
tsu function noSense -> ok (answer : http.Answer) := ok (.text "This request makes no sense.\n" 400)

/-! What a browser may ask for. A program takes it once more for TLS, or for memos that are kept in another way, with `tsu use`. -/
namespace app

/-- does what a form says, and gives what there is to say about it -/
tsu part onForm (conn : http.owing, action : text) -> done (conn : http.owing, answer : http.Answer) | over
  http.takeBody most=1000000 seconds=30
    | over => return over
  actionOf
    | bad => noSense; return done
  clock
  memoFile.change
    | missing => nothingHere; return done
    | conflict | failed => return done
  goTo
  return done

/-- the answer to a request -/
tsu part answer (conn : http.owing, request : http.Request, scheme : text) -> done (conn : http.owing, answer : http.Answer) | over
  route
    | post =>
      onForm
        | over => return over
      return done
    | style => styleSheet; return done
    | nowhere => nothingHere; return done
    | foreign => notFromThere; return done
    | bad => noSense; return done
  memoFile.render
    | missing => nothingHere; return done
    | ok | failed => return done

/-- one client, from its first word to the end -/
tsu part client (conn : connection, scheme : text) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    answer
      | over => return done
    http.reply seconds=20
      | over => return done

end app

tsu part startOn (scheme : text) -> ok (socket : listener) | failed (why : text)
  thePort
  net.listenOn
    | failed => reasonText text=why; return failed
  memo.started
  return ok
