module
public import MemoFile
public import TsunagiHttp.Https
/-! What the memo programs have in common: the clients, and the certificate. Memos are kept by `memoFile`, if nothing else is said. -/

@[expose] public section
open Tsunagi

/-- over TLS or not; `scheme` is how addresses begin then -/
tsu function plain -> ok (scheme : text) := ok "http://"
tsu function overTls -> ok (scheme : text) := ok "https://"
tsu function thePort (scheme : text) -> ok (port : nat, text : text) := ok port s!"memos: {scheme}127.0.0.1:{port}/\n"

tsu function cannotStart (why : reason) -> ok (text : text) := ok s!"memo cannot start: {why.text}\n"

/-- `foreign`: another site made the browser send this -/
tsu function route (request : http.Request, scheme : text) -> look (view : View) | post (action : text) | style | nowhere | foreign | bad :=
  let r := request
  if !ours.contains r.host then foreign
  else if r.method == "POST" then
    if !(r.all "origin").all fun o => ours.any fun h => o == scheme ++ h then foreign
    else if ["/add", "/save", "/trash", "/restore", "/purge"].contains r.target then post r.target else nowhere
  else if !r.reads then bad
  else match fields r.query with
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
  match (String.fromUTF8? body).bind fields with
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

tsu function wrongPair -> ok (text : text) := ok "memo cannot start: .certificate.pem and .key.pem do not belong together.\n"
tsu function noOpenssl -> ok (text : text) := ok "memo cannot start: there is no OpenSSL for HTTPS (libssl.so.4 or libssl.so.3).\n"
tsu function securedBy (version : text) -> ok (text : text) := ok s!"secrets by {version}\n"

/-- The two files as they were when we last looked. -/
structure Files where
  certificate : ByteArray := .empty
  key : ByteArray := .empty
tsu cell seen : Files := {}
tsu function note (certificate : bytes, key : bytes) -> ok writes seen := ok ⟨certificate, key⟩
tsu function another (certificate : bytes, key : bytes) -> yes | no writes seen :=
  if seen.certificate == certificate && seen.key == key then no seen else yes ⟨certificate, key⟩
tsu function renewed -> ok (text : text) := ok "There is a new certificate, and it is used from now on.\n"
tsu function notRenewed -> ok (text : text) := ok "The files of the certificate have changed, but do not belong together. The one from before stays.\n"

/-- looks every ten seconds whether there is a new certificate. If its files do not fit together, perhaps since only one of them has been written yet, all stays as it is -/
tsu part renew -> never
  repeat
    after seconds=10
    sleepUntil
    loadFile name=".certificate.pem" data=certificate
      | missing | err => continue
    loadFile name=".key.pem" data=key
      | missing | err => continue
    another
      | no => continue
    identityIn
      | bad => notRenewed; print; continue
    tlsServer.setIdentity
    renewed
    print

/-- the files for TLS, if there are any; without them it is as before -/
tsu part certificate -> tls (version : text) | none | bad (text : text)
  loadFile name=".certificate.pem" data=certificate
    | missing => return none
    | err => wrongPair; return bad
  loadFile name=".key.pem" data=key
    | missing | err => wrongPair; return bad
  tls.library
    | missing => noOpenssl; return bad
  identityIn
    | bad => wrongPair; return bad
  tlsServer.setIdentity
  note
  return tls

tsu part startOn (scheme : text) -> ok (socket : listener) | failed (text : text)
  thePort
  net.listenOn
    | failed => cannotStart; return failed
  print
  return ok
