module
public import TsunagiOidc.Token
/-! The parts for a web server. `setUp` once at the beginning, then `who` for each request and `enter` if nobody is logged in. For the callback `back`, or with `spa` `page`, and `accept` for `POST /login/token`. -/

@[expose] public section
namespace Tsunagi.oidc

/-- Who we are for Entra ID, and whom we trust to say that it is Entra ID. -/
structure Ready where
  config : Config
  trust : Linux.Trust
abbrev Setting := Option Ready
tsu cell now_ : Setting := none

tsu function trustPlace (config : Config) -> ok (text : text) := ok config.trust
tsu function noTrust (config : Config) -> ok (why : text) := ok s!"{config.trust} is no file with certificates, or there is no OpenSSL"
tsu function keep (config : Config, trust : trust) -> ok writes now_ := ok (some ⟨config, trust⟩)
tsu function settled -> yes (config : Config, trust : trust) | no reads now_ :=
  match now_ with | some r => yes r.config r.trust | none => no

/-- takes the settings, and reads the certificates of those who are trusted. Say it before `confine`. Entra ID is not asked yet -/
tsu part setUp (outside : outside, config : Config) -> ok | failed (why : text)
  trustPlace
  placeOf
    | bad => noTrust; return failed
  loadFile
    | missing | err => noTrust; return failed
  trustIn
    | bad => noTrust; return failed
  keep
  return ok

tsu function whoIn (config : Config, request : http.Request, seconds : nat) -> known (user : User) | unknown :=
  match config.whoAsks request seconds with | some u => known u | none => unknown
/-- who has sent this request. That somebody is known does not say that they may do anything: that is for the program to decide -/
tsu part who (request : http.Request) -> known (user : User) | unknown
  settled
    | no => return unknown
  clock
  whoIn
    | unknown => return unknown
  return known

tsu function pageOrNot (request : http.Request) -> page | other := if isPage request then page else other
tsu function begun (config : Config, request : http.Request, data : bytes, seconds : nat) -> ok (answer : http.Answer) :=
  ok (config.begin request.target data seconds)
tsu function logInFirst -> ok (answer : http.Answer) := ok (private_ (.text "Log in first.\n" 401))
tsu function notNow -> ok (answer : http.Answer) := ok (private_ (.text "Nobody can log in now.\n" 503))

/-- the answer for somebody who is not logged in. A browser that wants a page goes to Entra ID, and comes back to that page. All else gets a 401 -/
tsu part enter (request : http.Request) -> ok (answer : http.Answer)
  pageOrNot
    | other => logInFirst; return ok
  settled
    | no => notNow; return ok
  random size=32
    | err => notNow; return ok
  clock
  begun
  return ok

tsu function returnedIn (config : Config, request : http.Request, seconds : nat) -> ok (asks : httpsClient.Request, seed : bytes, place : text) | no (why : text, answer : http.Answer) :=
  if config.spa then no "with `spa`, the callback needs `oidc.page`" (config.failed 500) else
  match config.returned request seconds with
  | .ok (b, code) => ok (config.question b.seed code) b.seed b.back
  | .error why => no why (config.failed 400)
tsu function identifiedIn (config : Config, reply : httpsClient.Reply, seed : bytes, place : text, seconds : nat) -> ok (user : User, answer : http.Answer) | no (why : text, answer : http.Answer) :=
  match config.identified reply seed seconds with
  | .ok u => ok u (config.welcome u place seconds)
  | .error why => no why (config.failed 502)
tsu function unreachable (config : Config, text : text) -> ok (why : text, answer : http.Answer) := ok s!"Entra ID cannot be asked: {text}" (config.failed 502)
tsu function noSettings -> ok (why : text) := ok "`oidc.setUp` was not called"

/-- the answer for `GET /login/back`, to which Entra ID sends the browser. It asks Entra ID who it is. `no` has why it did not work, for the log, and a page that says only that it did not. Some of `why` can come from outside. `seconds` is for each step -/
tsu part back (request : http.Request, seconds : nat) -> ok (user : User, answer : http.Answer) | no (why : text, answer : http.Answer)
  settled
    | no => noSettings; notNow; return no
  clock seconds=before
  returnedIn seconds=before
    | no => return no
  httpsClient.ask request=asks most=1000000
    | notAsked | failed => unreachable; return no
  clock seconds=after_
  identifiedIn seconds=after_
    | no => return no
  return ok

tsu function handedIn (config : Config, request : http.Request, seconds : nat) -> ok (answer : http.Answer) | no (why : text, answer : http.Answer) :=
  if !config.spa then no "`oidc.page` is only for `spa`" (config.failed 500) else
  match config.returned request seconds with
  | .ok (b, code) => ok (config.handOver b.seed code)
  | .error why => no why (config.failed 400)
/-- with `spa`, the answer for the callback, to which Entra ID sends the browser: a page whose script fetches the token and sends it to `POST /login/token`. It asks nobody. `no` is as for `back` -/
tsu part page (request : http.Request) -> ok (answer : http.Answer) | no (why : text, answer : http.Answer)
  settled
    | no => noSettings; notNow; return no
  clock
  handedIn
    | no => return no
  return ok

tsu function begunIn (config : Config, request : http.Request, seconds : nat) -> ok (asks : httpsClient.Request) | no (why : text, answer : http.Answer) :=
  if !config.spa then no "`oidc.accept` is only for `spa`" (config.failed 500) else
  match config.begunBy request seconds with
  | .ok _ => ok { url := config.keysAt }
  | .error why => no why (config.failed 400)
tsu function acceptedIn (config : Config, request : http.Request, body : bytes, reply : httpsClient.Reply, seconds : nat) -> ok (user : User, answer : http.Answer) | no (why : text, answer : http.Answer) :=
  match config.accepted request body reply seconds with
  | .ok (u, place) => ok u (config.welcome u place seconds)
  | .error why => no why (config.failed 502)
/-- with `spa`, the answer for `POST /login/token`, where the script of `page` sends the token. It asks Entra ID for its keys, and only if this browser has begun a login. `over`: the body was too long or too late, or the client has gone; and the connection is closed. `seconds` is for each step -/
tsu part accept (conn : http.owing, request : http.Request, seconds : nat) -> ok (conn : http.owing, user : User, answer : http.Answer) | no (conn : http.owing, why : text, answer : http.Answer) | over
  http.takeBody most=20000 seconds=10
    | over => return over
  settled
    | no => noSettings; notNow; return no
  clock seconds=before
  begunIn seconds=before
    | no => return no
  httpsClient.ask request=asks most=1000000
    | notAsked | failed => unreachable; return no
  clock seconds=after_
  acceptedIn seconds=after_
    | no => return no
  return ok

tsu function goodbyeOf (config : Config) -> ok (answer : http.Answer) := ok config.goodbye
/-- the answer that logs out, here and at Entra ID. Take it only for a `POST`, or a picture on another site could log people out -/
tsu part leave -> ok (answer : http.Answer)
  settled
    | no => notNow; return ok
  goodbyeOf
  return ok

end Tsunagi.oidc
