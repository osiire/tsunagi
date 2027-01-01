module
public import Tsunagi
public import Tsunagi.Log
public import Tsunagi.Config
public import TsunagiHttp
public import TsunagiOidc
/-! Login with Microsoft Entra ID for a redirect URI that is under "Single-page application": there is no client secret, and the browser fetches the token. Everybody of the tenant gets in; see `../Staff/Main.lean` for a table of who may.

The settings are in `.spa.conf` in the directory where it runs, or in the environment, such as `SPA_LOGIN_CLIENT`. With `login.spa = true`, and `login.callback` if the redirect URI has another path. It speaks HTTP and is for this computer only: something before it must do HTTPS. -/

@[expose] public section
open Tsunagi

structure Config where
  address : Address := ⟨.four 0x7f000001, 18094⟩
  login : oidc.Config
def wrong (c : Config) : List String := c.login.wrong ++ (if c.login.spa then [] else ["this program needs login.spa = true"])
tsu config settings of Config file ".spa.conf" environment "SPA" check wrong
tsu function taken (config : Config) -> ok (address : address, login : oidc.Config) := ok config.address config.login

tsu log cannotStart error "cannot start" (why : text)
tsu log notIn warn "somebody could not log in" (why : text)
tsu log arrived info "somebody has logged in" (oid : text)

tsu function route (request : http.Request) -> back | token | leave | foreign | other :=
  if request.foreign then foreign else
  if request.method == "POST" && request.path == oidc.tokenTo then token else
  if request.method == "POST" && request.path == "/leave" then leave else
  if request.method == "GET" && oidc.returns request then back else other
tsu function notFromThere -> ok (answer : http.Answer) := ok (.text "This cannot be used from another site.\n" 403)
tsu function hello (user : oidc.User) -> ok (answer : http.Answer) :=
  ok (oidc.private_ (.text s!"Logged in.\nname: {user.name}\naccount: {user.account}\noid: {user.oid}\n"))
tsu function oidOf (user : oidc.User) -> ok (oid : text) := ok user.oid

tsu part answerTo (conn : http.owing, request : http.Request) -> ok (conn : http.owing, answer : http.Answer) | over
  route
    | back =>
      oidc.page
        | no => notIn; return ok
      return ok
    | token =>
      oidc.accept seconds=10
        | no => notIn; return ok
        | over => return over
      oidOf
      arrived
      return ok
    | leave => oidc.leave; return ok
    | foreign => notFromThere; return ok
    | other =>
      oidc.who
        | unknown => oidc.enter; return ok
      hello
      return ok

tsu part client (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    answerTo
      | over => return done
    http.reply seconds=20
      | over => return done

tsu part guest (conn : connection, seat : door.seat) -> done
  client
  door.leave
  return done

tsu logged main (outside : outside)
  settings.load
    | bad => cannotStart; log.exit status=2
  taken
  oidc.setUp config=login
    | failed => cannotStart; log.exit status=3
  net.listenAt
    | failed => reasonText text=why; cannotStart; log.exit status=4
  repeat
    door.next most=100
      | over | failed => log.exit status=5
    guest.spawn
