module
public import Tsunagi
public import Tsunagi.Log
public import Tsunagi.Config
public import TsunagiHttp
public import TsunagiPostgres
public import TsunagiOidc
/-! A web page for those who log in with Microsoft Entra ID and are in a table of PostgreSQL. It is for the platform "Web", with a client secret; `../Spa/Main.lean` has the login for "Single-page application". Entra ID says who somebody is, and the table says who may come in:

    create table staff (oid uuid primary key, name text not null)

The table is asked at every request. So who is taken out of it is out at once, though the browser still has its cookie. Who is not in it sees their own object ID, to give it to whoever looks after the table.

The settings are in `.staff.conf` in the directory where it runs, or in the environment, such as `STAFF_LOGIN_SECRET`. `staff sample > .staff.conf` writes a file to begin with. It speaks HTTP and is for this computer only: something before it must do HTTPS, such as nginx or a load balancer. -/

@[expose] public section
open Tsunagi

structure Config where
  /-- Where it listens. The outside must reach it only over HTTPS. -/
  address : Address := ⟨.four 0x7f000001, 18092⟩
  login : oidc.Config
  database : postgresSettings.Config
def wrong (c : Config) : List String := c.login.wrong ++ c.database.wrong
tsu config settings of Config file ".staff.conf" environment "STAFF" check wrong
tsu function taken (config : Config) -> ok (address : address, login : oidc.Config, database : postgresSettings.Config) := ok config.address config.login config.database
tsu function asked (arguments : texts) -> start | sample | bad := match arguments with | [] => start | ["sample"] => sample | _ => bad

namespace staff
tsu log started info "is here" (address : address)
tsu log cannotStart error "cannot start" (why : text)
tsu log arrived info "somebody has logged in" (oid : text)
tsu log notIn warn "somebody could not log in" (why : text)
tsu log stranger warn "somebody who is not in the table wanted to come in" (oid : text)
tsu log stops info "was asked to stop"
tsu log leaves warn "some had no whole answer when the time was over" (tasks : nat)
tsu log noTable error "the table cannot be asked, so nobody gets in" (why : text)
end staff

/-! ## Pages -/

def page (status : Nat) (body : http.Html) : http.Answer :=
  oidc.private_ ((http.Answer.html ((http.Html.fixed "<!doctype html><meta charset=\"utf-8\"><title>Staff</title>" ++ body).raw ++ "\n") status).with "Content-Security-Policy" "default-src 'none'; form-action 'self' https:; frame-ancestors 'none'")
def leaving : http.Html := .fixed "<form method=\"post\" action=\"/leave\"><button>Log out</button></form>"

tsu function route (request : http.Request) -> back | leave | start | foreign | nowhere :=
  if request.foreign then foreign else
  match request.method, request.path with
  | "GET", "/login/back" => back
  | "POST", "/leave" => leave
  | _, "/" => if request.reads then start else nowhere
  | _, _ => nowhere
tsu function startPage (name : text) -> ok (answer : http.Answer) := ok (page 200 (.fixed "<p>Hello, " ++ .esc name ++ .fixed ".</p>" ++ leaving))
tsu function strangerPage (user : oidc.User) -> ok (answer : http.Answer, oid : text) :=
  ok (page 403 (.fixed "<p>You are logged in as " ++ .esc user.account ++ .fixed ", but you may not use this. Ask for it, and say that your object ID is <code>" ++ .esc user.oid ++ .fixed "</code>.</p>" ++ leaving)) user.oid
tsu function laterPage -> ok (answer : http.Answer) := ok (page 503 (.fixed "<p>This does not work just now. Try again later.</p>"))
tsu function notFromThere -> ok (answer : http.Answer) := ok (page 403 (.fixed "<p>This cannot be used from another site.</p>"))
tsu function nothingHere -> ok (answer : http.Answer) := ok (page 404 (.fixed "<p>There is nothing here.</p>"))
tsu function oidOf (user : oidc.User) -> ok (oid : text) := ok user.oid

/-! ## Who may come in -/

tsu function rowOf (user : oidc.User) -> ok (sql : postgres.Sql) := ok sql!"select name from staff where oid = {user.oid}::uuid"
tsu function nameIn (rows : postgres.Rows) -> yes (name : text) | no | bad :=
  match rows.all (fun r => r.get (α := String) 0) with
  | some [name] => yes name
  | some [] => no
  | _ => bad
tsu function safeText (problem : postgres.Problem) -> ok (why : text) := ok problem.safeText
tsu function oddRows -> ok (why : text) := ok "this is not the table that was expected"

/-- lets in who is logged in and in the table. `no`: the answer for all others -/
tsu part admit (request : http.Request) -> yes (name : text) | no (answer : http.Answer)
  oidc.who
    | unknown => oidc.enter; return no
  rowOf
  postgres.poolQuery seconds=5
    | refused => safeText; staff.noTable; laterPage; return no
    | none | lost => staff.noTable; laterPage; return no
  nameIn
    | no => strangerPage; staff.stranger; return no
    | bad => oddRows; staff.noTable; laterPage; return no
  return yes

tsu part answerTo (request : http.Request) -> ok (answer : http.Answer)
  route
    | nowhere => nothingHere; return ok
    | foreign => notFromThere; return ok
    | leave => oidc.leave; return ok
    | back =>
      oidc.back seconds=10
        | no => staff.notIn; return ok
      oidOf
      staff.arrived
      return ok
    | start =>
      admit
        | no => return ok
      startPage
      return ok

tsu part client (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    answerTo
    http.reply seconds=20
      | over => return done

/-! ## The begin -/

tsu part giveUp (why : text) -> never
  staff.cannotStart
  log.exit status=2

/-- Ends the program at Ctrl-C and SIGTERM. Requests that are here have eight seconds, since Docker kills after ten. -/
tsu part untilStopped -> never
  http.untilStopped
    | failed => reasonText text=why; giveUp
  staff.stops
  tell key=9
  http.drain seconds=8
    | late => staff.leaves
  log.exit status=0

/-- `untilStopped` ends the program, and `main` waits for that: if it were over, the program would be too. -/
tsu part rest -> never
  repeat
    after seconds=3600
    sleepUntil

tsu logged main (outside : outside)
  arguments
    | err => reasonText text=why; giveUp
  asked
    | bad => print text="usage: staff [sample]\n"; exit status=2
    | sample =>
      settings.sample
      write text=text
        | ok => exit status=0
        | err => exit status=1
  settings.load
    | bad => giveUp
  taken
  oidc.setUp config=login
    | failed => giveUp
  postgresSettings.take config=database
    | failed => giveUp
  untilStopped.spawn
  net.listenAt
    | failed => reasonText text=why; giveUp
  staff.started
  serveOrTold most=200 key=9
    | told => close it=socket; rest
    | err => close it=socket; reasonText text=why; giveUp
  client
  finish
