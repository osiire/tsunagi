# Login with Microsoft Entra ID for Tsunagi

People log in with the account of their company (OpenID Connect, authorization code with PKCE). Entra ID says who somebody is. **Whether they may come in is for your program to decide**, for example with a table of object IDs.

```toml
[[require]]
name = "tsunagi-oidc"
git = "https://github.com/osiire/tsunagi"
subDir = "oidc"
rev = "v0.4.0"
```

This brings `tsunagi` and `tsunagi-http` along.

```lean
module
public import Tsunagi
public import Tsunagi.Log
public import TsunagiHttp
public import TsunagiOidc
@[expose] public section
open Tsunagi

structure Config where
  address : Address := ⟨.four 0x7f000001, 18209⟩
  login : oidc.Config
def wrong (c : Config) : List String := c.login.wrong
tsu config settings of Config file ".door.conf" environment "DOOR" check wrong
tsu function taken (config : Config) -> ok (address : address, login : oidc.Config) := ok config.address config.login

tsu log cannotStart error "cannot start" (why : text)
tsu log notIn warn "somebody could not log in" (why : text)

tsu function route (request : http.Request) -> back | other | foreign := if request.foreign then foreign else if request.path == "/login/back" then back else other
tsu function notFromThere -> ok (answer : http.Answer) := ok (.text "This cannot be used from another site.\n" 403)
tsu function hello (user : oidc.User) -> ok (answer : http.Answer) := ok (oidc.private_ (.text s!"hello, {user.name}\n"))

tsu part answerTo (request : http.Request) -> ok (answer : http.Answer)
  route
    | back =>
      oidc.back seconds=10
        | no => notIn; return ok
      return ok
    | foreign => notFromThere; return ok
  oidc.who
    | unknown => oidc.enter; return ok
  -- Everybody of the tenant gets here. Look now whether `user.oid` may come in.
  hello
  return ok

tsu logged main (outside : outside)
  settings.load
    | bad => cannotStart; log.exit status=2
  taken
  oidc.setUp config=login
    | failed => cannotStart; log.exit status=2
  net.listenAt
    | failed => reasonText text=why; cannotStart; log.exit status=2
  serve most=100
    | err => close it=socket; log.exit status=1
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => finish
    answerTo
    http.reply seconds=10
      | over => finish
```

| Words | For |
|---|---|
| `oidc.setUp` | once, before `confine`: takes the settings and reads the certificates of those who are trusted |
| `oidc.who` | who has sent this request, an `oidc.User`, or `unknown`. It asks nobody, and only looks at the cookie |
| `oidc.enter` | the answer for `unknown`. A page goes to Entra ID and comes back to where it was. Pictures, scripts and all but `GET` and `HEAD` get a 401 |
| `oidc.back` | the answer for `GET /login/back`. It asks Entra ID, so it takes a while. `no` has `why` for the log |
| `oidc.leave` | the answer that logs out, here and at Entra ID. Only for `POST` |

An `oidc.User` has `oid`, `name` and `account`. **Know people by `oid` alone**: it stays the same for ever and is a `uuid` for PostgreSQL. `name` and `account` are only for people to read, since they can change, and an account can go to somebody else.

`../programs/Staff/Main.lean` lets in only who is in a table of PostgreSQL. It asks at every request, so who is taken out is out at once. Who is not in it sees their own object ID, to pass it on to whoever looks after the table.

## Redirect URI under "Single-page application"

Entra ID then gives the token only to a script in a browser, and there is no client secret. Set `login.spa = true`. The browser fetches the token with PKCE and sends it to the program, which checks its signature against the keys of Entra ID. `oidc.who`, `oidc.enter` and `oidc.leave` are as above; in place of `oidc.back` there are two:

| Words | For |
|---|---|
| `oidc.page` | the answer for the callback: a page whose script fetches the token. It asks nobody |
| `oidc.accept` | the answer for `POST /login/token` (`oidc.tokenTo`). It reads the body, so it needs `conn : http.owing`, and can end with `over` |

    tsu function route (request : http.Request) -> back | token | foreign | other :=
      if request.foreign then foreign else
      if request.method == "POST" && request.path == oidc.tokenTo then token else
      if request.method == "GET" && oidc.returns request then back else other

`login.callback` is the path of the redirect URI, `/login/back` if nothing is said. With `callback = /` the redirect URI is `home` as it stands, such as `https://localhost:3000`. The whole program is `../programs/Spa/Main.lean`.

Use the usual way ("Web") if you can. Without a secret, Entra ID cannot tell your program from another that uses its client ID, and the check of the signature is one more thing that must be right.

## In Entra ID

1. Register an application, for accounts in this organizational directory only.
2. Add the platform "Web" with the redirect URI `https://app.example.com/login/back`: the `home` of the settings with `/login/back` behind it. Entra ID also takes `http://localhost`, to try it.
3. Make a client secret, and note when it ends. After that day nobody can log in, and the log says `AADSTS7000222`.
4. Take the directory (tenant) ID, the application (client) ID and the value of the secret into the settings.

## Settings

    login.tenant = 8a1f5c1e-0d3b-4c5e-9f57-2b1f0c9d7e11
    login.client = 11111111-2222-3333-4444-555555555555
    login.secret = ...
    login.home = https://app.example.com
    login.key = ...
    login.lasts = 8h

- `key` is what the cookies are signed with: `openssl rand -base64 32`. **Whoever has it can be anybody**, so treat it like a password. Several servers behind one address need the same one. With a new one, all have to log in again.
- `home` must be HTTPS, except for `localhost`. The program itself can speak plain HTTP if a proxy or a load balancer before it does the TLS.
- The program must reach `login.microsoftonline.com` on port 443, and on port 80 the servers with the lists of certificates that were called back.
- The clock of the computer may be wrong by five minutes, not more.

## What is looked at

- That it was this browser that began the login (`state`), that the token is for this login (`nonce`), and that the code is of no use for others (PKCE).
- That the token is from your tenant and for your program, and is not over. It comes from Entra ID itself over TLS, whose certificate must be good and not called back. So its signature is not looked at, which OpenID Connect Core 3.1.3.7 allows. Never give `userIn` a token that came in another way.
- With `spa`, the token comes through the browser. It must be signed with RS256 by a key that Entra ID shows, with 2048 bits or more, and everything above is looked at too. The `nonce` binds it to the cookie of the browser that began the login.
- After the login the browser goes only to a page of this server (`backTo_ours`, proved).
- `SameSite=Lax` keeps the cookie away from forms on other sites, but not from those on other computers of the same domain. So refuse what is `request.foreign` (see `../http/README.md`), and change nothing at a `GET`, since links from other sites do have the cookie.

What is missing is in `../LIMITS.md`. The tests are `tests/oidc.py`, `tests/oidcspa.py` (`spa`), and `tests/postgres/staff.py` with a real PostgreSQL.
