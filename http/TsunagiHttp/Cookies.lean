module
public import TsunagiHttp.Forms
/-! Cookies: what a browser keeps for us and shows again with each request. Whoever has the browser can read and change them, so what is in one proves nothing by itself. -/

@[expose] public section
namespace Tsunagi.http

/-- The cookies as the browser wrote them, in their order. -/
def Request.cookies (r : Request) : List (String × String) :=
  ((r.all "cookie").flatMap (·.splitOn ";")).filterMap fun c =>
    let c := trimmed c
    let name := (c.takeWhile (· != '=')).toString
    if name.length == c.length then none else some (name, (c.drop (name.length + 1)).toString)
/-- The value of a cookie that `setCookie` has made. If there are two with this name, the first one. -/
def Request.cookie (r : Request) (name : String) : Option String := (r.cookies.lookup name).bind fieldValue

/-- Gives the browser a cookie for `seconds`. No script can read it, and it does not come with a form or a picture of another site, only if somebody follows a link to us. `safe`: only over HTTPS. If the name begins with `__Host-`, which needs `safe`, the browser takes it from nobody but this server. Any text can be the value, but a browser keeps only about 4000 bytes, with each special character as three. -/
def Answer.setCookie (a : Answer) (name value : String) (seconds : Nat) (safe : Bool := true) : Answer :=
  a.with "Set-Cookie" s!"{name}={fieldText value}; Path=/; Max-Age={seconds}; HttpOnly; SameSite=Lax{if safe then "; Secure" else ""}"
/-- Takes a cookie away again. `safe` as it was when it was made. -/
def Answer.dropCookie (a : Answer) (name : String) (safe : Bool := true) : Answer := a.setCookie name "" 0 safe

end Tsunagi.http
