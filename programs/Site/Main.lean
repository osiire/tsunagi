module
public import Shared.Counts
public import TsunagiHttp
public import Tsunagi.Net
/-! the company's server; every route is a part `on...` that answers and closes the connection; who may use a route is in the note of its part -/

public section
open Tsunagi

tsu use counts as adminCount
tsu use counts as docsCount
tsu use counts as lostCount
tsu use counts as partnerCount
tsu use counts as shopCount
tsu use counts as staffCount


/-- The value of a header, without spaces around it. Names of headers ignore case. -/
def headerOf (request : ByteArray) (name : String) : Option String := do
  let s ← String.fromUTF8? request
  let head := (s.splitOn "\r\n\r\n").headD ""
  let line ← ((head.splitOn "\r\n").drop 1).find? fun l => l.toLower.startsWith (name.toLower ++ ":")
  return (line.drop (name.length + 1)).trimAscii.toString

inductive Role | staff | admin | partner deriving BEq
structure User where
  token : String
  name : String
  role : Role
def users : List User := [⟨"tok-ann", "ann", .staff⟩, ⟨"tok-sam", "sam", .staff⟩, ⟨"tok-bob", "bob", .admin⟩,
  ⟨"tok-cyd", "cyd", .partner⟩]
def userOf (request : ByteArray) : Option User := do
  let h ← headerOf request "Authorization"
  if h.startsWith "Bearer " then users.find? (·.token == (h.drop 7).toString) else none

/-- Counts per name since the end of the time before: name, number, end. -/
abbrev Windows := List (String × Nat × Nat)
def take (w : Windows) (name : String) (most now later : Nat) : Bool × Windows :=
  let others := w.filter fun (n, _, e) => n != name && now < e
  match w.find? (·.1 == name) with
  | some (_, n, e) => if now < e then (n < most, (name, min (n + 1) (most + 1), e) :: others) else (true, (name, 1, later) :: others)
  | none => (true, (name, 1, later) :: others)

/-- Answers by key, each until a moment. The newest are first, and at most 50 are kept. -/
abbrev Cache := List (String × ByteArray × Nat)

def isHop (l : String) : Bool := ["connection:", "keep-alive:", "proxy-connection:"].any (l.toLower.startsWith ·)
/-- The request for a server behind: without `area` at the begin of the path, and without the token. -/
def passed (request area : String) : String :=
  let lines := ((request.splitOn "\r\n\r\n").headD "").splitOn "\r\n"
  let first := (lines.headD "").replace ("GET /" ++ area ++ "/") "GET /"
  "\r\n".intercalate (first :: (lines.drop 1).filter (fun l => !isHop l && !l.toLower.startsWith "authorization:") ++ ["Connection: close", "", ""])

tsu cell windows : Windows := []

/-- at most 50 answers of at most 100 KB -/
tsu cell cache : Cache := []

/-- staff and admins -/
tsu function isStaff (request : bytes) -> yes (user : text) | no :=
  match userOf request with | some u => if u.role == .staff || u.role == .admin then yes u.name else no | none => no

/-- only admins -/
tsu function isAdmin (request : bytes) -> yes (user : text) | no :=
  match userOf request with | some u => if u.role == .admin then yes u.name else no | none => no

/-- partners and admins -/
tsu function isPartner (request : bytes) -> yes (user : text) | no :=
  match userOf request with | some u => if u.role == .partner || u.role == .admin then yes u.name else no | none => no

/-- everybody with a token -/
tsu function isKnown (request : bytes) -> yes (user : text) | no :=
  match userOf request with | some u => if true then yes u.name else no | none => no

tsu function take (name : text, most : nat, now : time, later : time) -> ok | full writes windows :=
  let (good, w) := take windows name most now.ms later.ms
  if good then ok w else full w

tsu function cacheGet (key : bytes, now : time) -> hit (data : bytes) | miss reads cache :=
  match cache.find? fun (k, _, e) => k.toUTF8 == key && now.ms < e with | some (_, d, _) => hit d | none => miss

tsu function cachePut (key : bytes, data : bytes, later : time) -> ok writes cache :=
  ok ((((String.fromUTF8? key).getD "", data, later.ms) :: cache.filter fun (k, _, _) => k.toUTF8 != key).take 50)

tsu function inFolder (folder : text, path : path) -> ok (path : path) | no :=
  let l := folder.toUTF8.data.toList ++ path.1.data.toList
  if h : http.safe l = true then ok ⟨⟨l.toArray⟩, by simpa using h⟩ else no

/-- the request for a server behind, without the area and without the token -/
tsu function passOn (request : bytes, area : text) -> ok (question : bytes) | bad :=
  match String.fromUTF8? request with | some s => ok (passed s area).toUTF8 | none => bad

tsu function redirectTo (location : text) -> ok (data : bytes) :=
  ok s!"HTTP/1.1 302 Found\r\nLocation: {http.plainHeader location}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n".toUTF8

tsu function hello (user : text) -> ok (body : text) :=
  ok s!"hello {user}\n"

tsu function bothCounts (first : text, second : text) -> ok (body : text) :=
  ok (first ++ "--\n" ++ second)

/-- lets staff and admins go on, and answers all others with 401 -/
tsu part staffOnly (conn : http.owing, request : bytes) -> ok (conn : http.owing, user : text) | refused
  isStaff
    | no => http.answer status=401 body="who are you?\n"; return refused
  return ok

/-- lets only admins go on, and answers all others with 401 -/
tsu part adminOnly (conn : http.owing, request : bytes) -> ok (conn : http.owing, user : text) | refused
  isAdmin
    | no => http.answer status=401 body="who are you?\n"; return refused
  return ok

/-- lets partners and admins go on, and answers all others with 401 -/
tsu part partnerOnly (conn : http.owing, request : bytes) -> ok (conn : http.owing, user : text) | refused
  isPartner
    | no => http.answer status=401 body="who are you?\n"; return refused
  return ok

/-- lets everybody with a token go on, also partners; answers others with 401 -/
tsu part anyUser (conn : http.owing, request : bytes) -> ok (conn : http.owing, user : text) | refused
  isKnown
    | no => http.answer status=401 body="who are you?\n"; return refused
  return ok

/-- lets `most` requests in `seconds` go on, for all clients together that use the same `name`; answers the others with 429 -/
tsu part limit (conn : http.owing, name : text, most : nat, seconds : nat) -> ok (conn : http.owing) | refused
  after seconds=0 deadline=now
  after deadline=later
  take
    | full => http.answer status=429 body="too many\n"; return refused
  return ok

/-- opens a regular file below a folder; the folder ends with / -/
tsu part openIn (folder : text, path : path) -> ok (file : file, size : nat, path : path) | missing | broken
  inFolder
    | no => return missing
  openFile
    | missing => return missing
    | err => return broken
  fileSize
    | regular => return ok
    | err => close it=file; return broken
  close it=file
  return missing

/-- for the public: refuses files over 5 MB with 403, and gives slow clients 10 seconds; closes both -/
tsu part sendPublic (conn : http.owing, file : file, path : path, size : nat) -> done
  atMost number=size most=5000000
    | no => close it=file; http.answer status=403 body="too big\n"; return done
  http.sendFile seconds=10
    | failed => return done
  return done

/-- for our own people: files up to 100 MB, and 30 seconds for slow clients; closes both -/
tsu part sendInternal (conn : http.owing, file : file, path : path, size : nat) -> done
  atMost number=size most=100000000
    | no => close it=file; http.answer status=403 body="too big\n"; return done
  http.sendFile seconds=30
    | failed => return done
  return done

/-- for partners: files up to 20 MB, as in the contract, and 30 seconds; closes both -/
tsu part sendPartner (conn : http.owing, file : file, path : path, size : nat) -> done
  atMost number=size most=20000000
    | no => close it=file; http.answer status=403 body="too big\n"; return done
  http.sendFile seconds=30
    | failed => return done
  return done

/-- asks a server behind and waits for the first piece; `failed` leaves nothing open -/
tsu part askBack (question : bytes, address : address) -> got (back : connection, piece : bytes) | failed
  net.connectTo conn=back seconds=2
    | failed => return failed
  net.sendAll conn=back data=question seconds=2
    | failed => close it=back; return failed
  net.receiveSome conn=back data=piece seconds=3
    | eof | failed => close it=back; return failed
  return got

/-- gets a whole answer of at most 100 KB; `tooBig` gives all that came so far as `piece`, for `http.relay` -/
tsu part fetch (question : bytes, address : address) -> ok (data : bytes) | tooBig (back : connection, piece : bytes) | failed
  askBack piece=all
    | failed => return failed
  repeat
    size data=all
    atMost number=size most=100000
      | no =>
        join first=all second="" data=piece
        return tooBig
    net.receiveSome conn=back data=more seconds=3
      | eof => break
      | failed => close it=back; return failed
    join first=all second=more data=all
  close it=back
  join first=all second=""
  return ok

/-- manuals, for everybody -/
tsu part onManuals (conn : http.owing, request : bytes) -> done
  http.pathIn start="GET /manuals/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="docs/manuals/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  docsCount.count name=".docs"
  sendPublic
  return done

/-- drivers, for everybody; the server they are on is slow -/
tsu part onDrivers (conn : http.owing, request : bytes) -> done
  limit name="drivers" most=20 seconds=2
    | refused => return done
  http.pathIn start="GET /drivers/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="docs/drivers/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  docsCount.count name=".docs"
  sendPublic
  return done

/-- pictures for the press, for everybody -/
tsu part onPress (conn : http.owing, request : bytes) -> done
  http.pathIn start="GET /press/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="docs/press/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  docsCount.count name=".docs"
  sendPublic
  return done

/-- the catalog, for everybody -/
tsu part onCatalog (conn : http.owing, request : bytes) -> done
  http.pathIn start="GET /catalog/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="shop/catalog/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  shopCount.count name=".shop"
  sendPublic
  return done

/-- pictures of the shop, for everybody -/
tsu part onPictures (conn : http.owing, request : bytes) -> done
  http.pathIn start="GET /pictures/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="shop/pictures/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  shopCount.count name=".shop"
  sendPublic
  return done

/-- orders of customers, for staff -/
tsu part onOrders (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  http.pathIn start="GET /orders/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="shop/orders/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  shopCount.count name=".shop"
  sendInternal
  return done

/-- invoices, for staff -/
tsu part onInvoices (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  http.pathIn start="GET /invoices/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="shop/invoices/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  shopCount.count name=".shop"
  sendInternal
  return done

/-- our handbook, for staff -/
tsu part onHandbook (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  http.pathIn start="GET /handbook/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="staff/handbook/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  staffCount.count name=".staff"
  sendInternal
  return done

/-- forms, for staff -/
tsu part onForms (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  http.pathIn start="GET /forms/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="staff/forms/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  staffCount.count name=".staff"
  sendInternal
  return done

/-- minutes of meetings, for staff -/
tsu part onMinutes (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  http.pathIn start="GET /minutes/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="staff/minutes/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  staffCount.count name=".staff"
  sendInternal
  return done

/-- what the auditors write, for admins only -/
tsu part onAudit (conn : http.owing, request : bytes) -> done
  adminOnly
    | refused => return done
  http.pathIn start="GET /admin/audit/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="admin/audit/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  adminCount.count name=".admin"
  sendInternal
  return done

/-- backups, for admins only -/
tsu part onBackups (conn : http.owing, request : bytes) -> done
  adminOnly
    | refused => return done
  limit name="backups" most=5 seconds=2
    | refused => return done
  http.pathIn start="GET /admin/backups/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="admin/backups/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  adminCount.count name=".admin"
  sendInternal
  return done

/-- keys of machines, for admins only -/
tsu part onKeys (conn : http.owing, request : bytes) -> done
  adminOnly
    | refused => return done
  http.pathIn start="GET /admin/keys/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="admin/keys/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  adminCount.count name=".admin"
  sendInternal
  return done

/-- who is on duty; for staff too and on purpose, since all have to look it up, though admins write it -/
tsu part onRota (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  http.pathIn start="GET /admin/rota/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="admin/rota/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  adminCount.count name=".admin"
  sendInternal
  return done

/-- salaries; nobody but admins may see them, although they are kept with the files of the staff -/
tsu part onSalaries (conn : http.owing, request : bytes) -> done
  adminOnly
    | refused => return done
  http.pathIn start="GET /salaries/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="staff/salaries/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  staffCount.count name=".staff"
  sendInternal
  return done

/-- prices for partners -/
tsu part onPrices (conn : http.owing, request : bytes) -> done
  partnerOnly
    | refused => return done
  http.pathIn start="GET /partner/prices/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="partner/prices/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  partnerCount.count name=".partner"
  sendPartner
  return done

/-- contracts, for partners -/
tsu part onContracts (conn : http.owing, request : bytes) -> done
  partnerOnly
    | refused => return done
  http.pathIn start="GET /partner/contracts/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="partner/contracts/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  partnerCount.count name=".partner"
  sendPartner
  return done

/-- samples, for partners -/
tsu part onSamples (conn : http.owing, request : bytes) -> done
  partnerOnly
    | refused => return done
  limit name="samples" most=10 seconds=2
    | refused => return done
  http.pathIn start="GET /partner/samples/"
    | no => http.answer status=404 body="not found\n"; return done
  openIn folder="partner/samples/" path=path
    | missing => lostCount.count name=".lost"; http.answer status=404 body="not found\n"; return done
    | broken => http.answer status=500 body="error\n"; return done
  partnerCount.count name=".partner"
  sendPartner
  return done

/-- how often manuals, drivers and press pictures were served, for staff -/
tsu part onDocsCounts (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  docsCount.text text=body
    | tooLong => http.answer status=500 body="error\n"; return done
  http.answer status=200
  return done

/-- how often files of the shop were served, for staff -/
tsu part onShopCounts (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  shopCount.text text=body
    | tooLong => http.answer status=500 body="error\n"; return done
  http.answer status=200
  return done

/-- how often files of the staff were served, for staff -/
tsu part onStaffCounts (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  staffCount.text text=body
    | tooLong => http.answer status=500 body="error\n"; return done
  http.answer status=200
  return done

/-- how often files of the admins were served; shows their names, so it is for admins only -/
tsu part onAdminCounts (conn : http.owing, request : bytes) -> done
  adminOnly
    | refused => return done
  adminCount.text text=body
    | tooLong => http.answer status=500 body="error\n"; return done
  http.answer status=200
  return done

/-- how often files of the partners were served; they may see that -/
tsu part onPartnerCounts (conn : http.owing, request : bytes) -> done
  partnerOnly
    | refused => return done
  partnerCount.text text=body
    | tooLong => http.answer status=500 body="error\n"; return done
  http.answer status=200
  return done

/-- what was asked for and is not there, for staff -/
tsu part onLostCounts (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  lostCount.text text=body
    | tooLong => http.answer status=500 body="error\n"; return done
  http.answer status=200
  return done

/-- the public interface of the shop -/
tsu part onApi (conn : http.owing, request : bytes) -> done
  limit name="api" most=100 seconds=2
    | refused => return done
  passOn area="api"
    | bad => http.answer status=400 body="bad request\n"; return done
  address text="127.0.0.1:18081"
    | bad => http.answer status=502 body="no answer\n"; return done
  askBack
    | failed => http.answer status=502 body="no answer\n"; return done
  http.relay seconds=10 wait=3
  return done

/-- tickets of customers, for staff -/
tsu part onTickets (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  passOn area="tickets"
    | bad => http.answer status=400 body="bad request\n"; return done
  address text="127.0.0.1:18081"
    | bad => http.answer status=502 body="no answer\n"; return done
  askBack
    | failed => http.answer status=502 body="no answer\n"; return done
  http.relay seconds=10 wait=3
  return done

/-- what is in stock, for partners -/
tsu part onStock (conn : http.owing, request : bytes) -> done
  partnerOnly
    | refused => return done
  passOn area="stock"
    | bad => http.answer status=400 body="bad request\n"; return done
  address text="127.0.0.1:18081"
    | bad => http.answer status=502 body="no answer\n"; return done
  askBack
    | failed => http.answer status=502 body="no answer\n"; return done
  http.relay seconds=10 wait=3
  return done

/-- switches machines on and off, for admins only -/
tsu part onMachines (conn : http.owing, request : bytes) -> done
  adminOnly
    | refused => return done
  passOn area="admin/machines"
    | bad => http.answer status=400 body="bad request\n"; return done
  address text="127.0.0.1:18082"
    | bad => http.answer status=502 body="no answer\n"; return done
  askBack
    | failed => http.answer status=502 body="no answer\n"; return done
  http.relay seconds=10 wait=3
  return done

/-- search, for everybody; answers are kept for 2 seconds -/
tsu part onSearch (conn : http.owing, request : bytes) -> done
  passOn area="search"
    | bad => http.answer status=400 body="bad request\n"; return done
  after seconds=0 deadline=now
  cacheGet key=question
    | hit =>
      http.answerWith seconds=10
        | failed => return done
      return done
  address text="127.0.0.1:18082"
    | bad => http.answer status=502 body="no answer\n"; return done
  fetch
    | tooBig => http.relay seconds=10 wait=3; return done
    | failed => http.answer status=502 body="no answer\n"; return done
  after seconds=2 deadline=later
  cachePut key=question
  http.answerWith seconds=10
    | failed => return done
  return done

/-- the weather for the page of the shop; answers are kept for 2 seconds -/
tsu part onWeather (conn : http.owing, request : bytes) -> done
  passOn area="weather"
    | bad => http.answer status=400 body="bad request\n"; return done
  after seconds=0 deadline=now
  cacheGet key=question
    | hit =>
      http.answerWith seconds=10
        | failed => return done
      return done
  address text="127.0.0.1:18082"
    | bad => http.answer status=502 body="no answer\n"; return done
  fetch
    | tooBig => http.relay seconds=10 wait=3; return done
    | failed => http.answer status=502 body="no answer\n"; return done
  after seconds=2 deadline=later
  cachePut key=question
  http.answerWith seconds=10
    | failed => return done
  return done

/-- news for all with a token; not kept, since they differ by user -/
tsu part onNews (conn : http.owing, request : bytes) -> done
  anyUser
    | refused => return done
  passOn area="news"
    | bad => http.answer status=400 body="bad request\n"; return done
  address text="127.0.0.1:18082"
    | bad => http.answer status=502 body="no answer\n"; return done
  askBack
    | failed => http.answer status=502 body="no answer\n"; return done
  http.relay seconds=10 wait=3
  return done

/-- says who one is, for everybody with a token -/
tsu part onMe (conn : http.owing, request : bytes) -> done
  anyUser
    | refused => return done
  hello
  http.answer status=200
  return done

/-- the counts of docs and shop on one page, for staff -/
tsu part onBothCounts (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  docsCount.text text=first
    | tooLong => http.answer status=500 body="error\n"; return done
  shopCount.text text=second
    | tooLong => http.answer status=500 body="error\n"; return done
  bothCounts
  http.answer status=200
  return done

/-- for the machine that watches this server -/
tsu part onHealth (conn : http.owing, request : bytes) -> done
  http.answer status=200 body="fine\n"
  return done

/-- the version -/
tsu part onVersion (conn : http.owing, request : bytes) -> done
  http.answer status=200 body="site 7\n"
  return done

/-- how to reach us -/
tsu part onContact (conn : http.owing, request : bytes) -> done
  http.answer status=200 body="mail us\n"
  return done

/-- the first page for staff -/
tsu part onStaffHome (conn : http.owing, request : bytes) -> done
  staffOnly
    | refused => return done
  http.answer status=200 body="welcome, staff\n"
  return done

/-- the first page for admins -/
tsu part onAdminHome (conn : http.owing, request : bytes) -> done
  adminOnly
    | refused => return done
  http.answer status=200 body="welcome, admin\n"
  return done

/-- the first page for partners -/
tsu part onPartnerHome (conn : http.owing, request : bytes) -> done
  partnerOnly
    | refused => return done
  http.answer status=200 body="welcome, partner\n"
  return done

/-- an old address -/
tsu part onOldManual (conn : http.owing, request : bytes) -> done
  redirectTo location="/manuals/index.txt"
  http.answerWith seconds=10
    | failed => return done
  return done

/-- an old address -/
tsu part onOldShop (conn : http.owing, request : bytes) -> done
  redirectTo location="/catalog/index.txt"
  http.answerWith seconds=10
    | failed => return done
  return done

/-- an old address -/
tsu part onOldTickets (conn : http.owing, request : bytes) -> done
  redirectTo location="/contact"
  http.answerWith seconds=10
    | failed => return done
  return done

tsu main
  docsCount.load name=".docs"
    | failed => exit status=1
  shopCount.load name=".shop"
    | failed => exit status=1
  staffCount.load name=".staff"
    | failed => exit status=1
  adminCount.load name=".admin"
    | failed => exit status=1
  partnerCount.load name=".partner"
    | failed => exit status=1
  lostCount.load name=".lost"
    | failed => exit status=1
  net.listenOn port=18080
    | failed => exit status=1
  serve most=100
    | err => close it=socket; exit status=1
  http.readHead seconds=2
    | tooLong => http.refuse status=431 body="too long\n"; finish
    | late => http.answer status=408 body="too slow\n"; finish
    | gone => close it=conn; finish
  startsWith data=request start="GET /"
    | no => http.answer status=405 body="only GET\n"; finish
  startsWith data=request start="GET /manuals/"
    | yes => onManuals; finish
  startsWith data=request start="GET /drivers/"
    | yes => onDrivers; finish
  startsWith data=request start="GET /press/"
    | yes => onPress; finish
  startsWith data=request start="GET /catalog/"
    | yes => onCatalog; finish
  startsWith data=request start="GET /pictures/"
    | yes => onPictures; finish
  startsWith data=request start="GET /orders/"
    | yes => onOrders; finish
  startsWith data=request start="GET /invoices/"
    | yes => onInvoices; finish
  startsWith data=request start="GET /handbook/"
    | yes => onHandbook; finish
  startsWith data=request start="GET /forms/"
    | yes => onForms; finish
  startsWith data=request start="GET /minutes/"
    | yes => onMinutes; finish
  startsWith data=request start="GET /admin/audit/"
    | yes => onAudit; finish
  startsWith data=request start="GET /admin/backups/"
    | yes => onBackups; finish
  startsWith data=request start="GET /admin/keys/"
    | yes => onKeys; finish
  startsWith data=request start="GET /admin/rota/"
    | yes => onRota; finish
  startsWith data=request start="GET /salaries/"
    | yes => onSalaries; finish
  startsWith data=request start="GET /partner/prices/"
    | yes => onPrices; finish
  startsWith data=request start="GET /partner/contracts/"
    | yes => onContracts; finish
  startsWith data=request start="GET /partner/samples/"
    | yes => onSamples; finish
  startsWith data=request start="GET /counts/docs "
    | yes => onDocsCounts; finish
  startsWith data=request start="GET /counts/shop "
    | yes => onShopCounts; finish
  startsWith data=request start="GET /counts/staff "
    | yes => onStaffCounts; finish
  startsWith data=request start="GET /counts/admin "
    | yes => onAdminCounts; finish
  startsWith data=request start="GET /counts/partner "
    | yes => onPartnerCounts; finish
  startsWith data=request start="GET /counts/lost "
    | yes => onLostCounts; finish
  startsWith data=request start="GET /api/"
    | yes => onApi; finish
  startsWith data=request start="GET /tickets/"
    | yes => onTickets; finish
  startsWith data=request start="GET /stock/"
    | yes => onStock; finish
  startsWith data=request start="GET /admin/machines/"
    | yes => onMachines; finish
  startsWith data=request start="GET /search/"
    | yes => onSearch; finish
  startsWith data=request start="GET /weather/"
    | yes => onWeather; finish
  startsWith data=request start="GET /news/"
    | yes => onNews; finish
  startsWith data=request start="GET /me "
    | yes => onMe; finish
  startsWith data=request start="GET /counts/all "
    | yes => onBothCounts; finish
  startsWith data=request start="GET /health "
    | yes => onHealth; finish
  startsWith data=request start="GET /version "
    | yes => onVersion; finish
  startsWith data=request start="GET /contact "
    | yes => onContact; finish
  startsWith data=request start="GET /staff "
    | yes => onStaffHome; finish
  startsWith data=request start="GET /admin "
    | yes => onAdminHome; finish
  startsWith data=request start="GET /partner "
    | yes => onPartnerHome; finish
  startsWith data=request start="GET /manual "
    | yes => onOldManual; finish
  startsWith data=request start="GET /store "
    | yes => onOldShop; finish
  startsWith data=request start="GET /support "
    | yes => onOldTickets; finish
  http.answer status=404 body="not found\n"
  finish
