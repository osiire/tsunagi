module
public import MemoApp
public import TsunagiPostgres
/-! The same as `Memo.lean`, but the memos are in PostgreSQL, in the table `memo`. So several of these programs can run at once on the same
memos, and other programs can use them too.

`DATABASE` is a socket such as `/run/postgresql/.s.PGSQL.5432`, or an address of this computer such as `127.0.0.1:5432`; `PGUSER`,
`PGDATABASE` and `PGPASSWORD` say the rest. Only the files for TLS are in the directory where it runs. -/

@[expose] public section
open Tsunagi

namespace memoTable

/-- Numbers of PostgreSQL end there. No memo has a larger one. -/
def largest : Nat := 9223372036854775807
def columns : String := "id, made, changed, rev, trash, text"
def memoIn (row : postgres.Row) : Option Memo := return ⟨← row.get 0, ← row.get 1, ← row.get 2, ← row.get 3, ← row.get 4, ← row.get 5⟩

/-! What is asked, in plain Lean. Each of these is one transaction. -/

/-- One memo. -/
def get (id : Nat) (more : String := "") : postgres.Db (Option Memo) :=
  postgres.Db.one? s!"select {columns} from memo where id = $1{more}" [.nat (min id largest)] memoIn
/-- How many have all words of the search, and `perPage` of them. The words are values: in the SQL text is only how many there are. -/
def search (q : String) (trash : Bool) (skip : Nat) : postgres.Db Found := do
  let words := wordsOf q
  let those := "from memo where trash = $1" ++ String.join ((List.range words.length).map fun i => s!" and strpos(key, ${i + 2}) > 0")
  let values := .bool trash :: words.map .text
  let total ← postgres.Db.one? s!"select count(*) {those}" values (·.get 0)
  let memos ← postgres.Db.all s!"select {columns} {those} order by changed desc, id desc offset ${words.length + 2} limit ${words.length + 3}"
    (values ++ [.nat (min skip largest), .nat perPage]) memoIn
  return ⟨total.getD 0, memos⟩

abbrev MaybePage := Option ByteArray
/-- `none`: there is no such memo. -/
def page : View → postgres.Db MaybePage
  | .home q skip gone => do
    let gone ← match gone with | some id => get id | none => pure none
    return homePage q skip gone (← search q false skip)
  | .edit id => return (← get id).bind editPage
  | .trash skip => return trashPage skip (← search "" true skip)

inductive Done
  | goTo (to : String)
  | missing
  | conflict (page : ByteArray)
/-- Until the end of the transaction nobody else changes this memo: neither another task nor another program. -/
def doing (act : Action) (now : Nat) : postgres.Db Done := do
  let x ← match act.id with | some id => get id " for update" | none => pure none
  match act.on x now with
  | .add text =>
    let _ ← postgres.Db.query "insert into memo (made, changed, rev, trash, text, key) values ($1, $1, 1, false, $2, $3)" [.nat now, .text text, .text (keyOf text)]
    return .goTo "/"
  | .put x to =>
    let _ ← postgres.Db.query "update memo set changed = $2, rev = $3, trash = $4, text = $5, key = $6 where id = $1"
      [.nat x.id, .nat x.changed, .nat x.rev, .bool x.trash, .text x.text, .text (keyOf x.text)]
    return .goTo to
  | .purge id =>
    let _ ← postgres.Db.query "delete from memo where id = $1" [.nat id]
    return .goTo "/trash"
  | .nothing to => return .goTo to
  | .missing => return .missing
  | .conflict page => return .conflict page

/-- Makes the table if there is none, and sees whether it is ours. -/
def table : postgres.Db Nat := do
  let _ ← postgres.Db.query "create table if not exists memo (id bigint generated always as identity primary key, made bigint not null, changed bigint not null, rev bigint not null, trash boolean not null, text text not null, key text not null)"
  postgres.Db.change s!"select {columns}, key from memo limit 0"

/-! And who carries it out. -/

tsu plans pages of MaybePage
tsu plans changes of Done
tsu plans tables of nat
tsu function planOf (view : View) -> ok (plan : pages.Plan) := ok (page view)
tsu function planTo (act : Action, seconds : nat) -> ok (plan : changes.Plan) := ok (doing act seconds)
tsu function planFor -> ok (plan : tables.Plan) := ok table

tsu function whyOf (problem : postgres.Problem) -> ok (why : text) := ok problem.text
/-- instead of what the plan says, as that has SQL in it -/
tsu function strange -> ok (why : text) := ok "The table is not as this program has made it."
tsu function noPage (why : text) -> ok (data : bytes) :=
  ok (pageOf "503 Service Unavailable" "Memos" "" (notice (fixed "<strong>The database does not answer.</strong> " ++ esc why)))
tsu function pageIn (result : MaybePage) -> ok (data : bytes) | missing := match result with | some p => ok p | none => missing
/-- a page with memos. To ask twice does no harm, but whoever sits before the browser can do that -/
tsu part render (view : View) -> ok (data : bytes) | missing | failed (data : bytes)
  planOf
  pages.poolRun seconds=10
    | none | lost | unknown => noPage; return failed
    | refused => whyOf; noPage; return failed
    | failed => strange; noPage; return failed
  pageIn
    | missing => return missing
  return ok

tsu function notSaved (act : Action, why : text) -> ok (data : bytes) := ok (act.again (esc why))
tsu function unsure (act : Action, why : text) -> ok (data : bytes) := ok (act.again (esc why) (sure := false))
tsu function said (result : Done) -> done (to : text) | missing | conflict (data : bytes) :=
  match result with | .goTo to => done to | .missing => missing | .conflict p => conflict p
/-- does it, and says where the browser goes then -/
tsu part change (act : Action, seconds : nat) -> done (to : text) | missing | conflict (data : bytes) | failed (data : bytes)
  planTo
  changes.poolRun seconds=10
    | none | lost => notSaved; return failed
    | refused => whyOf; notSaved; return failed
    | failed => strange; notSaved; return failed
    | unknown => unsure; return failed
  said
    | missing => return missing
    | conflict => return conflict
  return done

/-- A page can have `perPage` memos, and each up to a million bytes. -/
tsu function serverOf (outside : outside, where_ : text, user : text, database : text, password : text) -> ok (server_ : postgres.Server) | bad (text : text) :=
  let server (place : postgres.Where) : postgres.Server := { place, user, database, password, most := 10, answer := 60000000 }
  match Address.read where_, Place.of outside where_.toUTF8 with
  | some a, _ => ok (server (.here a))
  | none, some p => if where_.startsWith "/" then ok (server (.socket p)) else bad "memo cannot start: DATABASE is neither a socket nor an address\n"
  | none, none => bad "memo cannot start: DATABASE is neither a socket nor an address\n"
tsu function noText -> ok (password : text) := ok ""
tsu function unset -> ok (text : text) := ok "memo cannot start: DATABASE, PGUSER and PGDATABASE must be set\n"
tsu function cannotAsk (why : text) -> ok (text : text) := ok s!"memo cannot start: {why}\n"

/-- finds the database, and makes the table if there is none -/
tsu part open_ (outside : outside) -> ok | failed (text : text)
  environment name="DATABASE" text=where_
    | missing => unset; return failed
  environment name="PGUSER" text=user
    | missing => unset; return failed
  environment name="PGDATABASE" text=database
    | missing => unset; return failed
  environment name="PGPASSWORD" text=password
    | missing => noText
  serverOf
    | bad => return failed
  postgres.setUpPool
  planFor
  tables.poolRun seconds=10
    | none | lost | unknown => cannotAsk; return failed
    | refused => whyOf; cannotAsk; return failed
    | failed => strange; cannotAsk; return failed
  return ok

end memoTable

tsu use app as tableApp with memoFile as memoTable
tsu use app as safeTableApp with memoFile as memoTable, http as https, connection as served

tsu main (outside : outside)
  memoTable.open_
    | failed => print; exit status=1
  certificate
    | bad => print; exit status=1
    | none =>
      plain
      startOn
        | failed => print; exit status=1
      serve most=200
        | err => cannotStart; print; close it=socket; exit status=1
      tableApp.client
      finish
    | tls =>
      split
        | new =>
          renew
          finish
      overTls
      startOn
        | failed => print; exit status=1
      securedBy
      print
      serve most=200
        | err => cannotStart; print; close it=socket; exit status=1
      tlsServer.currentIdentity
        | missing => close it=conn; finish
      tlsServer.agree seconds=10
        | failed => finish
      safeTableApp.client
      finish
