module
public import Memo.App
public import TsunagiPostgres
/-! The same as `Main.lean`, but the memos are in PostgreSQL, in the table `memo`. So several of these programs can run at once on the same
memos, and other programs can use them too.

`DATABASE` is a socket such as `/run/postgresql/.s.PGSQL.5432`, or an address of this computer such as `127.0.0.1:5432`; `PGUSER`,
`PGDATABASE` and `PGPASSWORD` say the rest. Only the files for TLS are in the directory where it runs. -/

@[expose] public section
open Tsunagi http.Html

namespace memoTable

/-- Numbers of PostgreSQL end there. No memo has a larger one. -/
def largest : Nat := 9223372036854775807
def columns : postgres.Sql := sql!"id, made, changed, rev, trash, text"
def memoIn (row : postgres.Row) : Option Memo := return ⟨← row.get 0, ← row.get 1, ← row.get 2, ← row.get 3, ← row.get 4, ← row.get 5⟩

/-! What is asked, in plain Lean. Each of these is one transaction. -/

/-- One memo. -/
def get (id : Nat) (more : postgres.Sql := sql!"") : postgres.Db (Option Memo) :=
  postgres.Db.one? sql!"select {columns} from memo where id = {min id largest}{more}" memoIn
/-- How many have all words of the search, and `perPage` of them. In the SQL text is only how many words there are. -/
def search (q : String) (trash : Bool) (skip : Nat) : postgres.Db Found := do
  let words := wordsOf q
  let those := sql!"from memo where {postgres.Sql.join sql!" and " (sql!"trash = {trash}" :: words.map fun word => sql!"strpos(key, {word}) > 0")}"
  let total ← postgres.Db.one? sql!"select count(*) {those}" (·.get 0)
  let memos ← postgres.Db.all sql!"select {columns} {those} order by changed desc, id desc offset {min skip largest} limit {perPage}" memoIn
  return ⟨total.getD 0, memos⟩

abbrev MaybePage := Option http.Answer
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
  | conflict (page : http.Answer)
/-- Until the end of the transaction nobody else changes this memo: neither another task nor another program. -/
def doing (act : Action) (now : Nat) : postgres.Db Done := do
  let x ← match act.id with | some id => get id sql!" for update" | none => pure none
  match act.on x now with
  | .add text =>
    let _ ← postgres.Db.query sql!"insert into memo (made, changed, rev, trash, text, key) values ({now}, {now}, 1, false, {text}, {keyOf text})"
    return .goTo "/"
  | .put x to =>
    let _ ← postgres.Db.query sql!"update memo set changed = {x.changed}, rev = {x.rev}, trash = {x.trash}, text = {x.text}, key = {keyOf x.text} where id = {x.id}"
    return .goTo to
  | .purge id =>
    let _ ← postgres.Db.query sql!"delete from memo where id = {id}"
    return .goTo "/trash"
  | .nothing to => .undone (.goTo to)
  | .missing => .undone .missing
  | .conflict page => .undone (.conflict page)

/-- Makes the table if there is none, and sees whether it is ours. -/
def table : postgres.Db Nat := do
  let _ ← postgres.Db.query sql!"create table if not exists memo (id bigint generated always as identity primary key, made bigint not null, changed bigint not null, rev bigint not null, trash boolean not null, text text not null, key text not null)"
  postgres.Db.change sql!"select {columns}, key from memo limit 0"

/-! And who carries it out. -/

tsu plans pages of MaybePage
tsu plans changes of Done
tsu plans tables of nat
tsu function planOf (view : View) -> ok (plan : pages.Plan) := ok (page view)
tsu function planTo (act : Action, seconds : nat) -> ok (plan : changes.Plan) := ok (doing act seconds)
tsu function planFor -> ok (plan : tables.Plan) := ok table

tsu function whyOf (problem : postgres.Problem) -> ok (why : text) := ok problem.text
/-- the same for the log -/
tsu function logWhy (problem : postgres.Problem) -> ok (why : text) := ok problem.safeText
tsu function noPage (why : text) -> ok (answer : http.Answer) :=
  ok (pageOf 503 "Memos" "" (notice (fixed "<strong>The database does not answer.</strong> " ++ esc why)))
tsu function pageIn (result : MaybePage) -> ok (answer : http.Answer) | missing := match result with | some p => ok p | none => missing
/-- a page with memos. To ask twice does no harm, but whoever sits before the browser can do that -/
tsu part render (view : View) -> ok (answer : http.Answer) | missing | failed (answer : http.Answer)
  planOf
  pages.poolRun seconds=10
    | none | lost | unknown | failed => noPage; return failed
    | refused => whyOf; noPage; return failed
  pageIn
    | missing => return missing
  return ok

tsu function notSaved (act : Action, why : text) -> ok (answer : http.Answer) := ok (act.again (esc why))
tsu function unsure (act : Action, why : text) -> ok (answer : http.Answer) := ok (act.again (esc why) (sure := false))
tsu function said (result : Done) -> done (to : text) | missing | conflict (answer : http.Answer) :=
  match result with | .goTo to => done to | .missing => missing | .conflict p => conflict p
/-- does it, and says where the browser goes then -/
tsu part change (act : Action, seconds : nat) -> done (to : text) | missing | conflict (answer : http.Answer) | failed (answer : http.Answer)
  planTo
  changes.poolRun seconds=10
    | none | lost | failed => notSaved; return failed
    | refused => whyOf; notSaved; return failed
    | unknown => unsure; return failed
  said
    | missing => return missing
    | conflict => return conflict
  return done

/-- finds the database, and makes the table if there is none -/
tsu part open_ (outside : outside) -> ok | failed (why : text)
  postgresSettings.setUp most=10 answer=60000000
    | failed => return failed
  planFor
  tables.poolRun seconds=10
    | none | lost | unknown | failed => return failed
    | refused => logWhy; return failed
  return ok

end memoTable

tsu use app as tableApp with memoFile as memoTable
tsu use app as safeTableApp with memoFile as memoTable, http as https, connection as served

tsu part guest (conn : connection, seat : door.seat, scheme : text) -> ok
  tableApp.client
  door.leave
  return ok
tsu part safeGuest (conn : connection, seat : door.seat, scheme : text) -> ok
  tlsServer.currentIdentity
    | missing => close it=conn; door.leave; return ok
  tlsServer.agree seconds=10
    | failed => door.leave; return ok
  safeTableApp.client
  door.leave
  return ok

tsu logged main (outside : outside)
  untilStopped.spawn
  memoTable.open_
    | failed => giveUp
  tlsFiles.load
    | bad => giveUp
    | none =>
      plain
      startOn
        | failed => giveUp
      repeat
        door.next most=200
          | over => door.rest
          | failed => reasonText text=why; giveUp
        guest.spawn
    | tls =>
      tlsFiles.renew.spawn
      overTls
      startOn
        | failed => giveUp
      memo.secured library=version
      repeat
        door.next most=200
          | over => door.rest
          | failed => reasonText text=why; giveUp
        safeGuest.spawn
