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
def memoIn (row : postgres.Row) (i : Nat := 0) : Option Memo :=
  return ⟨← row.get i, ← row.get (i + 1), ← row.get (i + 2), ← row.get (i + 3), ← row.get (i + 4), ← row.get (i + 5)⟩
/-- All with all words of the search, and `perPage` of them. If there are none, there is still a row with their number.
The words are values: in the SQL text is only how many there are. -/
def searching (q : String) (trash : Bool) (skip : Nat) : String × postgres.Values :=
  let words := wordsOf q
  let each := String.join ((List.range words.length).map fun i => s!" and strpos(key, ${i + 4}) > 0")
  (s!"with found as (select id, changed from memo where trash = $1{each}),
    some_ as (select id from found order by changed desc, id desc offset $2 limit $3)
    select (select count(*) from found), {columns} from (select 1) as one left join (memo join some_ using (id)) on true order by changed desc, id desc",
   [.bool trash, .nat (min skip largest), .nat perPage] ++ words.map .text)
/-- One memo. -/
def getting (id : Nat) (more : String := "") : String × postgres.Values := (s!"select {columns} from memo where id = $1{more}", [.nat (min id largest)])

def foundIn (rows : postgres.Rows) : Option Found := do
  let first ← rows.rows[0]?
  let total : Nat ← first.get 0
  let nobody : Option Nat ← first.get 1
  return ⟨total, ← if nobody.isNone then some [] else rows.all (memoIn · 1)⟩
def oneIn (rows : postgres.Rows) : Option (Option Memo) := (rows.all memoIn).map (·.head?)

tsu function tables -> ok (sql : text, values : postgres.Values) :=
  ok "create table if not exists memo (id bigint generated always as identity primary key, made bigint not null, changed bigint not null, rev bigint not null, trash boolean not null, text text not null, key text not null)" []
/-- whether the table is ours -/
tsu function trying -> ok (sql : text, values : postgres.Values) := ok s!"select {columns}, key from memo limit 0" []

/-- what a page needs first: all that it shows, or the memo that was just thrown away -/
tsu function first (view : View) -> last (sql : text, values : postgres.Values) | gone (sql : text, values : postgres.Values) :=
  match view with
  | .home _ _ (some id) => let (sql, values) := getting id; gone sql values
  | .home q skip none => let (sql, values) := searching q false skip; last sql values
  | .edit id => let (sql, values) := getting id; last sql values
  | .trash skip => let (sql, values) := searching "" true skip; last sql values
abbrev MaybeMemo := Option Memo
tsu function nobody -> ok (gone : MaybeMemo) := ok none
/-- then the page without it -/
tsu function second (view : View, rows : postgres.Rows) -> ok (gone : MaybeMemo, sql : text, values : postgres.Values) :=
  let (sql, values) := match view with | .home q skip _ => searching q false skip | _ => searching "" false 0
  ok ((oneIn rows).bind id) sql values
tsu function pageIn (view : View, gone : MaybeMemo, rows : postgres.Rows) -> ok (answer : http.Answer) | missing | bad (why : text) :=
  let strange := "The table is not as this program has made it."
  match view with
  | .home q skip _ => match foundIn rows with | some f => ok (homePage q skip gone f) | none => bad strange
  | .trash skip => match foundIn rows with | some f => ok (trashPage skip f) | none => bad strange
  | .edit _ => match oneIn rows with
    | some x => match x.bind editPage with | some p => ok p | none => missing
    | none => bad strange

tsu function whyOf (problem : postgres.Problem) -> ok (why : text) := ok problem.text
tsu function noPage (why : text) -> ok (answer : http.Answer) :=
  ok (pageOf 503 "Memos" "" (notice (fixed "<strong>The database does not answer.</strong> " ++ esc why)))
/-- a page with memos. To ask twice does no harm, but whoever sits before the browser can do that -/
tsu part render (view : View) -> ok (answer : http.Answer) | missing | failed (answer : http.Answer)
  first
    | last => nobody
    | gone =>
      postgres.poolQuery seconds=10
        | none | lost => noPage; return failed
        | refused => whyOf; noPage; return failed
      second
  postgres.poolQuery seconds=10
    | none | lost => noPage; return failed
    | refused => whyOf; noPage; return failed
  pageIn
    | missing => return missing
    | bad => noPage; return failed
  return ok

/-- until the end of the transaction, nobody else changes this memo: neither another task nor another program -/
tsu function about (act : Action) -> new | old (sql : text, values : postgres.Values) :=
  match act.id with | none => new | some id => let (sql, values) := getting id " for update"; old sql values
tsu function noRows -> ok (rows : postgres.Rows) := ok {}
tsu function decide (act : Action, rows : postgres.Rows, seconds : nat) -> write (sql : text, values : postgres.Values, to : text) | nothing (to : text) | missing | conflict (answer : http.Answer) | bad (why : text) :=
  match oneIn rows with
  | none => bad "The table is not as this program has made it."
  | some x => match act.on x seconds with
    | .add text => write "insert into memo (made, changed, rev, trash, text, key) values ($1, $1, 1, false, $2, $3)" [.nat seconds, .text text, .text (keyOf text)] "/"
    | .put x to => write "update memo set changed = $2, rev = $3, trash = $4, text = $5, key = $6 where id = $1" [.nat x.id, .nat x.changed, .nat x.rev, .bool x.trash, .text x.text, .text (keyOf x.text)] to
    | .purge id => write "delete from memo where id = $1" [.nat id] "/trash"
    | .nothing to => nothing to | .missing => missing | .conflict p => conflict p
tsu function notSaved (act : Action, why : text) -> ok (answer : http.Answer) := ok (act.again (esc why))
tsu function unsure (act : Action, why : text) -> ok (answer : http.Answer) := ok (act.again (esc why) (sure := false))

/-- does it, and says where the browser goes then -/
tsu part change (act : Action, seconds : nat) -> done (to : text) | missing | conflict (answer : http.Answer) | failed (answer : http.Answer)
  postgres.poolBegin seconds=10
    | none => notSaved; return failed
  about
    | new => noRows
    | old =>
      postgres.poolQueryIn seconds=10
        | lost => notSaved; return failed
        | refused => postgres.poolUndo seconds=10; whyOf; notSaved; return failed
  decide
    | nothing => postgres.poolRollback seconds=10; return done
    | missing => postgres.poolRollback seconds=10; return missing
    | conflict => postgres.poolRollback seconds=10; return conflict
    | bad => postgres.poolRollback seconds=10; notSaved; return failed
    | write =>
      postgres.poolQueryIn seconds=10
        | lost => notSaved; return failed
        | refused => postgres.poolUndo seconds=10; whyOf; notSaved; return failed
      postgres.poolCommit seconds=10
        | refused => whyOf; notSaved; return failed
        | unknown => unsure; return failed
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
  tables
  postgres.poolQuery seconds=10
    | none | lost => cannotAsk; return failed
    | refused => whyOf; cannotAsk; return failed
  trying
  postgres.poolQuery seconds=10
    | none | lost => cannotAsk; return failed
    | refused => whyOf; cannotAsk; return failed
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
