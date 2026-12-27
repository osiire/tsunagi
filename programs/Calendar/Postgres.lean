module
public import Calendar.App
public import TsunagiPostgres
public import Tsunagi.Config
/-! The same as `Main.lean`, but the calendars are in PostgreSQL, in the tables `calendar` and `calendar_event`, which other programs can read too. Each change is a transaction, and those of different calendars go on at the same time, over the connections of the pool. What browsers look at is in memory as well, so to tell them asks the database nothing.

The settings are in `.calendar.conf` in the directory where it runs, or in the environment, such as `CALENDAR_DATABASE_PASSWORD`: see `Config` below. `calendarpostgres sample > .calendar.conf` writes a file to begin with. An address behind the name of the program counts before both. Several of these programs can use the same tables, also on different computers: each tells the others with `NOTIFY` what has changed. -/

@[expose] public section
open Tsunagi

/-! ## Settings -/

/-- As for all programs with PostgreSQL, but a whole calendar can be a large answer. -/
structure Database extends postgresSettings.Config where
  answer := .mega 60
structure Config where
  /-- Where the calendars are: 127.0.0.1:18090 is for this computer only, 0.0.0.0:18090 or [::]:18090 for others too. -/
  address : Address := ⟨.four 0x7f000001, 18090⟩
  database : Database
def wrong (c : Config) : List String := c.database.wrong
tsu config settings of Config file ".calendar.conf" environment "CALENDAR" check wrong

tsu function asked (arguments : texts) -> start | sample | bad := match arguments with
  | [] => start
  | ["sample"] => sample
  | [s] => if (Address.read s).isSome then start else bad
  | _ => bad
tsu function usage -> ok (text : text) := ok "usage: calendarpostgres [ADDRESS:PORT | sample]\n"
tsu function choose (arguments : texts, config : Config) -> ok (address : address, config : postgresSettings.Config) :=
  ok ((arguments.head?.bind Address.read).getD config.address) config.database.toConfig

namespace deskTable

/-! What is asked, in plain Lean. Each of these is one transaction. -/

/-- Where all programs with these tables say what has changed. -/
def channel : String := "tsunagi_calendar"
/-- Everybody in the database can hear this, and the key is a secret. So this says only enough to find the calendar for those who have it already: 32 of its 128 bits. -/
def sign (key : String) : Nat := (calendar.checksum key.toUTF8).toNat
def saying (key : String) (seq : Nat) : postgres.Db Unit := postgres.Db.notify channel s!"{sign key} {seq}"

def columns : postgres.Sql := sql!"id, rev, title, start, stop, repeats, till, color, note, author"
def eventIn (row : postgres.Row) : Option calendar.Event :=
  return { id := ← row.get 0, rev := ← row.get 1, title := ← row.get 2, start := ← row.get 3, stop := ← row.get 4, repeats := ← row.get 5, till := ← row.get 6, color := ← row.get 7, note := ← row.get 8, author := ← row.get 9 }
/-- Name and number of the last change. `lock`: how long others must wait. -/
def head (key : String) (lock : postgres.Sql) : postgres.Db (Option (String × Nat)) :=
  postgres.Db.one? sql!"select name, seq from calendar where key = {key} for {lock}" fun row => return (← row.get 0, ← row.get 1)

/-- All of a calendar, as it was at one moment: until all is read, nobody changes it. -/
def whole (key : String) : postgres.Db (Option calendar.Calendar) := do
  let some (name, seq) ← head key sql!"share" | return none
  let events ← postgres.Db.all sql!"select {columns} from calendar_event where calendar = {key}" eventIn
  return some { name, seq, events := .ofList (events.map fun e => (e.id, e)) }

/-- What became of a wish, and what has changed, if anything. -/
structure Done where
  outcome : calendar.Outcome
  key : String := ""
  seq : Nat := 0
  change : Option calendar.Change := none

/-- Until the end of the transaction nobody else changes this calendar. The rules are those of `Calendar.decide`, which gets as much of the calendar as it asks for. -/
def doing (wish : calendar.Wish) : postgres.Db Done := do
  let key := wish.key
  if let .new _ name := wish then
    let count ← postgres.Db.one? sql!"select count(*) from calendar" (·.get 0)
    if count.getD 0 ≥ calendar.mostCalendars then return ← .undone { outcome := .full }
    let _ ← postgres.Db.query sql!"insert into calendar (key, name, seq) values ({key}, {name}, 1)"
    return { outcome := .done none, key, seq := 1, change := some (.new name) }
  let some (name, seq) ← head key sql!"update" | .undone { outcome := .missing }
  let id := match wish with | .put _ e => e.id | .remove _ id _ _ => id | _ => ""
  let old ← if id.isEmpty then pure none else postgres.Db.one? sql!"select {columns} from calendar_event where calendar = {key} and id = {id}" eventIn
  match { name, seq, events := .ofList (old.toList.map fun e => (e.id, e)) : calendar.Calendar }.decide wish with
  | .inl outcome => .undone { outcome }
  | .inr change =>
    let seq := seq + 1
    let _ ← postgres.Db.query sql!"update calendar set seq = {seq} where key = {key}"
    saying key seq
    match change with
    | .new _ => return { outcome := .missing }
    | .rename name _ =>
      let _ ← postgres.Db.query sql!"update calendar set name = {name} where key = {key}"
      return { outcome := .done none, key, seq, change := some change }
    | .remove id _ =>
      let _ ← postgres.Db.query sql!"delete from calendar_event where calendar = {key} and id = {id}"
      return { outcome := .done none, key, seq, change := some change }
    | .put e =>
      if old.isNone then
        let count ← postgres.Db.one? sql!"select count(*) from calendar_event where calendar = {key}" (·.get 0)
        if count.getD 0 ≥ calendar.mostEvents then return ← .undone { outcome := .full }
      let e := { e with rev := seq }
      let _ ← postgres.Db.query sql!"insert into calendar_event (calendar, {columns}) values ({key}, {e.id}, {seq}, {e.title}, {e.start}, {e.stop}, {e.repeats}, {e.till}, {e.color}, {e.note}, {e.author}) on conflict (calendar, id) do update set rev = excluded.rev, title = excluded.title, start = excluded.start, stop = excluded.stop, repeats = excluded.repeats, till = excluded.till, color = excluded.color, note = excluded.note, author = excluded.author"
      return { outcome := .done (some e), key, seq, change := some change }

/-- Makes the tables if there are none, and sees whether they are ours. -/
def tables_ : postgres.Db Nat := do
  let _ ← postgres.Db.query sql!"create table if not exists calendar (key text primary key, name text not null, seq bigint not null)"
  let _ ← postgres.Db.change sql!"select key, name, seq from calendar limit 0"
  let _ ← postgres.Db.query sql!"create table if not exists calendar_event (calendar text not null references calendar on delete cascade, id text not null, rev bigint not null, title text not null, start text not null, stop text not null, repeats text not null, till text not null, color integer not null, note text not null, author text not null, primary key (calendar, id))"
  postgres.Db.change sql!"select calendar, {columns} from calendar_event limit 0"

/-! And who carries it out. -/

abbrev Whole := Option calendar.Calendar
tsu plans wholes of Whole
tsu plans changes of Done
tsu plans tables of nat
abbrev Seqs := List (String × Nat)
tsu plans seqs of Seqs
tsu function planOf (key : text) -> ok (plan : wholes.Plan) := ok (whole key)
tsu function planTo (wish : desk.Wish) -> ok (plan : changes.Plan) := ok (doing wish)
tsu function planFor -> ok (plan : tables.Plan) := ok tables_

/-- What is being read just now. If it changes meanwhile, it is not in memory yet, and still must be read again. -/
abbrev Keys := List String
tsu cell reading : Keys := []
tsu function begins (key : text) -> ok writes reading := ok (key :: reading)
tsu function ends (key : text) -> ok writes reading := ok (reading.erase key)

/-- puts a calendar that was read into memory, if what is there is not newer -/
tsu function store (key : text, result : Whole) -> yes (kept : room.Calendar) | no writes room.all :=
  match result with
  | none => no all
  | some new => match all[key]? with
    | some old => if old.seq ≥ new.seq then yes old all else yes new (all.insert key new)
    | none => yes new (all.insert key new)
tsu function look (key : text) -> yes (kept : room.Calendar) | no reads room.all := match all[key]? with | some c => yes c | none => no
/-- a change that is saved. `gap`: another one before it is not here yet, or the calendar is not. Its task may come later, or never if it has lost the database -/
tsu function told (result : Done) -> ok | nothing | gap (key : text) writes room.all :=
  match result.change with
  | none => nothing all
  | some c =>
    let old := all[result.key]?.getD {}
    if old.seq ≥ result.seq then ok all
    else if old.seq + 1 == result.seq then ok (all.insert result.key (old.on result.seq c))
    else gap result.key all
/-! What is logged. What people wrote is not in it, nor a key: `Problem.text` can have a whole row in it, so only the number and the message of a problem are. -/
tsu log notSaved error "a change was not saved, and the one who wanted it was told" (why : text)
tsu log unknown error "nobody knows whether a change was saved" (why : text)
tsu log notRead error "a calendar could not be read" (why : text)
tsu log hears info "hears of what other programs change"
tsu log deaf warn "does not hear of what other programs change until it can listen again" (why : text)

tsu function outcomeOf (result : Done) -> ok (outcome : desk.Outcome) := ok result.outcome

/-- for the log and for the browser: it has nothing of what is in the rows -/
tsu function whyOf (problem : postgres.Problem) -> ok (why : text) := ok problem.safeText
tsu function noAnswer (why : text) -> ok (answer : http.Answer) := ok (calendar.Outcome.failed why).answer
tsu function noMore -> ok (why : text) := ok "there is no room in the database now"
tsu function failure (why : text) -> ok (outcome : desk.Outcome) := ok (.failed why)
tsu function unsure (why : text) -> ok (outcome : desk.Outcome) := ok (.failed ("nobody knows whether it was. " ++ why))
tsu function keyOf (wish : desk.Wish) -> ok (key : text) := ok wish.key

/-- for `load` alone -/
tsu part fetch_ (key : text) -> yes (kept : room.Calendar) | no | failed (why : text)
  planOf
  wholes.poolRun seconds=10
    | none => noMore; notRead; return failed
    | lost | unknown | failed => notRead; return failed
    | refused => whyOf; notRead; return failed
  store
    | no => return no
  tell key=3
  return yes
/-- a calendar as it is in the database, and from then on in memory -/
tsu part load (key : text) -> yes (kept : room.Calendar) | no | failed (why : text)
  begins
  fetch_
    | no => ends; return no
    | failed => ends; return failed
  ends
  return yes
/-- a calendar -/
tsu part known (key : text) -> yes (kept : room.Calendar) | no | failed (answer : http.Answer)
  look
    | yes => return yes
  load
    | no => return no
    | failed => noAnswer; return failed
  return yes

/-- what became of a wish. If it is `.done`, it is in the database. Whoever is not sure can wish for the same again, and it is done once -/
tsu part settle (wish : desk.Wish) -> ok (outcome : desk.Outcome)
  planTo
  changes.poolRun seconds=10
    | none => noMore; notSaved; failure; return ok
    | failed => notSaved; failure; return ok
    | refused => whyOf; notSaved; failure; return ok
    | lost | unknown =>
      deskTable.unknown
      unsure
      -- If it was saved after all, those who look must hear of it.
      keyOf
      load
        | yes | no | failed => return ok
  outcomeOf
  told
    | nothing => return ok
    | gap =>
      load
        | yes | no | failed => return ok
  tell key=3
  return ok

/-! ## What other programs change

What is in memory must be as new as the database. So this listens first, then sees what has changed before that, and then hears of the rest. If anything goes wrong, it begins again. -/

tsu function channels -> ok (channels : texts) := ok [channel]
tsu function planAll -> ok (plan : seqs.Plan) := ok (postgres.Db.all sql!"select key, seq from calendar" fun row => return (← row.get 0, ← row.get 1))
/-- what is in memory and older than in the database -/
tsu function older (result : Seqs) -> ok (keys : texts) reads room.all, reading :=
  ok ((result.filter fun (key, seq) => reading.contains key || (all[key]?).any (·.seq < seq)).map (·.1))
/-- the same, by what was heard. What this program has changed itself is there already, most often -/
tsu function changed (notices : postgres.Notices) -> ok (keys : texts) reads room.all, reading :=
  let last : Std.TreeMap Nat Nat := notices.foldl (init := {}) fun last n => match n.text.splitOn " " with
    | [sign, seq] => match sign.toNat?, seq.toNat? with
      | some sign, some seq => last.insert sign (max seq (last.getD sign 0))
      | _, _ => last
    | _ => last
  let known := all.foldl (init := []) fun l key c => if (last[sign key]?).any (c.seq < ·) then key :: l else l
  ok (known ++ reading.eraseDups.filter fun key => last.contains (sign key) && !known.contains key)
tsu function first (keys : texts) -> some (key : text, keys : texts) | none := match keys with | k :: l => some k l | [] => none
tsu part loadAll (keys : texts) -> ok | failed (why : text)
  repeat
    first
      | none => return ok
    load
      | yes | no => continue
      | failed => return failed

/-- until something goes wrong. `silent`: it never began -/
tsu part listenOnce -> over (why : text) | silent (why : text)
  channels
  postgres.poolListen seconds=10
    | none => return silent
  planAll
  seqs.poolRun seconds=10
    | none => noMore; postgres.closeListening; return over
    | lost | unknown | failed => postgres.closeListening; return over
    | refused => whyOf; postgres.closeListening; return over
  older
  loadAll
    | failed => postgres.closeListening; return over
  hears
  repeat
    postgres.waitNotices seconds=30
      | lost => return over
      | none =>
        postgres.stillThere seconds=10
          | lost => return over
        continue
    -- What this program has saved is heard at about the same time as it is told. With this, it is seldom read once more.
    afterMilliseconds milliseconds=5
    sleepUntil
    changed
    loadAll
      | failed => postgres.closeListening; return over

tsu function never_ -> ok (tries : nat) := ok 0
tsu function once_ -> ok (tries : nat) := ok 1
/-- so that a database that is away for long does not fill the log -/
tsu function firstTry (tries : nat) -> yes (tries : nat) | no (tries : nat) := if tries == 0 then yes 1 else no (tries + 1)
/-- hears of what other programs change, as long as this one runs -/
tsu part follow -> never
  never_
  repeat
    listenOnce
      | over => deaf; once_
      | silent => firstTry
          | yes => deaf
    after seconds=1
    sleepUntil

/-- finds the database, and makes the tables if there are none -/
tsu part open_ (outside : outside, config : postgresSettings.Config) -> ok | failed (why : text)
  postgresSettings.take
    | failed => return failed
  planFor
  tables.poolRun seconds=10
    | none => noMore; return failed
    | lost | unknown | failed => return failed
    | refused => whyOf; return failed
  return ok

end deskTable

tsu use app as tableApp with desk as deskTable
tsu use app as safeTableApp with desk as deskTable, http as https, connection as served

tsu logged main (outside : outside)
  nameProcess name="calendar"
  arguments
    | err => reasonText text=why; giveUp
  asked
    | bad => usage; print; exit status=2
    | sample =>
      settings.sample
      write text=text
        | ok => exit status=0
        | err => exit status=1
  settings.load
    | bad => giveUp
  choose
  split
    | new =>
      untilStopped
  deskTable.open_
    | failed => giveUp
  split
    | new =>
      deskTable.follow
  tlsFiles.load
    | bad => giveUp
    | none =>
      startOn
        | failed => giveUp
      sayPlain
      serveOrTold most=1000 key=9
        | told => close it=socket; finish
        | err => close it=socket; breakDown
      noDelay
        | err => close it=conn; finish
      -- Without an address the client has gone already.
      peerAddress address=client
        | err => close it=conn; finish
      access.ofClient
      tableApp.client
      finish
    | tls =>
      split
        | new =>
          tlsFiles.renew
      startOn
        | failed => giveUp
      sayTls
      serveOrTold most=1000 key=9
        | told => close it=socket; finish
        | err => close it=socket; breakDown
      noDelay
        | err => close it=conn; finish
      -- Without an address the client has gone already.
      peerAddress address=client
        | err => close it=conn; finish
      tlsServer.currentIdentity
        | missing => close it=conn; finish
      -- Another thread signs, so that who listens already does not wait.
      tlsServer.agreeApart seconds=10
        | failed => access.noTls; finish
      access.ofClient
      safeTableApp.client
      finish
