# PostgreSQL for Tsunagi

Asks a PostgreSQL, on this computer or, over TLS, on another one. A transaction that was begun must be ended, or the program does not build. It speaks with the server itself, without `libpq`, so all that is open is known to Tsunagi.

```toml
[[require]]
name = "tsunagi-postgres"
git = "https://github.com/osiire/tsunagi"
subDir = "postgres"
rev = "v0.4.0"
```

This brings `tsunagi` along, in the version that belongs to it. `../Tsunagi/README.md` says how to write a program. A whole one:

```lean
module
public import Tsunagi
public import TsunagiPostgres
public section
open Tsunagi

tsu function adding (name : text) -> ok (sql : postgres.Sql) :=
  ok sql!"insert into guest (name) values ({name}) returning id, name"
/-- Every column says what it should be. -/
tsu function reading (rows : postgres.Rows) -> ok (text : text) | bad :=
  match rows.one fun row => do let id : Nat ← row.get 0; let name : String ← row.get 1; return s!"{id}: {name}\n" with
  | some s => ok s
  | none => bad
tsu function line (why : text) -> ok (text : text) := ok (why ++ "\n")
tsu function because (problem : postgres.Problem) -> ok (text : text) := ok (problem.text ++ "\n")

tsu main
  address text="127.0.0.1:5432"
    | bad => exit status=1
  environment name="PGPASSWORD" text=password
    | missing => print text="PGPASSWORD is not set\n"; exit status=1
  postgres.connect user="postgres" database="postgres" seconds=5
    | refused => because; print; exit status=1
    | failed => line; print; exit status=1
  postgres.begin seconds=5
    | lost => line; print; exit status=1
  adding name="Ann"
  postgres.queryIn seconds=5
    | refused =>
      because
      print
      postgres.undo seconds=5
        | lost => exit status=1
      postgres.close
      exit status=1
    | lost => line; print; exit status=1
  postgres.commit seconds=5
    | refused => because; print; postgres.close; exit status=1
    | unknown => line; print; exit status=2
  postgres.close
  reading
    | bad => exit status=1
  print
  exit status=0
```

## What a connection can do

| It is | when | and then there is |
|---|---|---|
| `postgres.ready` | after `connect`, `connectLocal`, and at the end of a transaction | `query`, `begin`, `beginWith`, `limitAnswers`, `listen`, `close` |
| `postgres.begun` | after `begin` | `queryIn`, `commit`, `rollback`, `mark`, `unmark` |
| `postgres.spoilt` | after something was refused in a transaction. PostgreSQL does nothing more in it | `undo`, and `undoToMark` if there was a `mark` |
| `postgres.listening` | after `listen` and `poolListen` | `waitNotices`, `stillThere`, `closeListening` |

- `refused` has a `problem`: `code` (such as `23505`, see the manual of PostgreSQL), `message`, `detail`, and `constraint`, the name of the rule that was broken. If the server says them, there are also `hint`, `position` (where in the SQL text, counted in signs from 1), `table`, `column`, and `context`, which can have many lines. `problem.text` is for people, with the first three, the position and the hint. **It can have values from the rows in it**, such as `Key (name)=(Ann) already exists`. For a log take `problem.safeText`, or give the `problem` itself to a `tsu log`: that has the code, table, column and rule, and the message only if PostgreSQL puts no value into those with this code.
- `lost`: the connection is closed. After a `query` that changes something **nobody knows whether it was done**. A transaction that was not yet at `commit` is not kept.
- `unknown` is the same for `commit`: it may be kept, or not. To do it again could do it twice. Give what you save a key of its own, and look whether it is there.
- `seconds` is for sending each piece, and then once for the whole answer. When they are over, the connection is closed, but the server may go on for a while. `statement_timeout` in PostgreSQL ends it there too: for one connection with `query` and `sql!"set statement_timeout = 5000"`, for the pool with `settings`, see below.
- What begins or ends a transaction does not go through `query` or `queryIn`. The types do not see that, but the server says after each answer how it stands, and then the connection is `lost`.
- An answer is kept in memory as a whole. If it has more than 16 MB, the connection is `lost`. `postgres.limitAnswers most=100000000` changes that for a `ready` connection, up or down, and it stays so, also in transactions.
- Two transactions that change the same rows in another order can wait for each other. PostgreSQL then refuses one (`40P01`). Nothing here prevents that; `../programs/Ledger/Main.lean` shows how to.

## In plain Lean: plans

What to ask next often depends on the last answer. That can be written in plain Lean, with `do`. A `postgres.Db α` only says what to ask, and what to make of the answers. It is a value, and nothing happens in it:

    def cents (name : String) : postgres.Db Nat := do
      match ← postgres.Db.one? sql!"select cents from purse where name = {name}" (·.get 0) with
      | some n => return n
      | none => .failed s!"there is no {name}"

    def move (a b : String) (n : Nat) : postgres.Db Nat := do
      if (← cents a) < n then .failed s!"{a} has not so much"
      for (name, change) in [(a, -(n : Int)), (b, (n : Int))] do
        let _ ← postgres.Db.change sql!"update purse set cents = cents + {change}::bigint where name = {name}"
      cents a

    tsu plans moves of nat
    tsu function moving (a : text, b : text, n : nat) -> ok (plan : moves.Plan) := ok (move a b n)

`tsu plans moves of nat` makes a small library for all plans that end with a `nat`. It can be any type of Lean. Then a part says

    moving
    moves.poolRun seconds=5
      | done => ...
      | failed => ...
      | refused => ...
      | none | lost | unknown => ...

or `moves.run` with a `conn` that is `ready`. For TLS: `tsu use moves as safeMoves with postgres as postgresTls`.

- **A plan is one transaction.** It is sent together with the first question, so it costs one question more, for the end. It is all kept at `done`, and nothing of it after `failed` (the plan said so), `refused` (the server did) and `lost`. `unknown` is as above.
- `.undone a` ends with `a` as well, but nothing is kept: for example if somebody else has changed the same before. Then there is no `unknown`. To throw all away and have no `a`, there is `.failed`.
- `Db.query` gives the rows, `Db.all` and `Db.one?` read them, and `Db.change` says how many were changed.
- After `Db.tryQuery` the plan goes on also if it is refused, and gets the `problem`: for example to take another name if one is there already. It sets a mark (`SAVEPOINT`), so it asks the server two things more.
- Between two questions other tasks run, but the transaction stays open. In a plan there is only the database: for files or other servers use parts.
- If a plan is `refused` with `40P01` or `40001`, it was in the way of another one. As nothing was kept, it can be run again; nothing here does so by itself.
- For another isolation level, `set transaction isolation level serializable` must be the first question of the transaction, with `Db.change` in a plan: PostgreSQL refuses it after any other, and also behind a mark, so not with `Db.tryQuery`. For all transactions of a pool, put `("default_transaction_isolation", "serializable")` into its `settings`, see below.
- `plan.pretend answer state` runs it with a function in place of the server: for tests without one, and for proofs that hold whatever the server says.

`../programs/Memo/Postgres.lean` is an example.

For parts, `beginWith` sends `BEGIN` and the first question at once, as `poolBeginWith` does for the pool. `mark`, `unmark` and `undoToMark` do the same as `tryQuery`, and `poolMark`, `poolUnmark` and `poolUndoToMark` for the pool.

## Many at once: the pool

To connect takes time, and PostgreSQL allows only some connections. So a server calls `setUpPool` once at its beginning, and then never has a connection in its hands:

    postgres.setUpPool
    ...
    postgres.poolQuery seconds=5
      | refused => ...
      | none => ...
      | lost => ...

`setUpPool` takes a `server_ : postgres.Server`, which a function of yours makes: `{ place := .here address, user := "app", database := "app", password, most := 10 }`, or `.socket place` for one in the file system. `postgresSettings.setUp most=10 answer=16777216` makes it of the environment and calls `setUpPool`: `DATABASE` is a socket or an address of this computer, and `PGUSER`, `PGDATABASE` and perhaps `PGPASSWORD` are as for `psql`. It is not for TLS, and does not look at `PGSSLROOTCERT`: for that there is `postgresTlsSettings`, [below](#over-tls).

With the settings of the program in a file (`tsu config`, see `../Tsunagi/README.md`), take a field `database : postgresSettings.Config`. It has `place`, `user`, `name`, `password`, `most` and `answer`, and `postgresSettings.take config=database` calls `setUpPool` with them. `Config.wrong` is for `check`. `../programs/Calendar/Postgres.lean` does this.

- `settings := [("statement_timeout", "5000"), ("application_name", "shop")]` in the `Server` are settings of PostgreSQL that every connection of the pool begins with, and those of `poolListen` too. A `set` in a `poolQuery` would change only the one connection that it happens to get. If the server does not know one, there is no connection, and `none` says why. `client_encoding`, `bytea_output`, `DateStyle` and `TimeZone` cannot be set, as the reading of values hangs on them.
- `poolQuery` is `query`. `poolBegin` begins a transaction, which is `postgres.pooled`; then come `poolQueryIn`, `poolCommit`, `poolRollback`, and `poolUndo` after something was refused. Each gives the connection back when it is done with it, also when it broke. So none can be forgotten.
- `none`: there was no connection within `seconds`, so nothing was done. `lost` and `unknown` are as above.
- There are never more than `most` connections, and at most 100. Who wants one more waits, and all are served in the order in which they came. In a transaction, do not ask for a second one: if all do that, all wait for each other until the time is over.
- Before one is used again, it is looked whether the server has ended it. So after a new start of PostgreSQL the program simply goes on.
- What `set` or a temporary table leaves behind in a connection, the next one finds there.

`../tests/postgres/Pool.lean` uses these parts alone, and `../programs/Memo/Postgres.lean` through plans.

## To hear what others change: `LISTEN`

PostgreSQL can tell a program at once that something has happened. Whoever changes it says so, in SQL with `NOTIFY` or in a plan with

    postgres.Db.notify "orders" (toString id)

and nobody hears it before the transaction is kept, or at all if it is not. Who wants to hear it has a task of its own for that, with a connection that does nothing else:

    channels                                    -- a function of yours that gives `["orders"]`
    postgres.poolListen seconds=5
      | none => ...
    -- Now read from the database what is in memory: before this, nobody has listened.
    repeat
      postgres.waitNotices seconds=30
        | lost => ...                           -- begin again, with `poolListen`
        | none =>
          postgres.stillThere seconds=5
            | lost => ...
          continue
      -- `notices` is a list, and each has a `channel` and a `text`.
      ...

- **What is said while nobody listens is lost.** So always listen first and then read, also after `lost`. Then nothing is missed, but something may be heard that one has read already.
- `poolListen` makes a connection with what `setUpPool` knows. It is one more than the `most` of the pool. `postgres.listen` does the same with a connection that is `ready`.
- `waitNotices` ends as soon as something comes, with all that is there, in its order. That the server ends the connection is seen at once. That its computer has vanished without a word is seen only by `stillThere`.
- Names are taken as they stand, with 1 to 63 bytes. In SQL, `notify Orders` means `orders`, and `notify "Orders"` means `Orders`.
- A text has less than 8000 bytes. So rather say which row it is than what is in it. **Everybody who can connect to the database can listen, and can say anything**: no secrets, and what comes must be looked at like anything from outside.
- For what is told over Redis already, there is [`../redis/`](../redis/README.md).
- It does not go through a PgBouncer that gives out connections for one transaction each.

`../programs/Calendar/Postgres.lean` does all of this.

## Questions and their values

A question is a `postgres.Sql`, and is written with `sql!`:

    sql!"select name from guest where age > {age} and town = {town}"

**What stands in `{}` never becomes a part of the SQL text.** The server gets `... age > $1 and town = $2`, and the values beside it. So whatever people write, nobody can write SQL with it, and it is proved that the text is the same for all values (`Sql.text_with`). A `String` is no `Sql`: what was put together with `s!"..."` or `++` is an error where it is asked.

- In `{}` can be a `String`, `Nat`, `Int`, `Bool`, `ByteArray`, what is below, a `List` or an `Array` of these, and an `Option`, where `none` is NULL. A `postgres.Value` can stand there too: `.text name`, `.nat 3`, `.null` and so on.
- A value needs no quotation marks. In `'{name}'` it would be only text, so that is an error, as are a `'` that is not closed, and `$1`. For a `{` in the text write `\{`.
- **Another `sql!` in `{}` becomes a part of the question**, with its own values. So a search with as many conditions as there are words is

      let conditions := words.map fun word => sql!"strpos(key, {word}) > 0"
      sql!"select {columns} from memo where {postgres.Sql.join sql!" and " conditions}"

  with `def columns : postgres.Sql := sql!"id, text"`. `join` of an empty list is an empty text, so there must be one condition at least, such as `true`.
- The name of a table or a column cannot be a value. If it is known only when the program runs, for example the column to sort by, `postgres.quoted name` makes a `Sql` of it, with `"` around it, or `none` if it cannot be a name. It is taken as it stands: `Guest` is not `guest`. Whether somebody may see that column is another question, so better choose from a list of your own.
- PostgreSQL finds out from the place where a value stands what it is. Sometimes it needs help: `{n}::numeric`. The same value in two places is two values for it, so both may need that.
- `postgres.Sql.unchecked text` takes a text as it is. It is for SQL that comes from a file of your own, and the only way around all this: so look for that word when you read a program. With a text from outside, whoever sent it can do all that the program may do.
- `sql.text` and `sql.values` are what the server gets.

`rows.all` reads all rows, `rows.one` the only one, and both give `none` if something is not as expected. In a row, `row.get 0` gives the first column as what is wanted there: `String`, `Nat`, `Int`, `Bool`, `ByteArray`, and an `Option` of these if it can be NULL. A `String` is whatever PostgreSQL writes. `rows.count` says how many rows were changed or found, and `rows.names` has the names of the columns.

### Numbers with a point

| In PostgreSQL | read as | as a `Value`, if one is needed |
|---|---|---|
| `numeric` | `Decimal`, which is exact. See `../Tsunagi/README.md` | `.decimal d` |
| `double precision`, `real` | `Float` | `.float f` |

- A `numeric(18)` has nothing behind the point, so it can be read as an `Int` too.
- **Take `Decimal` for a `numeric`.** It can be read as a `Float` as well, and then it is rounded without a word.
- `NaN` and `Infinity` can stand in a `numeric`, but are no `Decimal`: they are `none`. A `Float` can be both.
- A column such as `numeric(18, 2)` rounds what it gets, and says nothing.
- A `Float` comes back as the same, to the last bit. A `real` is read as the number that PostgreSQL shows: `0.1` is the `0.1` of Lean.

### Arrays and JSON

| In PostgreSQL | read as | as a `Value` |
|---|---|---|
| `int[]`, `text[]` and all others | `List Nat`, `List String` and so on, or `Array` | `.list [.nat 1, .nat 2]` |
| an array with NULL in it | `List (Option Nat)` | `.list [.nat 1, .null]` |
| `int[][]` | `List (List Nat)` | `.list [.list [.nat 1], .list [.nat 2]]` |
| `json`, `jsonb` | `json.Value` | `.json j` |

- Many values at once are one list: `sql!"select name from guest where id = any({ids})"`. An empty list is right too, and then finds nothing. If the server cannot see what the elements are, say it: `{ids}::int[]`.
- An array with NULL in it, or with more dimensions than the type in Lean, is `none`, and not read as something else. An array that does not begin to count at 1 loses that.
- `json.Value` is that of `Tsunagi.Data`, see `../http/README.md` for how to take it apart: `do let j : json.Value ← row.get 0; (← j.field "name").asText`. Its limits hold here too, and what goes beyond them is `none`.
- `json.Value.null` in `{}` is the `null` of JSON, and an `Option` that is `none` is NULL. To tell them apart when reading, take `Option json.Value`: it is `some .null` for the first, and `none` for the second.
- `jsonb` does not take a text with a zero in it (`\u0000`), and says so (`22P05`).

### Dates and times

They are those of `Std.Time`, which comes with Lean:

| In PostgreSQL | read as | as a `Value` |
|---|---|---|
| `date` | `Std.Time.PlainDate` | `.date d` |
| `time` | `Std.Time.PlainTime` | `.time t` |
| `timestamp` | `Std.Time.PlainDateTime` | `.plain t` |
| `timestamptz` | `Std.Time.Timestamp` | `.moment t`, or `.zoned t` for a `Std.Time.DateTime`, which has a zone |

- A `timestamptz` does not keep a zone, in spite of its name: it is a moment. `.zoned` writes the right moment, and the zone is gone. If you need it again, keep its name in a column of its own.
- **Take care that `.moment` and `.zoned` go to a `timestamptz`, and `.plain` to a `timestamp`.** PostgreSQL takes them the other way round without a word, and drops the offset. When reading, that is noticed: a `timestamp` is not read as a `Timestamp`, nor the other way round.
- The time zone of each connection is UTC, whatever the server is set to. So `current_date` and `t::date` are days in UTC as well. For others say it in the SQL text: `(t at time zone 'Asia/Tokyo')::date`.
- PostgreSQL keeps microseconds. What is less is cut off when it is written.
- Only the years 1 to 9999 are read. `infinity`, years BC, later ones, and the time `24:00:00` are `none`. As text they can be had: `row.get 0` as a `String`.
- For the time that it is now, ask Tsunagi or `now()`. `Std.Time` has functions of its own for that and for the time zone of the computer, but they go past Tsunagi.

## All SQL in the log

If the program has a log (`tsu logged main`, see `../Tsunagi/README.md`), one line in `.log.conf` puts all that the server is asked into it:

    level postgres = debug

    2026-12-29T14:43:12.123Z debug postgres.asks asks the database sql="BEGIN; insert into guest (name) values ($1) returning id, name" values=["Ann"]
    2026-12-29T14:43:12.125Z debug postgres.asks asks the database sql="COMMIT"

- That is all of it, over TLS too: questions, plans, the pool, `BEGIN`, `COMMIT`, `ROLLBACK`, marks, `LISTEN`, and the `select 1` of `stillThere`. What is sent at once is one line, with `; ` between.
- `values` has what `$1`, `$2` and so on stand for, in their order. Bytes are shown as PostgreSQL writes them (`\x00ff`). Of a value with more than 10000 bytes there are only the first 10000, and how many it has.
- **So all that the program saves or looks for is in the log, also what is secret or about people.** It is for finding mistakes, and not to be left on. Only the password for the database itself is never there, as that is not SQL.
- A line is made just before the question is sent, so one that is never answered has one too. It does not say how long it took or what came of it. What cannot be sent, such as a text with a zero in it, has none.
- With `level = debug` for the whole program these lines come too, with the values. `level postgres = info` takes them away.

## Connecting

- `postgres.connect` goes over TCP, only to this computer (`127.x.x.x`, `::1`). Nothing is hidden on the way, so another one is refused: that needs TLS, see below.
- `postgres.connectLocal` takes a `place`, most often `/run/postgresql/.s.PGSQL.5432`. There the server can know from Linux who we are, and needs no password.
- If the server asks for a password, then with `scram-sha-256`, the usual way since PostgreSQL 14. The password is not sent, and the server has to show that it knows it too. A server that wants it in the clear or as MD5 gets nothing. If the server does not ask, it has not shown anything.
- The password can have only the letters, digits, signs and spaces of ASCII. To work it out takes about 30 ms for each new connection, and all other tasks wait for so long.

## Over TLS

`public import TsunagiPostgres.Tls` brings `postgresTls`. It has all that `postgres` has, also the pool, for connections over TLS:

    loadFile path=file              -- certificates to trust, such as the one that the provider of the database gives
      | missing | err => ...
    trustIn
      | bad => ...
    dns.server
    postgresTls.connect host="db.example.com" port=5432 user="app" database="app" seconds=10
      | refused => ...
      | failed => ...
    postgresTls.query ...

For the pool, `public import TsunagiPostgres.TlsSettings` brings `postgresTlsSettings`, with which a program needs only `postgresTlsSettings.take config=database`, and then `postgresTls.poolQuery` and so on. A field `database : postgresTlsSettings.Config` has the same as that of `postgresSettings`, but `place` is such as `db.example.com:5432` or `[2001:db8::1]:5432`, and `trust` is a file with the certificates to trust. `postgresTlsSettings.setUp most=10 answer=16777216` takes the same from the environment: `DATABASE`, `PGUSER`, `PGDATABASE`, perhaps `PGPASSWORD`, and `PGSSLROOTCERT`. Both read the file with the certificates at once, so say them before `confine`. A new one there counts from the next start on.

- The server must have a certificate for `host`, from somebody in `trust`. There is no way to leave that out. In the words of `libpq` this is always `sslmode=verify-full`. If the server does not do TLS, there is no connection, and nothing goes out in the clear.
- `Values`, `Rows`, `Problem` and `Server` are the same, and are called `postgres.Rows` here too. For the pool, `place` is `.secure host port dns trust`.
- Parts of a program that take a `postgres.ready` can be had for the other kind with one line, `tsu use bank as safeBank with postgres as postgresTls`, as in `../programs/Ledger/Main.lean`.
- Whether the certificate was called back is not asked. Who wants that takes `postgresTlsDoor.go`, then `revocation.check` of `tsunagi-http`, then `postgresTls.agree`.
- If the server is silent for a minute, Linux asks whether it is still there, and after about two the connection is broken. So what is on the way does not forget a connection that lies in the pool, and one that is dead is not used again.
- To agree takes some milliseconds for each new connection, besides the 30 ms for the password, and all other tasks wait for so long.

## What is proved, and what is not

What `../README.md` says holds here too, since this is made of the same words. Also, a message that was written is read as the same again, whatever stands before and behind it (`take_message`). That the messages are those that PostgreSQL means, and that SHA-256 is right, is not proved. `../tests/postgres.py` tries it, with and without TLS, with a server that lies, breaks off after each byte, and is slow, and `../tests/postgres/real.py` and `memo.py` there with the real one (18.7).

What is missing is in `../LIMITS.md`.
