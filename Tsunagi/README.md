# Writing a Tsunagi program

A program is a Lean file. What it does with Linux is written with the words below, each after `tsu`. All else is plain Lean. Lean checks both, and shows what is wrong where it stands. A whole web server:

```lean
module
public import Tsunagi
public import TsunagiHttp
public section
open Tsunagi

/-- How many have asked. All tasks share it. -/
tsu cell count : nat := 0

/-- Counts one more. -/
tsu function greet -> ok (body : text) writes count :=
  ok s!"hello, number {count + 1}\n" (count + 1)

theorem greet_counts (n : Nat) : (greet.run n).2.1.1 = n + 1 := by simp [greet.run]

tsu part visit (conn : connection) -> done
  http.readHead seconds=5
    | tooLong => http.refuse status=431 body="too long\n"; return done
    | late => http.answer status=408 body="too slow\n"; return done
    | gone => close it=conn; return done
  greet
  http.answer status=200
  return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=18209
    | failed => print text="the port is in use\n"; exit status=1
  repeat
    door.next most=100
      | over | failed => exit status=1
    guest.spawn
```

Take the package in `lakefile.toml`, with an executable whose root is this file. A web server takes `tsunagi-http` instead, which brings this one along: see `http/README.md`, also for clients that ask more than once. It needs Linux 7.0 or later (or 6.12 or 6.18, but [without `confine`](Linux/README.md#kernels)), `cc` and the headers of libc (`libc6-dev`). The version of Lean is in `lean-toolchain`. `programs/` is a project of this kind.

```toml
[[require]]
name = "tsunagi"
git = "https://github.com/osiire/tsunagi"
rev = "v0.4.0"

[[lean_exe]]
name = "hello"
root = "Hello"
```

- The file begins with `module`. Without it all of Lean would be in the executable, so `tsu main` refuses it.
- For what is released, [`tsu functions`](#a-faster-program-for-what-is-released) makes a faster program of the same text.
- `tsu help` shows the types of all operations, functions and parts, `tsu help send` that of one. The statement `?` shows what there is at this place.

## Types

Operations, functions and parts all have the same kind of type: what they need, and what they give at each outcome.

    receive (conn : connection, most : nat) -> got (conn : connection, data : bytes) | eof (conn : connection) | again .. | err ..

At a line there are things with names. `receive` takes the thing named `conn`. `receive conn=back data=piece most=100` takes `back`, gives it back as `back`, and calls the data `piece`. A value may be written directly: `after seconds=2`, `openFile path="index.html"`. Whatever an operation does not name stays as it is. What a call does not name is taken by the name in its type.

- **Values** (`nat text bytes path ownFile place outside time address reason texts entries trust identity`, and own Lean types) may be used often, or dropped.
- **Resources** (`socket bound listener connecting connection receiving unsent securing secure unsentSecure greeting served unsentServed file data input output unsentOutput signals child udp terminal screen notices handle`) are open. Each must be handed on until `close it=NAME`. Two cannot be closed: a `child` ends with `childEnded`, and a `screen` becomes a `terminal` again with `rawOff`. These are what Linux knows. Each `err` says `why`, a `reason`; `reasonText` makes a text of it. A connection that failed is only a `handle` after that: it can be closed, and nothing else, since Linux tells an error once, and after that it looks like a normal end. If Linux does not take all that `send` offers, the connection is `unsent`, and the rest is in it. Wait until it is writable, and go on with `sendRest`. Nothing else can be sent before that. It can `receive` meanwhile, and `waitEither` waits until there is something to do of either kind. `net.sendAll` does the sending and takes nothing meanwhile; `net.receiveWhileSending` does both. Take that if the other side also sends much: two that only send wait for each other forever. After `endSending` a connection is `receiving`: it can only `receive`. A library can make **states** of them, such as `http.owing`, a connection with a request that has no answer yet. Only the parts of that library can open such a state. All others can only hand it on, and cannot close it, so they have to use a part that takes it. Where two ways meet, the same resources must be open on both.

A `secure` connection is one whose other side has shown a certificate for the name that you asked for, from somebody in your `trust`. Only `handshake` gives one, and there is no way to leave the check out. Nothing goes over it in the clear. Its end is `eof` if the other side has said that this was all, and `cut` if not: then somebody may have cut it off, and what came may not be all. OpenSSL does the secrets and the check of the certificate, and is believed; it touches nothing that is open. It is that of the computer (`libssl.so.4` or `libssl.so.3`), so a flaw in it is mended by an update of the system and a new start of the program; `tls.library` says which it is. For a computer without one, `public import Tsunagi.TlsInside` uses the one that Lean puts into every program, and then every flaw needs a new program. Whether a certificate was taken back is not asked.

A server is on the other end: it shows a certificate, its `identity`, and anybody can call. So what it gets is not `secure` but `served`: nobody else can read or change it, but we do not know who it is.

In Lean, `nat` is `Nat`, `text` `String`, `bytes` `ByteArray`, `path` `{ b : ByteArray // Tsunagi.Core.safe b.data.toList }`, `ownFile` a `String` with a proof, `place` is `Place` (`bytes`, `text`, `child name`; `Place.of outside bytes` makes one), `outside` is `Outside`, `time` a structure with `ms : Nat`, `address` is `Address` (`ip`, `port`, `text`; `Address.read "[::1]:80"` makes one; an `ip` is `.four n` or `.six high low zone`), `texts` `List String` (a type in `tsu` is one word: for others of your own write `abbrev Marks := List Nat` first), `entries` `List Tsunagi.Linux.Entry` (`name : ByteArray` and `kind`, which is `.file .directory .link .other`), and `reason` is `Tsunagi.Linux.Reason` (`.reset .refused .silent .unreachable .inUse .denied .scarce .timeout .impossible`, `.other n`). A `time` counts from the start of the computer and never jumps; `after seconds=0` is now.

## A part, and `main`

    /-- Sends all of `data`; fails if the other side takes nothing for `seconds`. -/
    tsu part sendAll (conn : connection, data : bytes, seconds : nat) -> done (conn : connection) | failed (conn : handle)
      send
        | done => return done
        | err => return failed
        | part =>
          repeat
            after
            waitWrite
              | timeout | err => return failed
            sendRest
              | done => return done
              | err => return failed
              | part => continue

- One operation to a line, or some with `;` between them. The lines below with `|` say what happens at its outcomes, on the same line or in a deeper block. Outcomes that do the same share one, `| missing | err => return failed`, and stand on one line. The one outcome without a `|` goes on with the next line: so to do nothing at `no`, leave it out. A block that does not leave goes on there too.
- `return done` leaves the part, and hands over the things that `done` names in its type. `repeat` begins again at its end; `break` and `continue` work as usual.
- `tsu main` has no type, but it can ask for the right to touch files anywhere: `tsu main (outside : outside)`. A task ends with `finish`, the program with `exit status=1`.
- Tasks wait for each other with cells and inboxes, see `Actors` and "Functions, cells, libraries": `updateWhen` waits until a cell is as the task needs it, and `.orRead` until then or until something comes over a connection. Do not lend a connection to other tasks so that they can send on it: let each task send to its own client. `programs/Chat/Main.lean` is an example.
- A server lets one connection in after the other with `door.next`, and spawns a part for each:

      tsu part guest (conn : connection, seat : door.seat) -> ok
        app.client
        door.leave
        return ok
      ...
      repeat
        door.next most=100
          | over => door.rest
          | failed => exit status=1
        guest.spawn

  At most 100 are here at a time. Whoever comes in has a `seat`, which has to be given back with `door.leave` on every way, or the program does not build. After `door.stop` nobody new comes in, the port is closed, and `door.next` says `over`. `http.drain` and `grpc.drain` say `door.stop` and wait for those who are here. `door.rest` waits until another task ends the program; where nobody says `door.stop`, `over` can end it like `failed`. There is one door for the whole program, and `door.count` says how many are here. The clients go on in whichever thread has time, several at once: see `Actors`, and "Between two of them somebody else can come in" below.
- `watcher.spawn` begins the part `watcher` as a task of its own, and goes on at once: see `Actors` below. What the part needs is written as for a call, and what is open in that goes with it. `sleepUntil` only waits.
- **The program is over when `main` is**, with status 0, whatever all other tasks do then: what is spawned, such as the clients of a server, and what another thread does and nobody waits for. So if one of them is what the program is there for, let `main` wait for it.
- A wait ends with `ready` if there is something, even when its time is over. So a stream that never pauses never leads to `timeout`. If the whole must end in time, ask `isOver` too.
- Other parts call it by its name: `sendAll data=piece seconds=10`. Parts cannot call themselves.
- A part that goes on for ever, or ends the task or the program, says `-> never`: `tsu part keep -> never`. Then nothing comes after a call of it, as with `finish` and `exit`, and nothing may be open there. Only `main` and other such parts can call it, since the caller of any other part may hold something open.
- `--` begins a comment. `/-- .. -/` before a part or a function says what it does.

## Other threads

    /-- Takes long. -/
    tsu function shrink (data : bytes) -> ok (data : bytes) apart := ok (compress data)
    tsu part store (name : ownFile, data : bytes) -> done | failed apart
      saveToDisk
        | err => return failed
      return done

`main` runs in the first thread, and so do all who use what only that one has, see `Actors`. What takes long there holds up the others in it: a calculation, a disk, a program that reads slowly what we `write`. With `apart` after the outcomes, another thread does it. It is called like any other, `shrink` or `store name=".data"`, and the task waits for the outcome while other tasks go on.

- Four threads are started with the program, if anything in it is `apart` or spawned and can go there, and used again and again. `tsu threads 8` says another number. If all are busy, the next ones wait in their order.
- What is open can go to another thread and come back, `tsu part talk (conn : connection) -> ok (conn : connection) | gone apart`. While it is there, nobody here has it. It goes as it is, also in the middle: what one thread has begun to send as `unsent`, another can send to its end.
- These can go: connections of all kinds, also with TLS, `file data input output unsentOutput child udp notices`, and the states that libraries make of them. So can `socket bound listener`. These cannot: `signals terminal screen`, and `handle`, since nobody there would know what it is. So a part that fails closes the connection itself and gives only `why`.
- A part there can also open files, connections and programs of its own, and wait for them. While it waits it has no thread, and whichever has time goes on with it. So it cannot wait with a `handle` open, since nobody would know there what it is: close it first, or the program does not build. `write` and a slow disk still keep the whole thread. So do the waiting for clients here, and give away only what takes long. `tlsServer.agreeApart` in `Tsunagi/Tls.lean` is an example: one step of the agreement at a time goes to another thread.
- A part there can use cells, see "Functions, cells, libraries". A `function` that is `apart` itself cannot, as nobody else could use them while it calculates: give it what it needs, and put what comes back in with a `tsu update`. In between others may have changed the cell.
- To go on at once, begin a part with `spawn`, and let it send what it has found to an inbox:

      tsu queue results of bytes most 2
      tsu part shrinking (data : bytes, to : results.to) -> done
        shrink
        results.send
          | ok | full | gone => return done
      ...
      results.open
      shrinking.spawn
      ...
      results.receive
      results.close

  See `Actors`. Several of them go on at the same time, each in a thread that has time. Who does not need the outcome any more closes the inbox, and who never needs it does not ask for it: the work is done all the same, as long as the program runs.
- `exit`, signals, the terminal, `confine`, `harden` and the limits are for the first thread alone.
- What is `apart` inside of something that is `apart` is an ordinary call: it is in another thread already.
- Nothing stops what another thread does. A `steps` limits a function there too, and a part has its `after`.
- To hand something over and get the answer takes about a hundredth of a millisecond, so it is not worth it for what is short.

## Actors

An actor is a task with an inbox. Others send it values, and it takes them out one after the other. What it knows, such as `total` here, is its own, so nothing is shared and there is nothing to lock.

    tsu queue answers of nat most 10
    /-- What a counter can be told: add something, or say to this address how much there is. -/
    inductive Ask where | add (n : Nat) | total (to : To)
    tsu queue asks of Ask most 1000
    tsu function read (data : Ask) -> add (n : nat) | total (to : answers.to) := match data with
      | .add n => add n
      | .total to => total to
    tsu function plus (total : nat, n : nat) -> ok (total : nat) := ok (total + n)
    tsu function told (n : nat) -> ok (text : text) := ok s!"{n}\n"
    tsu function adds -> ok (data : Ask) := ok (.add 3)
    tsu function asksTotal (reply : answers.to) -> ok (data : Ask) := ok (.total reply)

    /-- An actor: it alone knows the total. -/
    tsu part counter (inbox : asks.inbox, total : nat) -> never
      repeat
        asks.receive
        read
          | add => plus
          | total => answers.send data=total
            | ok | full | gone =>

    tsu main
      asks.open
      counter.spawn total=0
      adds
      asks.send
        | full | gone => exit status=1
      answers.open to=reply
      asksTotal
      asks.send
        | full | gone => answers.close; exit status=1
      answers.receive data=n
      answers.close
      told
      print
      exit status=0

- `tsu queue asks of Ask most 1000` declares a kind of inbox: what is sent, and for how much of it there is room. `asks.open` makes one. It gives `inbox`, for who receives, and `to`, the address, for who sends. Each actor has its own.
- `asks.inbox` is something open, like a connection: one task has it, and on every way it is handed on or closed with `asks.close`. `asks.to` is a plain value. It can be copied, lie in a cell and be sent itself, so that somebody can answer. In a Lean type its name is `To`. Do not make one up: if something of another kind comes into an inbox, the program ends with an error.
- `asks.send` never waits, and all three outcomes must be handled: `ok`, `full` if there is no room, and `gone` if the inbox was closed. `ok` says that it lies there, not that somebody has read it. What one task sends to one inbox arrives in that order.
- `asks.receive` gives `data`. If there is nothing, the task sleeps and its thread does other work. It waits without a limit. `asks.receiveBy deadline=end` has the outcomes `got` and `late`.
- **What is open can be sent too**: `tsu queue clients of connection most 100`. Then it is called `it` and not `data`. Who has sent it does not have it any more after `ok`, and has it back after `full` and `gone`, where it must be closed or used. Who receives it must do something with it, as with everything open. What still lies in an inbox when it is closed is closed with it. These can be sent: connections of all kinds, also with TLS, `socket bound listener file data input output udp notices`, and the states that libraries make of them. These cannot: `child` and an inbox, since they cannot be closed just like that, and what cannot go to another thread. To send a value with it, make a state of both.
- So something that is to be used again, such as a connection, can be kept by a task of its own, which waits until somebody asks for it and then sends it there. `programs/Front/Lines.lean` and the pool of `tsunagi-postgres` do that.
- `counter.spawn` begins a part as a task of its own. Any part will do but `main`. What it has to say at its end is thrown away, so it must not be able to give back anything open. `-> never` is the usual kind.
- **Which thread does it is not yours to choose**, and changes: whoever has waited, for a letter, a connection, a time or a cell, goes on in whichever thread has time. So a thousand that wait need no thread, and none of them is late because one thread calculates. A task changes only where it waits, never within a calculation. So with four threads, four long calculations hold up the others. Nobody can wait with a `handle` open, as what it is would not be known in the next thread: that is an error when the program is built. Only who needs the first thread stays there, see the next point.
- Some things only the first thread has: signals, the terminal, `exit`, and what concerns the whole process, such as `confine`. A part that uses one of them, however deep, stays in the first thread when it is spawned, with `main`. That is found out when the program is built, and `tsu help counter.spawn` says where the part goes on, and why. Tasks of the first thread share it: there a long calculation holds up all others.
- **Another task may come in between any two uses of a cell**, if they are in different threads. So look at a cell and change it in one `tsu update`, and not in two steps.
- An actor can use cells, `metrics` and the log.
- An inbox is for work and for news, and a cell for what is so now. If all want to know the same number, put it into a cell, and do not ask an actor for it. Who has to wait until it is as they need it takes `tsu updateWhen`.
- **Actors do not keep the program alive**, as no spawned task does, whatever still lies in an inbox. To wait for an actor, let it send you an answer.
- Two actors that wait for each other wait for ever, and nothing tells you. Where that could be, use `receiveBy`. If one does not get on, its inbox runs `full`: decide there what is to happen.

## Logging

`public import Tsunagi.Log`. One declaration makes one kind of line, and a part that adds it:

    namespace shop.order
    tsu log accepted info "order accepted" (id : nat, user : text)
    end shop.order

    tsu logged main
      ...
      shop.order.accepted
      ...
      log.exit status=0

    2026-12-27T14:43:12.123Z info  shop.order.accepted order accepted id=43 user="ann"
    {"time":"2026-12-27T14:43:12.123Z","level":"info","name":"shop.order.accepted","message":"order accepted","id":43,"user":"ann"}

- The part takes its values as any other does, `shop.order.accepted id=n`. One that is missing or has another type is an error at that line. The name in the line is that of the namespace and its own, also in a copy that `tsu use` has made. The levels are `trace debug info warn error`.
- A value can be a `nat`, a `text`, an `address`, a `reason`, `Int`, `Bool`, `Decimal`, a `json.Value`, and a list or an `Option` of these. For a type of your own say how it looks: `instance : log.Shown Order := ⟨fun o => o.number⟩`. There is none for `bytes`. Do not log what is secret: nobody notices.
- Lines go to the standard output, in the order in which they were logged. So a program whose output is for others to read should not log. To log never waits. `tsu logged main` is `tsu main` with two things before it: `log.load`, and `log.keep.spawn`, a task that writes the lines, so a slow reader holds up nobody. If there is a mistake in the settings, it logs that and ends with the status 2. In a plain `tsu main` you can do both yourself. Without `keep` all lines wait for `log.exit`.
- End the program with `log.exit`, which writes what still waits, but does not wait longer than five seconds for `keep`. `log.exitWithin status=0 seconds=20` has another time. Nothing comes after either of them, as with `exit`. What waits is lost with a plain `exit`. So a program with a log does not end with `finish`.
- If more waits than `most` bytes, new lines are thrown away until the next piece is written. Then a line `log.lost` stands at that place and says how many there were. After an error while writing, `log.unsure` says how many may be missing.
- What many lines have in common is said once, in a `log.Fields`. A line that takes one shows each value in it as one of its own:

      tsu function ofClient (client : address) -> ok (context : log.Fields) := ok (({} : log.Fields).and "client" client)
      tsu log arrived info "somebody is here" (context : log.Fields, seats : nat)

  `f.and "name" value` adds one, `f.also fun _ => [("name", log.shown value)]` several. With `also`, nothing is calculated before the first line is written, and then only once. So what takes long costs nothing if the level is off. If a name is there twice, the later one counts, and that of the line itself before all others. For a type of your own with several values, make an instance of `log.Spread`. `http.Request` has one, see `http/README.md`.
- To log how long something took, say `now` before it, and `elapsed` after it, which gives `milliseconds`.
- **A library never writes by itself, neither to stderr nor to stdout.** It gives back what happened, or logs it like a program, as `tlsFiles.renewed` does; `level tlsFiles = off` silences that. If the program has no log, which means neither `load` nor `keep`, such lines are thrown away.
- What is `apart` can log too, and so can actors. Lines of one task are in its order. Those of several threads stand as they came, so the time can go back a little from one line to the next. `log.exit` belongs to the first thread, as `exit` does. All threads share what waits to be written, with one lock: while a line is made, no other thread can use a shared cell.
- Whatever stands in a value, a line stays one line, and has nothing in it that a terminal obeys. This is proved (`log.Event.line_one`).

The settings are in `.log.conf`, in the directory where the program runs. Without this file it is as if there were `format = text`, `most = 8000000` and `level = info`:

    # text or json
    format = json
    # how many bytes may wait
    most = 8000000
    level = info
    # for this name and all below it; the longest one counts
    level shop.order = debug

`log.load` takes them, and is `bad` with the line of the mistake if there is one. `log.keep` looks every ten seconds whether the file has changed. If there is a mistake in it then, it logs that and all stays as it was. `log.setLevels levels="info, shop.order=debug"` changes the levels from the program, until the file changes again.

## Numbers for Prometheus

`public import Tsunagi.Metrics`. It is newer than `v0.4.0`, so take `rev = "main"` until there is a tag with it. One declaration makes one kind of number, and the parts that change it:

    namespace shop
    tsu counter ordersTaken "orders that were taken" (size : text)
    tsu gauge waiting "orders that nobody has looked at yet"
    tsu histogram packing "how long it took to pack an order"
    end shop

      shop.ordersTaken size="small"
      shop.waiting value=n
      now
      ...
      elapsed
      shop.packing

| | Parts | For Prometheus |
|---|---|---|
| `tsu counter` | `ordersTaken` counts one more, `ordersTaken.add amount=5` several | `shop_orders_taken_total` |
| `tsu gauge` | `waiting value=7` says what it is now, `waiting.up` and `waiting.down` change it by one | `shop_waiting` |
| `tsu histogram` | `packing milliseconds=30`: how long something took, as `elapsed` gives it | `shop_packing_seconds` |

- `metrics.page` gives all of them as `text`, in the text format of Prometheus. **Mostly nobody calls it, since `httpMetrics.keep` in `tsunagi-http` answers with it**: see `http/README.md`, also for a page of charts in Grafana.
- On it is also what Linux says of the program, under the names that programs in other languages use: `process_cpu_seconds_total`, `process_resident_memory_bytes`, `process_virtual_memory_bytes`, `process_open_fds` and `process_start_time_seconds`. `tsunagi_connections` is how many connections `door` has let in. It works after `confine` and `harden` too.
- What stands in the brackets are labels: `text`, `nat`, `Int` or `Bool`. **Each different value is one more number that is kept, here and in Prometheus.** So take words of your own of which there are few, and never what somebody writes, a path or the number of a user. After 1000 of them for one name no new ones are taken, so that nobody can fill the memory (`Family.change_fits`), and `tsunagi_metrics_lost_total` says how often something was not counted. `metrics.limitLabels most=5000` allows more.
- A counter is there from the first time that it is used. Prometheus does not see that first step, so say `shop.ordersTaken.add size="small" amount=0` at the beginning.
- The buckets go from 1 millisecond to 10 seconds. `below 10, 100, 1000` at the end of the declaration has others, in milliseconds. `elapsed` gives whole milliseconds, so what takes less than one counts as 0 in the sum.
- The numbers are whole. For something else take a smaller unit, and say so in the name: `priceInCents`.
- Whatever stands in a label, it is read as the same again and cannot begin a line of its own (`readLabel_labelChars`).
- What is `apart` can count too, and so can actors. A copy that `tsu use` has made counts under the same name.

## Settings

`public import Tsunagi.Config`. The settings of a program are a `structure`, and one declaration makes what reads them:

    structure Database where
      /-- Who we are there. -/
      user : String
      password : Secret
      most : Nat := 10
    structure Config where
      port : Port := 8080
      timeout : Duration := .seconds 10
      database : Database
    tsu config settings of Config file ".shop.conf" environment "SHOP"

    tsu logged main
      settings.load
        | bad => log.cannotStart; log.exit status=2
      ...

    # .shop.conf, in the directory where the program runs
    port = 80
    timeout = 1500ms
    database.user = app

- A setting is taken from the environment, here `SHOP_PORT` or `SHOP_DATABASE_USER`, then from the file, then it is what the `structure` says. If that says nothing, it is needed. `mostAnswers` is `SHOP_MOST_ANSWERS`. No file is no mistake if nothing is missing then.
- `load` gives `config : Config`, or `bad` with `why`. That has all mistakes, each with its line or its name in the environment, and `;` between them: names that no setting has, or that are there twice, and values that are missing, empty or do not fit.
- A value goes to the end of its line, without quotes, so a `#` in it is part of it. A comment is a line of its own.
- A setting can be a `String`, `Nat`, `Int`, `Bool`, `Decimal`, `Address`, or one of these: `Port` (1 to 65535, `port.number`), `Duration` (`500ms 10s 5m 2h 1d`, always with the unit; `milliseconds`, and `wholeSeconds` for `after`), `Size` (`100B 64kB 16MB 2GB`, or `KiB MiB GiB`; `bytes`), and `Secret`. Also a `List` with `,` between the values, an `Option`, and another `structure`.
- For a type with a few values: `instance : config.Setting Mode := config.oneOf [("fast", .fast), ("safe", .safe)]`. For others make a `config.Setting` with `read` and `write`. What `read` says of a mistake can be seen in the log.
- **A `Secret` cannot be logged or put into a text**: that is an error when the program is built. `password.reveal` is the text in it, and what you do with that nobody checks.
- `check wrong` at the end of the declaration asks `wrong : Config → List String` what is wrong with all of it together. It is asked only if all else is right.
- `settings.sample` gives a `text` to begin a file with: all settings, with what stands above them in the `structure`. What is needed has no value yet, and all else is a comment.
- `settings.loadFrom` does the same with the `place` of a file anywhere, such as `/etc/shop.conf`. That one must be there.
- Say `load` before `confine`. The settings are read once: for new ones, start the program again.

For PostgreSQL there is `postgresSettings.Config`, and over TLS `postgresTlsSettings.Config`, see `postgres/README.md`. `programs/Calendar/Postgres.lean` has all of this.

## Jobs at their times

`public import Tsunagi.Schedule`. One declaration makes a job, with what is to be done below it:

    /-- Removes what nobody needs any more. -/
    tsu schedule nightly at "0 3 * * * +09:00"
      shop.tidyUp
        | failed => shop.notTidy

    tsu logged main
      nightly.keep.spawn
      ...

- A plan has the five fields of `cron`: minute, hour, day of the month, month and day of the week. A field is `*`, `5`, `1-5`, `*/15`, `10-50/20`, or several of these with `,` between them. Months and days of the week have names too, `mon-fri`. `L` is the last day of the month. If both kinds of days are given, one of them is enough. `every 10s` (or `m`, `h`, `d`) counts from midnight on 1 January 1970, so `every 15m` is at 0, 15, 30 and 45 past, and not 15 minutes after the start.
- **From Quartz**: there is no field for seconds, `*` stands in place of `?`, and 1 is Monday and not Sunday. 0 and 7 are Sunday.
- The times are in UTC, or in what stands at the end, such as `+09:00`. There are no zones with summer time.
- A mistake in the text, also a day that never comes, is an error at its line. For a plan from the settings take a `schedule.Plan`, and hand the settings on. What stands in the brackets the block can use as well:

      structure Config where
        nightly : schedule.Plan := plan! "0 3 * * *"
      tsu schedule nightly (config : Config) at config.nightly
        ...

- The block is the inside of a part, and goes on after its last line by itself. `return ok` ends it before that. It has to handle what goes wrong, as everywhere. What takes long there and is `apart` holds up nobody else.
- `nightly.keep` never ends, so it needs a task of its own. This task does the job too, so a job never runs twice at once, and no job waits for another one. If a time comes while the job is still being done, or while the computer sleeps, it is done as soon as that is over, but only once, however many times have passed.
- `nightly.runNow` has `keep` do it at once, for example when somebody presses a button. If it is being done, it is done once more after that. The other times stay as they are. Without `keep` nothing happens. `nightly.work` is the block as a part, for the task that calls it.
- `schedule.drain seconds=8` lets no job begin any more, and waits for those that have begun. `late` says how many `jobs` are not over. Say it before `log.exit`, as `http.drain`.
- In the log are `schedule.planned` at the beginning, with the next time, and `schedule.done` after each run, with how long it took and how many milliseconds `late` it began. For jobs that come often, `level schedule = warn` silences them.
- If somebody sets the clock, a job notices it within 30 seconds. If the clock goes back by up to a minute, nothing is done twice. If it goes back further, the times that come again count again.
- Nothing is kept: what was to be done while the program did not run is not done later. `schedule.Plan.next` in Lean says which moment comes next. It is proved that it fits and that none was left out (`Cron.next_fits`).

## What Linux can do here

`tsu help NAME` shows the type, and `Tsunagi/Check/Graph.lean` says more of each. There are three kinds of names for files:

- `path`: below the directory where the program runs, and no part of it begins with a dot. So whatever a client asks for, it gets nothing else. Links that lead out are not followed. `pathOf` makes one of a text, and `openFile path="index.html"` is one.
- `ownFile`: a file of the program itself, `.data`. Nobody else can read it.
- `place`: any file anywhere, as in other languages. `placeOf text="/etc/hosts"` makes one, but only for who has `outside`, and only `main` can get that. Hand it, or a `place`, to the parts that need it. A program whose `main` does not say `(outside : outside)` touches no file outside (but `dns` reads `/etc/resolv.conf` and `/etc/hosts`), starts no program, and asks no other server of this computer; what it does over the network is another matter. Links are followed. Who has the `place` of a directory can also reach what is in it: `placeIn within=directory name="x"` makes a `path` (up to `v0.4.0` it was `path=directory`, which gave the new place the name `directory` too), in Lean `directory.child name`.

An `address` is of either kind, `address text="1.2.3.4:80"` or `"[2001:db8::1]:80"`, and `addressText` shows it. `net.listenOn port=80` is for this computer only, over IPv4. `net.listenForAll port=80` is for everybody, over both kinds. For all else there is `net.listenAt`: `[::1]:80` is this computer over IPv6. `net.listenShared` is the same, but other programs of the same user can call it for the same address, and Linux gives each new connection to one of them. `../http/README.md` says what that is good for. Whoever comes over IPv4 has an IPv4 address in `peerAddress`, however you listen.

The same operations take a `path` or a `place`; `loadFile`, `saveFile`, `saveToDisk`, `openData` and `connectLocal` take an `ownFile` (`name=`) or a `place` (`path=`). `start` needs a `place`, since another program can do all that you can; `findProgram name="sort"` looks for one in `PATH`, but not in directories there that do not begin with `/`, and it needs `outside` too. If two forms of an operation fit what is there, such as `write` with a `text` and a `data`, say which: `write data=data`. When a file at a `place` is replaced, who may read it stays as it was, and a link is refused. As root the new file belongs to root.

| For | Operations | Example in `programs/` |
|---|---|---|
| TCP | `bindTo`, `bindShared` or `socket reuse bind bindAll`, then `listen accept connect connected receive send sendRest endSending`, `noDelay keepAlive peerAddress` (the last one also over TLS). Better take `net` | `Site/`, `Proxy/` |
| TLS, for who connects | `public import Tsunagi.Tls`. `tls.connectTo` gives a `secure` connection, `tls.sendAll receiveSome close` go on with it. `revocation.check` in `tsunagi-http` asks whether the certificate was called back. The operations below are `trustIn secure handshake send sendRest receive endSecure revocationPlaces checkRevocation`. `tls.agreeOn protocols=protocols` also agrees on what is spoken over it (ALPN), such as `h2`, by way of `offer agreed`; `tlsServer.agreeOn` does the same for a server | `Fetch/` |
| TLS, for servers | `public import Tsunagi.Tls`. `identityIn` makes an `identity` of two files. In the part that `door.next` lets in, `tlsServer.agree` makes a `served` connection, and `tlsServer` goes on with it. In `TsunagiHttp.Https`, `https` has all that `http` has. To change the certificate while the server runs, hand it to `tlsServer.setIdentity`, and take `tlsServer.currentIdentity` before each `agree`. `public import Tsunagi.TlsFiles` does both with files: `tlsFiles.load` takes `.certificate.pem` and `.key.pem` from the directory where the program runs, and `tlsFiles.renew`, in a task of its own, looks every ten seconds whether they have changed. What has become of that is in the log, as `tlsFiles.renewed` or `tlsFiles.notRenewed`. With `agreeApart` in place of `agree` other threads make the signatures; that is worth it with an RSA key. With `joinIdentities` a server has several, and shows the one for the name that the client wants. The operations below are `identityIn joinIdentities secureAs handshake send sendRest receive endSending endSecure` | `Memo/App.lean` |
| gzip | `public import Tsunagi.Gzip`. `gzip.pack data=text` packs all at once, and `gzip.begin piece finish` piece by piece. Written in Lean, about 16 MB a second, and the other tasks wait meanwhile. `gzip.unpack most=1000000` unpacks what is there as a whole, and stops at `most` bytes. `packApart pieceApart unpackApart` do the same in another thread, and only the task that asks waits | `tests/pack.py` |
| names of computers | `dns.server`, `dns.connectTo dns.lookUpAll`, and `dns.lookUp` (IPv4) and `dns.lookUpSix` (IPv6) alone | `Names/`, `Fetch/` |
| the same inside of this computer | `listenLocal connectLocal peerUser removeOwnFile` | `Status/` |
| UDP | `udpAt` or `openUdp bindUdp bindUdpAll`, then `sendTo receiveFrom` | `Names/` |
| files as a whole | `openFile fileSize readFile loadFile saveFile saveToDisk` | `Files/`, `Memo/File.lean` |
| files anywhere | `placeOf placeIn placeText` | `Mirror/`, `Sizes/` |
| a file at any place | `openData lock dataSize readAt writeAt resize setMode dataToDisk` | `Store/` |
| directories | `listDirectory fileInfo makeDirectory removeFile removeDirectory moveFile moveOver diskSpace`, `watchDirectory nextNotices` | `Sizes/`, `Watch/` |
| other programs, to the end | `public import Tsunagi.Command`. `command.run` gives `status output errors`, with limits for the time and the size. `command.keep` says which variables of the environment it gets | see below |
| other programs | `findProgram start startWith childEnded stopChild killChild`. What we send to `toChild` it reads, and what it writes comes from `fromChild`. With `start` its errors go where ours go, and it gets our whole environment, with all passwords in it. `startWith` gives the errors as `fromErrors`, and it gets only `variables` | `Limited/`, `Watch/` |
| whoever started us | `arguments environment openInput write print exit` | `Limited/`, `Sizes/` |
| Ctrl-C and SIGTERM | `openSignals nextSignal` | `Store/` |
| the terminal | `openTerminal windowSize rawOn rawOff receive` | `Meter/` |
| to be careful | `confine harden limitMemory limitOpen limitProcesses limitFileSize limitProcessor nameProcess` | `Status/` |
| the rest | `random clock clockMilliseconds moment after afterMilliseconds now elapsed isOver sleepUntil systemInfo usage usageNow` | `Names/`, `Meter/` |

`waitRead` works for all that something can come from, also for a `child`: it is readable when it has ended.

`dns` finds names as other programs do: first in `/etc/hosts`, then from the servers in `/etc/resolv.conf`, with its `search`, `ndots`, `timeout` and `attempts`, and over TCP if the answer is long. So short names work in Kubernetes. It does not call libc, which would open things that Tsunagi does not know of, and hold up all tasks.

To run a program and take what it writes:

    tsu function wanted -> ok (names : texts, arguments : texts, input : bytes) := ok ["PATH", "HOME"] ["-l"] .empty

      findProgram name="ls"
        | missing => ...
      wanted
      command.keep
      command.run most=1000000 seconds=10
        | missing => ...
        | late | tooMuch => ...
        | failed => ...

After it there are `status`, `output` and `errors`. That it ended does not say that all went well: look at `status`, which is 0 then. It is `apart`, so other tasks go on. To wait for a program keeps no thread busy: five can run at once with four threads.

## Calculations: `Tsunagi.Data`

`public import Tsunagi.Data`, or only one of its files, such as `Tsunagi.Data.Json`. They are plain Lean for the inside of a `tsu function`, and ask Linux for nothing.

| In Lean | is |
|---|---|
| `json.Value` | a value: `.object [("name", "Ann"), ("age", 7)]`. `j.line` writes it, `json.read text` and `json.readBytes bytes` read it. More is in `http/README.md` |
| `Decimal` | a number with a point, exact, for money and the like: `12.50`. See below |
| `sha256.hash bytes`, `sha256.mac key bytes`, `sha256.stretch password salt rounds` | SHA-256, HMAC and PBKDF2, 32 bytes each |
| `base64.encode bytes`, `base64.decode text` | with `+`, `/` and `=`. What is not just as `encode` writes it is `none` |
| `hex.encode bytes`, `hex.decode bytes`, `hex.text bytes` | small letters. `decode` takes no large ones; `hex.value` reads one digit of either kind |
| `digits.padded 2 n`, `digits.read 2 text` | a number with at least, or with just, so many digits |
| `big.number4 n`, `big.number4At bytes i` | a number of four bytes, the largest first, and such a one read again; `number2` is the same with two |
| `proto.fold`, `proto.string.put 1 "Ann" bytes` and others | Protocol Buffers. Better let `protoc` make what reads and writes a message: `grpc/README.md` |
| `schedule.Plan.read text`, `plan.next milliseconds` | when something is to be done again, `0 3 * * *`, and the next moment after this one |
| `date.utc seconds`, `date.text year month day` | the `Std.Time.PlainDateTime` in UTC of the seconds since 1970, and `2026-12-27` |

### Types of your own in JSON: `tsu json`

`public import Tsunagi.Json`. One line for each type makes what writes it, what reads it, and its type for TypeScript, so they cannot differ:

    inductive Side | buy | sell
    tsu json Side with buy as "BUY", sell as "SELL"
    structure Order where
      id : Nat
      side : Side
      price : Decimal
      note : Option String
    tsu json Order with id as "orderId"

    order.json              -- a json.Value: {"orderId":7,"side":"BUY","price":"12.50","note":null}
    Order.read value        -- .ok order, or .error with all that is wrong: ["side must be one of \"BUY\", \"SELL\"", "price is missing"]
    Order.typescript        -- .ok with the text of a file: export type Side = "BUY" | "SELL"; export type Order = { orderId: number; .. };

- It is for a `structure`, also one that `extends` others, and for an `inductive` whose values are only words. In them can be `String`, `Nat`, `Int`, `Bool`, `Decimal`, any `json.Value` (`unknown` in TypeScript), `List` and `Option` of these, and types that have a `tsu json` above.
- That what was written is read as the same again is proved for each type, `json.Same Order`: `example (o : Order) : Order.read o.json = .ok o := json.Same.read_write [] o`.
- What is wrong is said with its place, such as `items[2].price`, but not what came there. Of a long list only about the first 20 mistakes are said.
- **A `Decimal` is written as a text**, since a browser would make a number of it that is only near. A number is read as well, and an exponent too. Browsers know a `Nat` or an `Int` only up to 9007199254740991, so take a `String` for what can be larger.
- `none` is written as `null`. When it is read, it may be missing as well. All else must be there: what the `structure` says with `:=` does not count.
- **Names that the type does not have are left out without a word**, so that an old page and a new server get along. So a wrong name for something that is an `Option` is not noticed.
- `tsu json Order as "AdminOrder"` gives the type another name in TypeScript. `json.typescript [json.Shape.ty Order, json.Shape.ty Bill]` makes one file of several types, each once. It is an `.error` if two different ones have the same name there.
- If the type has something called `json`, `read` or `typescript` already, that stays what it is, and there are still `json.Shape.write` and `json.Shape.read []`.
- For other types make a `json.Shape` yourself, with `ty`, `write` and `read`. Without a `json.Same` for it, nothing is proved of the types that have it inside.

### `Decimal`

    def total (prices : List Decimal) : Decimal := (prices.sum * 1.10).round 2
    total [12.50, 3, 0.05]    -- 17.11

`+`, `-`, `*`, `max`, `abs` and `sum` lose nothing, and it is proved that they, `<`, `≤` and `==` do the same as with fractions (`Decimal.add_rat` and so on). Whole numbers of Lean become one by themselves.

- It keeps its digits: `12.50` is `⟨1250, 2⟩` and is written as `12.50`. `12.5 == 12.50` is true, but they are not the same value, so compare with `==` and not with `=`. `a.short` drops the zeros at the end.
- Only two things round. `a.round 2` leaves just 2 digits behind the point. `a.div b 2` divides, and is `none` if `b` is 0; there is no `/`, since `1 / 3` has no end. Both round from the middle away from zero, as PostgreSQL does. For another way say so, `a.round 2 .halfEven`: there are `.halfUp .halfEven .down .up .floor .ceiling`.
- A sum that was divided and rounded need not fit any more: a third of `10.00` is `3.33`, three times. Give one of them what is left, `10.00 - 3.33 - 3.33`.
- `Decimal.read "12.50"` reads a text, and is `none` for all but digits with perhaps a `-` and a point. `Decimal.readAny` also takes an exponent of at most 1000, as Java writes it: `1.5E+10` is `15000000000`. `a.text` writes it, and what it writes is read as the same (`Decimal.read_text`). `a.whole` is the `Int`, if it is one.
- In JSON it is a number: `.object [("price", price)]`. `j.asDecimal` reads any number exactly. Browsers calculate with numbers that are only near, so if it must be exact there too, send `price.text`.

## A faster program, for what is released

**For now this does not work for programs that use `door`, `http`, `grpc`, `rabbitmq` or `redis`**, as in the example below: it does not know `orRead` yet, see `LIMITS.md`.

`tsu main` makes a program that goes through its graph node by node. `tsu functions` makes plain functions of the same program, which C compiles, and proves each time that both do the same. With programs over `http` that gave 15 to 19% more answers a second, for about 4 MB more memory ([numbers](../README.md#is-it-fast-enough)). The price is the time to build it, so use `tsu main` while you write, and this for what you release. What you have tried with the one holds for the other, but for the memory that some loops need ([limits](../LIMITS.md)). It is newer than `v0.4.0`, so take `rev = "main"` until there is a tag with it.

The program stands in a file without a `main` of its own, and two short files say which way it is made:

```lean
-- App.lean: all as before, with one line more
tsu without main
tsu main
  ..
```
```lean
-- Main.lean: for every day
module
public import App
tsu graph
```
```lean
-- Released.lean: this makes `main` itself
module
public import App
public import Once
public import Tsunagi.Run.Once
import Tsunagi.Functions
tsu functions
```
```lean
-- Once.lean: the parts of the libraries, which are made once and not again when your program changes
module
public import Tsunagi
public import TsunagiHttp
public import Tsunagi.Run.Once
import Tsunagi.Functions
tsu once Tsunagi.net Tsunagi.gzip Tsunagi.httpLog Tsunagi.httpDoor Tsunagi.http
```

In `lakefile.toml`, below the `[[require]]`:

```toml
[[lean_lib]]
name = "parts"
roots = ["App", "Once"]

[[lean_exe]]
name = "daily"
root = "Main"

[[lean_exe]]
name = "released"
root = "Released"
```

`lake build daily` is for while you write, and `lake build released` for the release.

- `tsu once` takes the namespaces of libraries, each after those that it uses. If one is missing, the error says which. Files for all of them are [ready to copy](#the-files-for-the-libraries). Without `Once.lean` and its `import` it works as well, but makes all of them again each time.
- How long it takes: `programs/Calendar/Postgres.lean` is built in about 15 seconds with `tsu main` and in about 90 with `tsu functions`, on three slow cores, after its libraries were made. `http` takes about 1.5 minutes once, and all libraries together 5 minutes and some 3 GB of memory.
- For a large program, let Lean make its parts side by side. `tsu once 1 of 3` makes the first of three groups of parts that nobody made yet, all of about the same size. So write three files as this one, for 1, 2 and 3, which take the same files and not each other, and let `Released.lean` take all three. The program above then needs about 65 seconds, and is as fast:

  ```lean
  -- Side1.lean
  module
  public import App
  public import Once
  public import Tsunagi.Run.Once
  import Tsunagi.Functions
  tsu once 1 of 3
  ```

  A part that needs those of several groups is in none, and `Released.lean` makes it. Files that take all three can write the same once more, for what is left. How they are divided is found anew each time, so there is nothing to change when the program does. For a small program it is not worth it.
- `tsu once` without names makes all parts that were not made yet, for the files of an application. It does not help much after a change: what comes after the changed file is made again.
- `tsu logged main` and `tsu main (outside : outside)` work in the same way, with `tsu without main` before them.
- What it writes stands in the namespaces `Tsunagi.Core.Once_..` and `Tsunagi.Core.Released`. `#print axioms Tsunagi.Core.Released.start_at` shows what the proof stands on.

### The files for the libraries

In place of an `Once.lean` of your own, copy those that you need from [`tests/once/Once/`](../tests/once/Once) into a directory `Once/`. `Released.lean` then has, for example, `public import Once.Http` and `public import Once.Postgres` in place of `public import Once`. `lakefile.toml` stays as it is: the root `Once` stands for all files in `Once/`.

| For | Copy | And with it |
|---|---|---|
| what is in `tsunagi` itself: `net`, `dns`, `tls`, `log`, `metrics`, `config`, `schedule`, `command` | `Core` | |
| `http` | `Http` | `HttpLog`, `Core` |
| `https` | `Https` | `HttpLog`, `Core` |
| `httpMetrics` | `HttpMetrics` | `Http` and its files |
| `httpClient`, `httpsClient`, `revocation` | `HttpClient` | `Core` |
| `grpc`, and over TLS | `Grpc`, `GrpcTls` | `Core`; `GrpcTls` needs `Grpc` too |
| `postgres`, or `postgresTls` | `Postgres`, or `PostgresTls` | `Core` |
| `oidc` | `Oidc` | `Http` and `HttpClient` and their files |
| `rmq`, or `rmqTls` | `Rmq`, or `RmqTls` | `Core` |
| `rmqPostgres` | `RmqPostgres` | `Rmq`, `Postgres`, `Core` |
| `rmqPostgresTls` | `RmqPostgresTls` | `RmqTls`, `PostgresTls`, `Core` |
| `redis`, or `redisTls` | `Redis`, or `RedisTls` | `Core` |

PDF needs none, as it is plain Lean. A library that you took once more with `tsu use A as B` has parts of its own: name it in a file of your own, or leave it to `Released.lean`.

## Functions, cells, libraries

    def twice (n : Nat) : Nat := 2 * n
    tsu cell count : nat := 0
    tsu update next -> ok (n : nat) of count :=
      ok (twice count) (count + 1)
    tsu function shown -> ok (text : text) reads count :=
      ok s!"{count}\n"

- `tsu state owing of connection` makes a state of something open, and `tsu state sending of connection with left : nat` one with a value that belongs to it. `owing.make it=conn` puts a connection into the state, and `sending.make it=conn left=size` takes the value too. `sending.open it=conn` gives both back. Only the parts of the same namespace can use these two.
- `tsu state call of nothing with at : Ref` makes a state of nothing that is open. It is for what must be done just once and is not the business of Linux, such as an answer to one of many calls that come over the same connection. All else is as with other states: it must be handed on, on every way, until a part of its library opens it. `call.make at=ref` makes one, and `call.open` gives the value back. It cannot be sent to an inbox, but goes with a part that is spawned, and with its task into any thread. `nothing` is only this word if you have no type of that name.
- `tsu queue asks of Ask most 1000` makes a kind of inbox, see "Actors". The room is from 1 to 1000000.
- A `cell` is a value that all tasks share, whichever thread they are in. Only functions that name it can see it. One declaration makes one cell for the whole program, and there can be as many as you like; none are made while it runs.
- `tsu update` changes cells. After `->` come the outcomes, and after `of` the cells. Each outcome takes what it gives and then the new values of these cells. It can read them too, and others with `reads a, b` after that. **All of it is one step**: all cells after `of` and `reads` belong together, and nobody sees one changed and the other not, or comes in between. `tsu function .. writes count` means the same and is the older way to write it.
- **Between two of them somebody else can come in.** If you look with one function, decide, and change with another, what you saw may be old. That is so always, also if the task does not wait in between, as others run at the same time in other threads. So decide within the update, and give what came of it as outcomes: `-> ok | none of free := if free > 0 then ok (free - 1) else none free`. If something has to happen between the two, such as to write a file, let one task alone do all such changes, one after the other, and send it what is wanted: `programs/Memo/File.lean` does so, and `programs/Shelf/Main.lean` has one that always writes the newest.
- `tsu updateWhen` is an update that may come too early. Where there is nothing for it yet it says `wait`, in place of an outcome:

      tsu cell free : nat := 4
      tsu updateWhen takeOne -> ok of free := if free > 0 then ok (free - 1) else wait
      tsu update giveBack -> ok of free := ok (free + 1)

  Then no cell is changed, and the task sleeps until somebody has changed one of the cells after `of` or `reads`. Then the function is asked again, and so on. To look and to change are one step, so of two that want the last one only one gets it. No change is missed, also if it comes just when the task goes to sleep, and nobody has to be woken by hand. It works in every thread. For who calls it, it is an operation as others are: `wait` is no outcome.
- `tsu updateWhenBy` is the same with a limit: it needs `deadline : time` too, and has one more outcome, `late`. It looks at least once, also if the deadline is over already. Neither of the two can have `steps`.
- With `reads` and without `of`, `tsu updateWhen` only waits and changes nothing: `tsu updateWhen allDone (n : nat) -> ok reads finished := if finished ≥ n then ok else wait`.
- **All who wait for a cell look again each time that it changes**, in no certain order, and who comes first gets it. So with `updateWhen` nobody has a place in a row, and if hundreds wait for one cell, each change costs hundreds of looks. If just one of many is meant, give each an inbox.
- `takeOne.orRead` waits for the cells and for something open at once, whichever is first. It works for all that `waitRead` works for, and for a `tsu state` made of that, such as `http.sending`, which stays closed. It works in every thread:

      heard.orRead n=seen          -- tsu updateWhen heard (seen : nat) -> ok (n : nat) reads news := ..
        | ready => ..              -- something came over `conn`, or it has ended
        | err => close it=conn; return failed
      ..                           -- `ok`: the cells were as `heard` needs them

  It needs `conn` too, and gives it back at every outcome. If both are there, the cells count, so whoever changes them all the time keeps a task from reading. `updateWhenBy` has it too, with `late`. As with `waitRead`, over TLS something may be there already, so `receive` first. `net.receiveNow` and `tlsServer.receiveNow` take what is there after `ready`. A function that has something with the name `conn`, or an outcome `ready` or `err`, has no `orRead`.
- Cells that something `apart` uses, those for which an `updateWhen` may wait, and those that a function uses together with them, lie in a place with one lock for all of them. So keep such functions short: calculate outside, and only put in what came of it. All other cells need no lock.
- A `function` is a Lean function as an operation. Each outcome is a function in it, which takes what it gives and then the new values of the cells in `writes`. After `->` come the outcomes, then `apart` if another thread is to do it, `reads a, b`, `writes c` and `steps 1000`, if wanted: it limits how long the function may run. `tsu update` has `steps` too. A cell in `writes` can be read as well, so name it only there. With `steps` it is a `Work`: use `do`, `Work.spend` and `return`, and it has one more outcome, `tooLong`.
- A function `next` is the Lean function `next.run`: it takes what the function needs, then the cells in `reads` and in `writes` or `of`. It gives the outcome (`Sum.inl` for the first, `Sum.inr (Sum.inl ..)` for the second, and so on) and the new cells. With `steps` its own outcomes are all in a `Sum.inl` of their own, and `tooLong` is `Sum.inr ()`. So one can prove things about it. What each function that changes a cell leaves true is true always, whichever threads there are: `count` and its double in `tests/cells.py` are such a pair. With `updateWhen` the outcome is an `Option`, and `none` is `wait`: `takeOne.run 0 = (none, (0, ()), ())`, where the middle has the cells.
- What a function uses must not have `sorry`, an `axiom`, `unsafe`, `implemented_by`, `extern` or `native_decide`. A program must not have an `initialize`, and nothing may come after `tsu main`. With `tsu without main`, `tsu graph` and `tsu functions` look once more, as their file can take others too. So do not write `main` yourself there. All of this is looked at in other files too, also where they do not show it, such as in what `deriving Repr` makes.
- A macro of Lean can make parts, functions and all else, with `set_option hygiene false in` before it. `tsu plans` in `postgres/TsunagiPostgres/Db.lean` is one. What is wrong in it is shown where it is used.
- A library is a file whose words stand in a namespace, without `tsu main`. The names get its prefix: `http.sendFile`, the cell `counts.table`. `tsu use counts as shop` takes a library once more, with cells, states and queues of its own. With `with`, something else takes the place of what it uses: `tsu use http as https with net as tlsServer, connection as served` is all that `http/TsunagiHttp/Https.lean` does, but for one part. What does not fit is an error there. Lean types stay what they are, also those of the library that is replaced. Put what serves a client into a namespace, and your program can do the same: `Memo/Postgres.lean` takes the memo program once more, but with the memos in a database. This package has `net` (TCP with the waiting done), `dns`, `log`, `metrics`, `schedule`, and `tls` and `tlsServer` (the same as `net` over TLS). `tsunagi-http` has `http` and `https`, `tsunagi-postgres` has `postgres`, `tsunagi-grpc` has `grpc`, `tsunagi-oidc` has `oidc`, `tsunagi-rabbitmq` has `rmq`, and `tsunagi-redis` has `redis`. `programs/Shared/Counts.lean` (counters in a file) and `programs/Front/Lines.lean` (connections that are used again) are examples of small ones.
- **The nearest name wins**: first those of your own namespace, then those outside of it, then those of an opened one, and Tsunagi itself comes last. So you may call something `send` or `served`. From there on that name is yours, and `Tsunagi.send` is the operation. What is above it, and the libraries, still mean what they meant. `tsu help send` shows which one a name is. A new operation in Tsunagi therefore breaks no program.
- `open Tsunagi` opens five names for Lean: `Place`, `Outside`, `Address`, `Time` and `Work`, and with `Tsunagi.Data` also `Decimal` and `Rounding`. If you define one of these outside of a namespace, Lean asks which one you mean. The inside of Tsunagi is in `Tsunagi.Core`; it may change at any time.
- A part or a function stands before those that use it. A name that is a word of Lean needs marks: `http.«end»`.
