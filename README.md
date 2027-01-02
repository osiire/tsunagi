![Tsunagi: strict types, from system calls to the application. On Linux system calls stand TCP, DNS, TLS, log, metrics, config, schedule and command, on these the packages HTTP, gRPC, PostgreSQL, RabbitMQ, Redis, OIDC and PDF, and on top your application.](assets/banner.png)

**Lean 4 as an application language.** Lean is best known for proofs, but it also makes native programs. For applications it needs a way to the outside: files, the network, TLS, HTTP, gRPC, login, a database, messages, a log, numbers for monitoring, settings, jobs at their times. Tsunagi has these for Linux, with types that are strict from the system calls up.

## What one can do with it

A web application with login, a database, messages for other programs, jobs at night and a log can be one native program, written in Lean 4. HTTP, gRPC, PostgreSQL, RabbitMQ, Redis, login and PDF are packages of their own, so a program takes only what it needs. What deals with Linux is written in `tsu`, a small language inside of Lean, and all else is plain Lean. **How to write a program is in [`Tsunagi/README.md`](Tsunagi/README.md).**

### HTTP: [`http/`](http/README.md)

- **Servers**, in the clear or over TLS: connections that stay, bodies of any size, answers in pieces, files with ranges, `ETag` and gzip, cookies, JSON, and pages in which what people wrote is escaped.
- **Uploads and downloads**: files go to the disk while they come, so they can be larger than the memory. A download that was broken off goes on where it was.
- **Browsers that listen** (server-sent events): a page hears at once what is new.
- **Forms from other sites** (CSRF) are noticed with one question, `request.foreign`, and no form needs a token.
- **To ask other servers**, such as the API of somebody else, with any method, headers and JSON. Over TLS it is also looked at whether the certificate was called back.
- **To end well**: at SIGTERM nobody new comes in, and requests that are being answered get their answer.

Two answers to one request, or none, do not build.

### gRPC: [`grpc/`](grpc/README.md)

- **From `.proto` to Lean**: a plugin for `protoc` makes the types, the servers and the clients.
- **All four kinds of calls**, with streams in both directions, metadata, status and deadlines, in the clear or over TLS.
- **For operation**: health checks for a balancer or Kubernetes, limits, `drain` before the end, and clients that connect again by themselves.
- **HTTP/2 is written here too**, in Lean and `tsu`. All 146 cases of h2spec pass, and it was tried with grpc-go in both directions.

A call that is never ended, or ended twice, does not build.

### PostgreSQL: [`postgres/`](postgres/README.md)

- **No `libpq`**: the protocol is written here, with SCRAM for passwords, and TLS that always checks the certificate.
- **A pool of connections** that lends none to the program, so none can be forgotten.
- **Types on both sides**: exact decimals, dates and times, arrays, JSON, and `Option` for NULL.
- **`LISTEN` and `NOTIFY`**: several servers hear at once what one of them has changed.
- **Transactions in plain Lean**, with `do`, `if` and `for`:

```lean
def move (a b : String) (n : Nat) : postgres.Db Nat := do
  if (← cents a) < n then .failed s!"{a} has not so much"
  for (name, change) in [(a, -(n : Int)), (b, (n : Int))] do
    let _ ← postgres.Db.change sql!"update purse set cents = cents + {change}::bigint where name = {name}"
  cents a
```

This is one transaction, and nothing of it is kept if it fails. What stands in `{}` goes to the server beside the SQL text and never in it, so nobody can write SQL with it. That the text is the same for all values is proved.

### Login: [`oidc/`](oidc/README.md)

- **With the account of the company** (Microsoft Entra ID, one tenant), for applications registered as "Web" or as "Single-page application", with PKCE.
- **Who may come in is for the program to say.** `programs/Staff` asks a table at each request, so who is taken out of it is out at once.

### RabbitMQ: [`rabbitmq/`](rabbitmq/README.md) and [`rabbitmq-postgres/`](rabbitmq-postgres/README.md)

In the code they are called `rmq` and `rmqPostgres`. They are for messages that must not get lost, with RabbitMQ 4 and quorum queues.

- **To send**: one hears of each message whether RabbitMQ has it, and must say what happens if not.
- **To receive**: one must say what became of each message, just once. What nobody can use goes to a queue of its own.
- **It connects again by itself**, also to the other servers of a cluster, and sends again what had no answer.
- **Together with PostgreSQL**: a message may come twice, but what it changes in the database is kept just once. What is to be sent is kept in the same transaction as the work, and goes out as soon as RabbitMQ is there.

```lean
tsu part worker -> never
  repeat
    rmq.receive queue="stock"
      | ended => finish
    reducing                              -- the work, a plan for PostgreSQL in plain Lean
    repeat
      rmqPostgres.handle seconds=5        -- `ack` only after the `commit`
        | done | twice => break
        | later | never => complain; break
        | stuck => complain; continue     -- the database is away, and the message is still here
    continue
```

If the program went on at `stuck` to the next message and forgot this one, it would not build. It was tried with 3000 orders while the program, PostgreSQL and RabbitMQ were killed: each counted just once. With three RabbitMQ as a cluster, of which one at a time was killed, nothing was lost.

### Redis: [`redis/`](redis/README.md)

- **Notifications** with Redis or Valkey: several programs hear at once what one of them has changed.
- **Whoever may have missed one hears of that**, as after a broken connection, and can read anew. A program that does not say what to do then does not build.
- **It connects again by itself**, and notices when its server is no longer the primary one, which Redis does not say.

```lean
tsu part listener -> never
  repeat
    redis.receive channel="orders"
      | ended => finish
      | missed => readAll; continue       -- something may be gone: read the orders anew
      | got => readOne; continue
```

It is for what one can read anew, and not for what must not get lost: that is for RabbitMQ. While 5000 notifications were published, the server was killed and connections were cut. Hundreds were lost, but whoever listened heard `missed` each time. Keys and values, such as for a cache, are not there.

### PDF: [`pdf/`](pdf/README.md)

- **Invoices, lists and certificates** as new PDF files: tables over several pages, with titles on each and sums at the end, lines, boxes and JPEG pictures.
- **Japanese as well**: the glyphs that are used go into the file, lines are broken as they should be, and what is copied out is what was put in.
- **Nothing is left out in silence.** A character that the font does not have is an error, and so is an amount that is too wide for its column.

[![An invoice in Japanese on three pages. The table goes on from page to page with its titles, long names are in two lines, amounts stand on the right, and the sums and the tax are at the end.](assets/invoice.png)](assets/invoice.pdf)

This is [`assets/invoice.pdf`](assets/invoice.pdf), as [`programs/Invoice/Main.lean`](programs/Invoice/Main.lean) makes it, 79 lines of Lean. All names and amounts are made up.

### What every program needs: [`Tsunagi/`](Tsunagi/README.md)

- **`log`**: each kind of line is declared once, with the types of its values. To log never waits, and levels can change while the program runs. Web servers have an [access log](http/README.md#the-access-log) without a word in the program.
- **`metrics`**: what a program counts and how long things take, for Prometheus, with its processor time and memory. [`programs/Measured/`](programs/Measured) has a page of charts for Grafana.
- **`config`**: the settings are a `structure`, read from a file and the environment. All mistakes are said at once, and a `Secret` in a line of the log does not build.
- **`schedule`**: jobs at their times, as with cron. A mistake in `"0 3 * * *"` is an error when the program is built, and it is proved that no time is left out when the next one is looked for.
- **`tls`**: certificates can be changed while the server runs, and one server can have several.
- **Tasks and actors**: `spawn` begins a task, and `send` and `receive` go over inboxes. Who finds nothing there sleeps, and goes on in whichever thread has time. So what takes long in one holds up no other. What is open goes along, and it is proved that two threads never have it at once.
- **The rest of Linux**: files, directories and changes in them, other programs, signals, UDP, the terminal, and `confine`, after which a program reaches only the files below its own directory.
- **Calculations** in plain Lean, such as JSON, SHA-256 and exact decimals, in `Tsunagi/Data/`.

### The system calls alone: [`Tsunagi/Linux/`](Tsunagi/Linux/README.md)

A table of what one may ask the kernel and what it can answer, and the calls themselves. All of the above stands on it, and it can be used from Lean without the rest.

### Examples: [`programs/`](programs)

Each has a directory of its own, which begins at `Main.lean`:

- `Memo/`: a web app for memos, with its data in a file or in PostgreSQL.
- `Calendar/`: calendars that several people share, where each sees at once what another writes. With PostgreSQL, several servers can share them.
- `Staff/`: a page for those who log in with Entra ID and are in a table.
- `Shelf/`: files that one uploads in the browser and gets back.
- `Measured/`: a web server with numbers for Prometheus, and a page of charts for Grafana.
- `Talk/`: a server of gRPC with each kind of call, also over TLS.
- `Invoice/`: an invoice in Japanese, as a PDF on three pages.
- `Stock/`: takes orders from RabbitMQ and keeps a stock in PostgreSQL. Each order counts just once.
- `Ledger/`: accounts in PostgreSQL. `Store/`: a small database of its own.
- `Mirror/`: a copy of a directory. `Meter/`: load in the terminal. `Fetch/`: `https` pages. And more.

[`LIMITS.md`](LIMITS.md) says what is missing, and what was not tried yet.

## Is it fast enough?

On efficiency cores of an i9-13900KF, with programs made by `tsu main` and 64 connections that ask again and again, beside `net/http` of Go 1.25 and Spring Boot 4.2 (Tomcat, virtual threads, Java 25) with the same load:

| On one core | Tsunagi, `tsu threads 1` | Tsunagi, four threads | Go | Spring Boot |
|---|---|---|---|---|
| short texts a second | 40,300 | 34,500 | 72,400 | 32,400 |
| 99% within | 3.1 ms | 4.8 ms | 1.8 ms | 2.6 ms |
| ten objects as JSON, a second | 37,300 | 32,300 | 61,300 | 29,900 |
| 99% within | 2.1 ms | 7.8 ms | 2.1 ms | 2.8 ms |
| memory | 12 MB | 16 to 18 MB | 11 MB | about 220 MB |

| On four cores | Tsunagi, four threads | Tsunagi, four processes | Go |
|---|---|---|---|
| short texts a second | 96,700 | 157,000 | 264,800 |
| 99% within | 0.7 ms | 0.8 ms | 0.9 ms |
| ten objects as JSON, a second | 93,900 | 144,900 | 219,000 |
| 99% within | 0.7 ms | 1.0 ms | 1.2 ms |

Each number is the median of three runs. The load came from four other cores of the same kind, so on four cores it may have been the limit for Go. So with one thread this is 55 to 60% as fast as Go. Four threads is what a server has if nothing is said: nobody waits there for what takes long in one of them, but they wait for each other where they take a task or use a cell, and so they do less than four processes with `tsu threads 1` on the same port ([how](http/README.md#more-than-one-process)). With 512 connections, one thread on one core gives 39,700 short texts a second, 99% of them within 19 ms, and four threads on four cores 96,600, within 5.5 ms.

Spring Boot was warmed up for 12 seconds before each run, may use 512 MB for its heap, and does not close connections after 100 requests, as it would by itself. Java compiles and collects its garbage on that one core too, and Spring does more for each request than the other two. On four cores it was not measured.

The same program made for a release, with `lake build Main:boost`, and the others once more beside it on the same day (64 connections, the median of three runs):

| A second | Tsunagi, normal build | Tsunagi, for a release | Go |
|---|---|---|---|
| short texts, one core | 39,400 | 129,300 | 72,700 |
| 99% within | 1.9 ms | 0.5 ms | 1.8 ms |
| ten objects as JSON, one core | 36,500 | 103,800 | 61,700 |
| 99% within | 3.4 ms | 0.6 ms | 2.1 ms |
| short texts, four cores | 94,200 | 473,700 | 263,500 |
| 99% within | 0.7 ms | 0.3 ms | 0.9 ms |
| ten objects as JSON, four cores | 91,700 | 372,100 | 218,800 |
| 99% within | 0.7 ms | 0.3 ms | 1.2 ms |
| memory | 12 to 18 MB | 2 MB | 11 to 12 MB |

On one core Tsunagi ran with `tsu threads 1`, and on four with four threads. With four threads on one core the program for a release gave 124,500 short texts a second, but 99% came only within 9.4 ms. On four cores the load, which had four cores too, may again have been the limit. These answers need little work: where a program calculates for long or waits for a database, the difference is another one, and with PostgreSQL it was not measured. What you give up for it: the compiler and the runtime of a release [are not proved](LIMITS.md#programs-for-a-release). The numbers below are with the normal build.

With PostgreSQL on three other cores, and the server on one:

| A second | `tsu threads 1` | four threads |
|---|---|---|
| one row as JSON, 64 clients for the 10 connections of the pool | 12,800 | 10,500 |
| one row added | 10,700 | 9,400 |
| one row as JSON, 64 connections in the pool | 14,000 | 10,600 |
| one row added | 13,400 | 10,000 |

The first two lines are the middle of two runs, the others were measured once.

## What is checked, and what is proved

What a program does with the kernel is checked before it runs. What it opens, it must close. Every answer that Linux can give has to be handled. If something is forgotten, Lean says so at that line, and there is no program.

```lean
/-- Sends all of `data`, however little Linux takes at a time. -/
tsu part sendAll (conn : connection, data : bytes, deadline : time) -> sent (conn : connection) | failed
  send
    | done => return sent
    | err => close it=conn; return failed
    | part =>  -- Linux took only some of it: `conn` is now `unsent`
      repeat
        waitWrite
          | timeout | err => close it=conn; return failed
        sendRest
          | done => return sent     -- and here it is a `connection` again
          | err => close it=conn; return failed
          | part => continue
```

What Linux answers decides what `conn` is, and so what one may do with it. These mistakes do not build:

| Mistake | What Lean says at that line |
|---|---|
| At `part`, `return sent`, as if all were sent | `... promises conn: connection, but there 'conn' is unsent` |
| `send` again in place of `sendRest` | `'send' needs conn: connection, but 'conn' is unsent` |
| No `close` when the time is over | `... leaves 'conn' (unsent) open` |

**And the standard library of Lean?** It has TCP and an HTTP server too, over libuv, and they run on more than Linux. But there a socket has the same type before it is connected, while it is open and after it is closed. To send too early or after the end, or to forget the `close`, does build, and shows itself only when the program runs, if at all. In Tsunagi these are errors at their line. Its own calls go to Linux directly, by the table, and not through libuv, though the runtime of Lean still brings libuv along. In a program [for a release](Tsunagi/README.md#a-faster-program-for-what-is-released) there is no libuv any more. This was looked at with Lean 4.37.1.

A whole program, a web server, is at the top of [`Tsunagi/README.md`](Tsunagi/README.md). All that is not about Linux is plain Lean, so one can prove things about it too.

That the checks are enough is proved, once for all programs. For every program that passes them, for every answer that the table of system calls allows, and at every moment (`Tsunagi/Run/Safe.lean`):

- it makes only calls that it may make. It never touches what is closed or belongs to another task;
- all that is open belongs to exactly one task, or to the server. Nothing is lost;
- what it sends reaches Linux once, whole and in its order.

This is about the program as the normal build makes it. For a release it is the same typed program, and each operation is proved to make the same calls. But what makes C of it, and the runtime that it then has, are not proved, only tested.

The proofs use only the three usual axioms of Lean.

**What is not proved** is that the table is right, and all proofs stand on it. It was compared with real kernels by random calls, and [these are the ones](Tsunagi/Linux/README.md#kernels). `LIMITS.md` says more, and what else is missing.

## From the text to the running program

![The proof is made once, for every typed program. To build a program is to make a typed one, or to get an error at a line. When it runs, only calls and answers are left.](assets/architecture.png)

**Once, when Tsunagi itself is built.** The table says when a call may be made and what Linux can answer. On it stands the proof, which holds for every typed program there can be. So nobody who writes a program has to prove anything about its calls.

**When you build your program.** Its text becomes a graph: the operations, and where each answer leads. Then Lean looks for what is open at each line and whether every answer is handled. If something is wrong, you get an error at that line. If not, the outcome is a typed program. The two steps between need not be trusted: if they had a mistake, what they make would still have to pass as a typed program.

**When it runs.** The types, the table and the proof are no longer needed. The program makes its calls and goes on with the answers. The C code that makes the calls is not proved, but tested, as the table is.

**For a release** the last step is another one. The normal build goes through the typed program node by node while it runs, with the runtime of Lean. `lake build Main:boost` checks the same things, and then the tsu compiler makes C of the whole program, with a [small runtime](Tsunagi/Boost/README.md) of its own. It finds out beforehand who owns an array, and takes memory in regions, so nothing is counted while the program runs.

## How to build it

It needs Linux 7.0 or later on x86-64 (6.12 and 6.18 also do, but [without `confine`](Tsunagi/Linux/README.md#kernels)), `cc` and the headers of libc (`libc6-dev`). `lake` comes with Lean, whose version is in `lean-toolchain`.

    lake build                          # checks the proofs, and builds the library
    (cd programs && lake build memo)    # makes programs/.lake/build/bin/memo
    (cd programs && lake build Memo.Main:boost)   # the same for a release, in programs/.lake/build/boost/memo
    ./tests/all.sh                      # all tests, also of the table against the kernel that runs here
    BOOST=1 ./tests/all.sh              # the same tests, with all programs made as for a release
    ./tests/linux/vm.sh                 # the table against other kernels, in virtual machines; needs KVM and QEMU

## How it began

It began with a thought: if programs are written by an AI and read by nobody, their types can be as strict as one likes, and the checks must find what a reader would have found. First it was to show whether system calls can have such types, and whether that is of use. It is, so the aim is now a set of libraries for Lean that are ready for production. What is still missing is in [`LIMITS.md`](LIMITS.md).

Tsunagi itself was made together with Claude, the AI of Anthropic.

## License

Apache License 2.0, the same as Lean: see `LICENSE`.

Whoever passes on a built program also passes on what `lake` puts into it: the runtime of Lean, and with it OpenSSL (Apache 2.0), GMP (LGPL) and others. A program for a release has GMP and some small functions of `lean.h` (Apache 2.0) in it, and OpenSSL if it takes `Tsunagi.TlsInside`. The file `LICENSES` of Lean has their terms.
