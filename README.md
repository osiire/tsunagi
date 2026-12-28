![Tsunagi: strict types, from system calls to the application. On Linux system calls stand TCP, TLS, log, config and schedule, on these HTTP, gRPC, OIDC and PostgreSQL, and on top your application.](assets/banner.png)

**Lean 4 as an application language.** Lean is best known for proofs, but it also makes native programs. For applications it needs a way to the outside: files, the network, TLS, HTTP, gRPC, login, a database, a log, settings, jobs at their times. Tsunagi has these for Linux, with types that are strict from the system calls up.

## What is here

| Place | |
|---|---|
| [`http/`](http/README.md) | The package `tsunagi-http`: HTTP/1.1 for servers, also over TLS. A request must be answered, and once |
| [`grpc/`](grpc/README.md) | The package `tsunagi-grpc`: gRPC for servers and clients, also over TLS, and what makes Lean of a `.proto` file. A call must be ended, and once |
| [`oidc/`](oidc/README.md) | The package `tsunagi-oidc`: login with Microsoft Entra ID (OpenID Connect) for web servers, for applications registered as "Web" or as "Single-page application" |
| [`postgres/`](postgres/README.md) | The package `tsunagi-postgres`: PostgreSQL, also over TLS, with a pool of connections. A transaction that was begun must be ended |
| `Tsunagi/` | The words of `tsu`, the checks, what runs a program, and the proof that every program that passes the checks keeps to the table. Also `net` (TCP), `dns`, `tls`, `log`, `config` (settings), `schedule` (jobs at their times, as with cron) and `command` (other programs, and what they write), and in `Tsunagi/Data/` calculations that many programs need, such as JSON and SHA-256. **How to write a program: `Tsunagi/README.md`** |
| `Tsunagi/Linux/` | A table of what one may ask the kernel and what it can answer, and the calls themselves. It can be used alone from Lean: `Tsunagi/Linux/README.md` |
| `programs/` | Examples, each in a directory of its own, which begins at `Main.lean`: a web app for memos (`Memo/`, and `Memo/Postgres.lean` with a database), calendars that several people share, where each sees at once what another writes (`Calendar/`, and `Calendar/Postgres.lean`, of which several can share a database), a page for those who log in with Entra ID and are in a table (`Staff/`), a small database (`Store/`), a copy of a directory (`Mirror/`), `https` pages (`Fetch/`), load in the terminal (`Meter/`), accounts in PostgreSQL (`Ledger/`), and more. `Shared/` is what several of them use |
| `tests/` | The tests |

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

A whole program, a web server, is at the top of [`Tsunagi/README.md`](Tsunagi/README.md). All that is not about Linux is plain Lean, so one can prove things about it too.

That the checks are enough is proved, once for all programs. For every program that passes them, for every answer that the table of system calls allows, and at every moment (`Tsunagi/Run/Safe.lean`):

- it makes only calls that it may make. It never touches what is closed or belongs to another task;
- all that is open belongs to exactly one task, or to the server. Nothing is lost;
- what it sends reaches Linux once, whole and in its order.

![The proof is made once, for every typed program. To build a program is to make a typed one, or to get an error at a line. When it runs, only calls and answers are left.](assets/architecture.png)

The proofs use only the three usual axioms of Lean.

**What is not proved** is that the table is right, and all proofs stand on it. It was compared with real kernels by random calls, and [these are the ones](Tsunagi/Linux/README.md#kernels). `LIMITS.md` says more, and what else is missing.

## How to build it

It needs Linux 7.0 or later on x86-64 (6.18 also does, but [without `confine`](Tsunagi/Linux/README.md#kernels)), `cc` and the headers of libc (`libc6-dev`). `lake` comes with Lean, whose version is in `lean-toolchain`.

    lake build                          # checks the proofs, and builds the library
    (cd programs && lake build memo)    # makes programs/.lake/build/bin/memo
    ./tests/all.sh                      # all tests, also of the table against the kernel that runs here
    ./tests/linux/vm.sh                 # the table against other kernels, in virtual machines; needs KVM and QEMU

## How it began

It began with a thought: if programs are written by an AI and read by nobody, their types can be as strict as one likes, and the checks must find what a reader would have found. First it was to show whether system calls can have such types, and whether that is of use. It is, so the aim is now a set of libraries for Lean that are ready for production. What is still missing is in [`LIMITS.md`](LIMITS.md).

Tsunagi itself was made together with Claude, the AI of Anthropic.

## License

Apache License 2.0, the same as Lean: see `LICENSE`.

Whoever passes on a built program also passes on what `lake` puts into it: the runtime of Lean, and with it OpenSSL (Apache 2.0), GMP (LGPL) and others. The file `LICENSES` of Lean has their terms.
