# Changes

What a program has to change when it takes a newer version, the newest first. What is new without breaking anything is in short at the end of each version. Everything can still change: nothing old is kept beside the new.

## After v0.4.0, not in a tag yet

There is one way for tasks to work together now: `spawn`, inboxes (`tsu queue`), and cells that one can wait for (`tsu updateWhen`). All tasks go on in any of the threads. [`Tsunagi/README.md`](Tsunagi/README.md) says more under "Threads", "Actors" and "Functions, cells, libraries".

### Gone

If one of these names is still in a program, the error says what to take.

| Before | Now |
|---|---|
| `serve most=100`, `serveOrTold most=100 key=9` | `door.next most=100`, and `spawn` a part for each connection, see below |
| `serving` | `door.count` |
| `split` | `x.spawn`, where `x` is any part |
| `tell`, `waitReadOrTold` | a cell, and a `tsu updateWhen` that waits for it, see below |
| `net.receiveOrTold`, `tlsServer.receiveOrTold` | `x.orRead`, and `net.receiveNow` or `tlsServer.receiveNow` at `ready` |
| `http.waitTold` | `x.orRead`, and `http.heard` at `ready` |
| `https.retire` | nothing: `http.drain` is for `https` too |
| `apart` after the outcomes of a function or part | nothing: leave the word out. What takes long holds up one thread, and the others go on |
| `packApart pieceApart unpackApart agreeApart` | `pack piece unpack agree` |
| `x.begin`, `x.await`, `x.forget` | `x.spawn`, and the part sends its outcome to an inbox |
| `tsu pool` | `tsu queue` can carry what is open. `programs/Front/Lines.lean` is an example |

**A server.** The seat has to be given back on every way, or the program does not build.

```lean
-- before
tsu main
  net.listenOn port=18209
    | failed => exit status=1
  serve most=100
    | err => close it=socket; exit status=1
  visit
  finish

-- now
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done
tsu main
  net.listenOn port=18209
    | failed => exit status=1
  repeat
    door.next most=100
      | over | failed => exit status=1
    guest.spawn
```

Who took `serveOrTold` so that nobody new comes in at the end: `http.drain` and `grpc.drain` say `door.stop` themselves, and `door.next` is `over` then. Write `| over => door.rest` if another task ends the program.

**A second task.**

```lean
-- before                          -- now
  split                              log.keep.spawn
    | new => log.keep
```

**To wait until another task has done something.** Nobody has to be woken any more, and nothing is missed between looking and waiting.

```lean
-- before
tsu cell news : nat := 0
tsu function add -> ok (key : nat) writes news := ok 1 (news + 1)
...
  add
  tell

-- now
tsu cell news : nat := 0
tsu update add -> ok of news := ok (news + 1)
tsu updateWhen newer (seen : nat) -> ok (seen : nat) reads news := if news > seen then ok news else wait
...
  newer
```

`newer` waits without a limit, and `newer.orRead` until a deadline or until something comes over a connection. An example with browsers that listen is in [`http/README.md`](http/README.md).

### Different

- **A program is over when `main` is.** Before, the tasks of `serve` kept it alive. So `main` must not `finish` while somebody still waits for an answer: take `door.rest`, or wait for what matters.
- **Tasks run at the same time**, in four threads if anything is spawned. Between two uses of a cell another task may come in, also where nothing waits. So look at a cell and change it in one `tsu update`. `tsu threads 1` has tasks take turns as before.
- Nobody can wait with a `handle` open: close it first. The error says where.
- `placeIn` takes the directory as `within`, and not as `path`.
- `http.limitIdle`: a client that may not stay is told `Connection: close` in its answer. Before, its connection was closed without a word, and its next request could be lost. It is counted from its answer on, and no longer only from the end of it. The limit is still 32 if nothing is said.
- `http` and `https` write an access log if the program has a log. `level httpLog = off` in `.log.conf` is as before.

### New

- `lake build Hello:boost` makes a program for a release with a runtime of its own: [`Tsunagi/Boost/README.md`](Tsunagi/Boost/README.md).
- Packages: `pdf`, `rabbitmq`, `rabbitmq-postgres`, `redis`.
- `tsu counter`, `tsu gauge`, `tsu histogram` and a page for Prometheus. `tsu json`. `http.replyFileAs`, `postgresTlsSettings`, `Decimal.readAny`, and `Decimal.ofRat`, the way back from `Rat`.
- `command.run` has `output` and `errors` at `late` and `tooMuch` too, as far as they came. Nothing has to be changed for it.
