# Redis for Tsunagi

For notifications (`PUBLISH` and `SUBSCRIBE`), with Redis or Valkey: one program says at once to all others that something has changed. **Redis keeps nothing of it, so who does not listen at that moment never gets it. Here one hears of that**, and connects again by itself.

```toml
[[require]]
name = "tsunagi-redis"
git = "https://github.com/osiire/tsunagi"
subDir = "redis"
rev = "main"
```

It is newer than `v0.4.0`, so there is no tag with it yet. This brings `tsunagi` along. `../Tsunagi/README.md` says how to write a program.

It speaks RESP3 itself, without a library in C, so all that is open is known to Tsunagi. One task has the connection, and all others hear and publish over it:

```lean
module
public import Tsunagi
public import TsunagiRedis
public section
open Tsunagi

tsu function here (password : text) -> ok (server : redis.Server) :=
  ok { host := "127.0.0.1", password, name := "shop", channels := ["orders"] }
tsu function changed -> ok (body : bytes) := ok "43".toUTF8
tsu function line (received : redis.Received) -> ok (text : text) := ok s!"order {received.text.getD "?"} has changed\n"
tsu function because (problem : redis.Problem) -> ok (text : text) := ok (problem.text ++ "\n")

/-- Hears what others have changed. -/
tsu part listener -> never
  repeat
    redis.receive channel="orders"
      | ended => finish
      | missed => print text="now read all orders anew\n"; continue
      | got => line; print; continue

/-- Tells the others. -/
tsu part teller -> never
  changed
  redis.publish channel="orders" seconds=5
    | sent => finish
    | refused | unknown => print text="nobody may have heard it\n"; finish

tsu main
  environment name="REDIS_PASSWORD" text=password
    | missing => print text="REDIS_PASSWORD is not set\n"; exit status=2
  here
  listener.spawn
  teller.spawn
  redis.stay
    | closed => exit status=0
    | refused => because; print; exit status=1
```

## When to take it

| | For |
|---|---|
| `postgres.listen` | changes in the database. They are told with the `commit`, so nothing else is needed |
| `rmq` | what must not get lost |
| `redis` | what is told over Redis already, and all that one can read anew if a word of it is lost |

## To hear

- `Server.channels` are heard by their names, and `Server.patterns` are such as `orders.*`. `receive` takes one of these, as it stands there, and waits for the next message, also while there is no connection. If it is not in the server, `receive` waits forever.
- **`missed`: something may be gone.** Read anew what the messages are about. All that is published from now on comes. A program that forgets this outcome does not build. It comes
  - as the first thing, once the channel is heard. So whoever reads only then has done it in the right order: first listen, then read;
  - each time that the connection was broken, as soon as there is a new one. What had come before that is still there, and stands before it;
  - if more waits than `Server.waitMost` (16 MiB for each channel), since nobody takes it. What has waited is thrown away then.

  It is proved that nothing which has come is thrown away without a `missed` in its place (`Box.add_keeps`).
- What one has read may be newer than the message that comes next. So let a message say what has changed, such as the number of an order, and not what is new in it.
- `received` has the `channel`, which is of use with a pattern, and the `body`. `received.text` is the body as a text, if it is one.
- **Each message goes to one task.** If many want it, such as one for each browser, let one task receive, put it into a cell, and the others wait for that with `tsu updateWhen`.
- Everybody who can reach Redis with the right to do so can publish anything. So look at what comes as at anything from outside, and tell no secrets.

## To publish

| | Do others get it? | |
|---|---|---|
| `sent` | those who listen at this moment | Redis has it |
| `refused` | no | for all `seconds` there was no connection, or Redis said no: see `why` |
| `unknown` | nobody knows | the connection broke before the answer, or the time was over |

- It is never published a second time by itself. Do so if it does no harm to hear it twice.
- Redis gives a number of those who got it. It is not shown here, since it counts only those at the same server: in a cluster it can be 0 though somebody got it.
- Change the database first, and publish after the `commit`. If the program ends between the two, nobody is told.
- Many tasks can publish at once, over the same connection.

## The connection

- **`stay` stays connected.** If the connection breaks, or cannot be had, it tries again, first after about one second, later after no more than 30, and not all programs at the same moment. It ends in two ways only:
  - `closed`: somebody has said `leave`.
  - `refused`: there never was a connection, and there will be none, such as with a wrong password (`WRONGPASS`) or a channel that this user must not hear (`NOPERM`). `problem.code` is this word, and empty if something in `Server` cannot be. Whoever was connected once never gives up (`worthwhile_opened`).
- It does not say by itself that it has no connection. `watch` tells you, for your log:

  ```lean
  tsu log connected info "connected to Redis"
  tsu log broken warn "no connection to Redis" (why : text)
  tsu function never -> ok (seen : nat) := ok 0
  tsu part watcher -> never
    never
    repeat
      redis.watch
        | connected => connected; continue
        | broken => broken; continue
        | ended => finish
  ```

- **It only stays with a primary.** When a primary becomes a replica, it keeps its connections. Whoever publishes there gets no error, but only those at the same server hear it. So we ask every `heartbeat` seconds (5) what the server is, and if it is a replica, look for another. Until that is noticed, what one publishes may reach few, though it was `sent`.
- A connection that breaks without a word is noticed the same way: whoever hears nothing for twice the `heartbeat` takes it for broken. It is proved that nothing waits past that moment (`Link.next_waits`, `Link.next_late`).
- `Server.others` has more servers. Each try goes to the next one, until one is the primary.
- A user needs the right to the commands `HELLO`, `SUBSCRIBE`, `PSUBSCRIBE` and `PUBLISH`, as far as they are used, and to the channels.
- A message has at most `Server.messageMost` bytes (1 MiB). If a larger one comes, the connection breaks, and `watch` says so.
- `waitOpen` waits until there is a connection and all channels are heard. `publish` waits for that too. `version` says which Redis it is.
- Without TLS the password goes over the line as it is. So `redis` only goes to this computer, `localhost`, `127.0.0.1` or `::1`.
- **For all other computers** there is `redisTls`, in `public import TsunagiRedis.Tls`, with the same parts. `Server.trust` says whose certificates count, see `trustIn`, and there must be one for `host`.
- There is one connection for each copy of the library. `tsu use redis as second` makes one more.

## A cluster

With `cluster mode` one server of it is enough: what is published at one is heard at all. Messages of `SPUBLISH` are not heard.
