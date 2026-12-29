# RabbitMQ for Tsunagi

**In the code it is called `rmq`**: the package is `tsunagi-rabbitmq`, one imports `TsunagiRabbitmq`, and then there is `rmq.publish`, `rmq.receive` and so on.

For messages that must not get lost. One can send and receive, and it connects again by itself. If a message may count only once, or must not get lost before it is sent, see also [`../rabbitmq-postgres/`](../rabbitmq-postgres/README.md).

```toml
[[require]]
name = "tsunagi-rabbitmq"
git = "https://github.com/osiire/tsunagi"
subDir = "rabbitmq"
rev = "main"
```

It is newer than `v0.4.0`, so there is no tag with it yet. This brings `tsunagi` along. `../Tsunagi/README.md` says how to write a program.

It speaks AMQP 0-9-1 with RabbitMQ 4 itself, without a library in C, so all that is open is known to Tsunagi. One task has the connection, and all others send over it:

```lean
module
public import Tsunagi
public import Tsunagi.Data.Json
public import TsunagiRabbitmq
public section
open Tsunagi

tsu function here (password : text) -> ok (server : rmq.Server) :=
  ok { host := "127.0.0.1", port := 5672, user := "app", password, name := "shop", exchanges := [{ name := "orders" }] }
tsu function accepted (id : text) -> ok (message : rmq.Message) :=
  ok { exchange := "orders", key := "order.accepted", id, contentType := "application/json", body := (json.Value.object [("id", id)]).line.toUTF8 }
tsu function line (why : text) -> ok (text : text) := ok (why ++ "\n")
tsu function because (problem : rmq.Problem) -> ok (text : text) := ok s!"{problem.code} {problem.text}\n"

/-- What the program is there for. -/
tsu part work -> never
  accepted id="order-43"
  rmq.publish seconds=10
    | accepted => rmq.leave; finish
    | refused => line; print; rmq.leave; finish
    | unknown => line; print; rmq.leave; finish

tsu main
  environment name="RABBITMQ_PASSWORD" text=password
    | missing => print text="RABBITMQ_PASSWORD is not set\n"; exit status=2
  here
  split
    | new => work
  rmq.stay
    | closed => exit status=0
    | refused => because; print; exit status=1
```

## To send

- **`publish` waits until RabbitMQ has said that it has the message**: then it is on its disk, if a durable queue got it, and in a cluster with quorum queues on most of the computers. A program that forgets one of the three outcomes does not build.

  | | Is it there? | What to do |
  |---|---|---|
  | `accepted` | yes | |
  | `refused` | no, or RabbitMQ does not answer for it | send it again, or look at `why` |
  | `unknown` | nobody knows, as when the time was over before the answer | send it again: it may then be there twice |

- **`id` must be said.** It stays the same when a message is sent again, and no other message may have it. Only by this can the other side know that it has seen it already.
- `publishAll` sends a list of messages at once, and waits for all of them together, which is much faster than one after the other. `left` gives those that were not accepted, as `refused` and `unknown`: send both again.
- **If the connection breaks before the answer, `publish` sends the message again** as soon as `stay` has a new one, with the same `id`. It may then be there twice. This does not happen if RabbitMQ has closed the connection because of something it did not like: that is `unknown` at once.
- `seconds` is for all of it. If there is no connection yet, or RabbitMQ takes nothing for now, such as with a full disk, it waits as long. What was never sent is `refused` and not `unknown`. So give it more seconds than RabbitMQ needs to start again, and keep what is `left` somewhere, since it is gone when the program ends. **To lose nothing, put it into the database first**: `../rabbitmq-postgres/README.md` does that.
- **Exchanges** stand in `Server.exchanges`. They are made each time that we connect, if they are not there, and RabbitMQ keeps them. `kind` is `topic` if you say nothing. If there is one of another kind, there is no connection, and `session` says `refused` with 406. With `make := false` it belongs to somebody else: if it is not there, that is 404. A message for one that is not in the list is refused here, since RabbitMQ would close the channel, and all others would lose it too.
- **If no queue is bound to the exchange, the message is gone, and RabbitMQ still says `accepted`.** Whoever wants to receive it must have been there once before, so that its queue is there.
- Many tasks can send at once, over the same connection. All messages are written to the disk (`delivery-mode` 2). None has more than `Server.messageMost` bytes, 16 MiB, which is also what RabbitMQ allows if nobody has changed it.

## To receive

The queue stands in the server, beside its exchange:

```lean
tsu function here (password : text) -> ok (server : rmq.Server) :=
  ok { host := "127.0.0.1", port := 5672, user := "app", password, name := "mail",
       exchanges := [{ name := "orders" }],
       queues := [{ name := "mail", bindings := [("orders", "order.*")], retryAfter := 5 }] }

tsu part worker -> never
  repeat
    rmq.receive queue="mail"
      | ended => finish
    sendMail
      | ok =>
        rmq.ack
          | ok | gone => continue
      | later =>
        rmq.nack
          | ok | gone => continue
      | nonsense =>
        rmq.reject
          | ok | gone => continue
```

- **Whoever takes a message must say what became of it, just once.** A program that forgets it on some way, or says it twice, does not build. Nothing is ever said by itself.

  | | |
  |---|---|
  | `ack` | the work is done, and RabbitMQ forgets the message |
  | `nack` | it did not work now: somebody gets it again, after `failures` times (20) it goes to the dead ones |
  | `reject` | nobody can ever use it: it goes to the dead ones at once |

- **Say `ack` only when all that came of the message is kept**, such as after the `commit`. That one says something is checked, but not that it is true, or that it is not too early.
- **A message can come twice**, but none is lost: if the program is killed or the connection breaks before RabbitMQ has heard the `ack`, somebody gets it again. `gone` says that this has happened, but it can also happen after `ok`. So look whether `message.id` was there before; `../rabbitmq-postgres/README.md` does that with PostgreSQL. `again` does not help with that: it is `true` also if nobody has done the work, and `false` if the message was sent twice.
- `receive` waits for the next message. As many tasks as call it work at once. RabbitMQ sends us no more than `atOnce` (20) that we have not said anything about.
- **To stop**, say `drain`, then `leave`. `receive` then says `ended`, what nobody has begun goes back at once, and `drain` waits for the rest.
- If a message is worked on for more than 30 minutes, RabbitMQ takes it back and gives us nothing more from the queue. Then `session` says `refused` with code 0, as when somebody removes the queue.

**The queues** in `Server.queues` are made each time that we connect, if they are not there:

- It is a quorum queue: it is on the disk, and in a cluster on several computers.
- The dead ones go to a queue of their own, `mail.dead` if you say nothing else. It is made too, and nothing leaves it by itself. **Somebody has to look into it.** RabbitMQ only lets a message go when the other queue has it (`at-least-once`).
- With `retryAfter` a message waits so many seconds after a `nack`, then twice as long, and so on, up to `retryMost`. If you say nothing, it comes again at once, and if a database is away for a moment, all 20 times are soon used up. It needs RabbitMQ 4.3: with an older one there is no connection, since that one would not wait and say nothing.
- **If a queue is there and was made in another way, there is no connection**, and `session` says `refused` with 406. It is never removed or changed, since there may be messages in it. This is also so if you change `failures` or `retryAfter` later.
- A binding that you take out of the list stays in RabbitMQ until somebody removes it.
- With `make := false` the queue belongs to somebody else. We only look whether it is there: if not, that is 404. Whether its messages are on the disk is then not checked.

## The connection

- **`stay` stays connected.** If the connection breaks, or cannot be had, it tries again, first after about one second, later after no more than 30, and not all programs at the same moment. Each time the exchanges and queues are made again, if they are not there. It ends in two ways only:
  - `closed`: somebody has said `leave`.
  - `refused`: there never was a connection, and there will be none, such as with a wrong password (403), a queue that was made in another way (406), or something in `Server` that cannot be (0). **Whoever was connected once never gives up** (`worthwhile_opened`).
- **It does not say by itself that it has no connection.** `watch` tells you, for your log:

  ```lean
  tsu log connected info "connected to RabbitMQ"
  tsu log broken warn "no connection to RabbitMQ" (why : text)
  tsu function never -> ok (seen : nat) := ok 0
  tsu part watcher -> never
    never
    repeat
      rmq.watch
        | connected => connected; continue
        | broken => broken; continue
        | ended => finish
  ```

  A server that is not there, a wrong name and a certificate that nobody trusts are `broken`, and it goes on to try, also at the start.
- `Server.others` has more servers, such as the other computers of a cluster. Each try goes to the next one.
- `session` is one connection only, and comes back when it has ended. `closed`: somebody has said `leave`. Say it when nobody sends any more: what has no answer then is `unknown`. `refused`: RabbitMQ has ended it, with a `code`, such as 403 for a wrong password, 530 for a virtual host that is not there, 320 if it is being stopped, and 0 if it gives us nothing more from a queue. `failed`: it was not to be reached, or the connection broke.
- **A connection that breaks without a word is noticed**, as when a cable is pulled. Both sides say something at least every `heartbeat` seconds (10 if you say nothing, and less if RabbitMQ wants it), and whoever hears nothing for twice as long takes it for broken. It is proved that nothing waits past that moment (`Link.next_waits`, `Link.next_late`).
- `waitOpen` waits until there is a connection, and the exchanges and queues with it. `publish` does that too. `isBlocked` says whether RabbitMQ takes nothing for now, and `version` which one it is.
- Without TLS the password goes over the line as it is. So `rmq` only goes to this computer, `localhost`, `127.0.0.1` or `::1`.
- **For all other computers** there is `rmqTls`, in `public import TsunagiRabbitmq.Tls`, with the same parts. The port is most often 5671. `Server.trust` says whose certificates count, see `trustIn`, and there must be one for `host`. If not, or if the server does no TLS, there is no connection, and nobody hears the password.
- There is one connection for each copy of the library. `tsu use rmq as second` makes one more.
