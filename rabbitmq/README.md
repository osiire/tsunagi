# RabbitMQ for Tsunagi

**This is being made.** One can send and receive, but it does not connect again by itself yet.

It speaks AMQP 0-9-1 with RabbitMQ 4 itself, without a library in C, so all that is open is known to Tsunagi. One task has the connection, and all others send over it:

```lean
module
public import Tsunagi
public import Tsunagi.Data.Json
public import TsunagiRabbitmq
public section
open Tsunagi

tsu function here (password : text) -> ok (server : rabbitmq.Server) :=
  ok { host := "127.0.0.1", port := 5672, user := "app", password, name := "shop", exchanges := [{ name := "orders" }] }
tsu function accepted (id : text) -> ok (message : rabbitmq.Message) :=
  ok { exchange := "orders", key := "order.accepted", id, contentType := "application/json", body := (json.Value.object [("id", id)]).line.toUTF8 }
tsu function line (why : text) -> ok (text : text) := ok (why ++ "\n")
tsu function because (problem : rabbitmq.Problem) -> ok (text : text) := ok s!"{problem.code} {problem.text}\n"

/-- What the program is there for. -/
tsu part work -> never
  accepted id="order-43"
  rabbitmq.publish seconds=10
    | accepted => rabbitmq.leave; finish
    | refused => line; print; rabbitmq.leave; finish
    | unknown => line; print; rabbitmq.leave; finish

tsu main
  environment name="RABBITMQ_PASSWORD" text=password
    | missing => print text="RABBITMQ_PASSWORD is not set\n"; exit status=2
  here
  split
    | new => work
  rabbitmq.session
    | closed => exit status=0
    | refused => because; print; exit status=1
    | failed => line; print; exit status=1
```

## To send

- **`publish` waits until RabbitMQ has said that it has the message**: then it is on its disk, if a durable queue got it, and in a cluster with quorum queues on most of the computers. A program that forgets one of the three outcomes does not build.

  | | Is it there? | What to do |
  |---|---|---|
  | `accepted` | yes | |
  | `refused` | no, or RabbitMQ does not answer for it | send it again, or look at `why` |
  | `unknown` | nobody knows, as when the connection broke before the answer | send it again: it may then be there twice |

- **`id` must be said.** It stays the same when a message is sent again, and no other message may have it. Only by this can the other side know that it has seen it already.
- `publishAll` sends a list of messages at once, and waits for all of them together, which is much faster than one after the other. `left` gives those that were not accepted, as `refused` and `unknown`: send both again.
- `seconds` is for all of it. If there is no connection yet, or RabbitMQ takes nothing for now, such as with a full disk, it waits as long. What was never sent is `refused` and not `unknown`.
- **Exchanges** stand in `Server.exchanges`. They are made each time that we connect, if they are not there, and RabbitMQ keeps them. `kind` is `topic` if you say nothing. If there is one of another kind, there is no connection, and `session` says `refused` with 406. With `make := false` it belongs to somebody else: if it is not there, that is 404. A message for one that is not in the list is refused here, since RabbitMQ would close the channel, and all others would lose it too.
- **If no queue is bound to the exchange, the message is gone, and RabbitMQ still says `accepted`.** Whoever wants to receive it must have been there once before, so that its queue is there.
- Many tasks can send at once, over the same connection. All messages are written to the disk (`delivery-mode` 2). None has more than `Server.messageMost` bytes, 16 MiB, which is also what RabbitMQ allows if nobody has changed it.

## To receive

The queue stands in the server, beside its exchange:

```lean
tsu function here (password : text) -> ok (server : rabbitmq.Server) :=
  ok { host := "127.0.0.1", port := 5672, user := "app", password, name := "mail",
       exchanges := [{ name := "orders" }],
       queues := [{ name := "mail", bindings := [("orders", "order.*")], retryAfter := 5 }] }

tsu part worker -> never
  repeat
    rabbitmq.receive queue="mail"
      | ended => finish
    sendMail
      | ok =>
        rabbitmq.ack
          | ok | gone => continue
      | later =>
        rabbitmq.nack
          | ok | gone => continue
      | nonsense =>
        rabbitmq.reject
          | ok | gone => continue
```

- **Whoever takes a message must say what became of it, just once.** A program that forgets it on some way, or says it twice, does not build. Nothing is ever said by itself.

  | | |
  |---|---|
  | `ack` | the work is done, and RabbitMQ forgets the message |
  | `nack` | it did not work now: somebody gets it again, after `failures` times (20) it goes to the dead ones |
  | `reject` | nobody can ever use it: it goes to the dead ones at once |

- **Say `ack` only when all that came of the message is kept**, such as after the `commit`. That one says something is checked, but not that it is true, or that it is not too early.
- **A message can come twice**, but none is lost: if the program is killed or the connection breaks before RabbitMQ has heard the `ack`, somebody gets it again. `gone` says that this has happened, but it can also happen after `ok`. So look whether `message.id` was there before. `again` does not help with that: it is `true` also if nobody has done the work, and `false` if the message was sent twice.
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

- `session` connects, says who we are, and comes back when the connection has ended. `closed`: somebody has said `leave`. Say it when nobody sends any more: what has no answer then is `unknown`. `refused`: RabbitMQ has ended it, with a `code`, such as 403 for a wrong password, 530 for a virtual host that is not there, 320 if it is being stopped, and 0 if it gives us nothing more from a queue. `failed`: it was not to be reached, or the connection broke. It does not connect again by itself yet.
- **A connection that breaks without a word is noticed**, as when a cable is pulled. Both sides say something at least every `heartbeat` seconds (10 if you say nothing, and less if RabbitMQ wants it), and whoever hears nothing for twice as long takes it for broken. It is proved that nothing waits past that moment (`Link.next_waits`, `Link.next_late`).
- `waitOpen` waits until there is a connection, and the exchanges and queues with it. `publish` does that too. `isBlocked` says whether RabbitMQ takes nothing for now, and `version` which one it is.
- Without TLS the password goes over the line as it is. So `rabbitmq` only goes to this computer, `localhost`, `127.0.0.1` or `::1`.
- **For all other computers** there is `rabbitmqTls`, in `public import TsunagiRabbitmq.Tls`, with the same parts. The port is most often 5671. `Server.trust` says whose certificates count, see `trustIn`, and there must be one for `host`. If not, or if the server does no TLS, there is no connection, and nobody hears the password.
- There is one connection for each copy of the library. `tsu use rabbitmq as second` makes one more.
