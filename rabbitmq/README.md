# RabbitMQ for Tsunagi

**This is being made: so far one can only send.** Nothing can be received yet, and it does not connect again by itself.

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

## The connection

- `session` connects, says who we are, and comes back when the connection has ended. `closed`: somebody has said `leave`. Say it when nobody sends any more: what has no answer then is `unknown`. `refused`: RabbitMQ has ended it, with a `code`, such as 403 for a wrong password, 530 for a virtual host that is not there, and 320 if it is being stopped. `failed`: it was not to be reached, or the connection broke. It does not connect again by itself yet.
- **A connection that breaks without a word is noticed**, as when a cable is pulled. Both sides say something at least every `heartbeat` seconds (10 if you say nothing, and less if RabbitMQ wants it), and whoever hears nothing for twice as long takes it for broken. It is proved that nothing waits past that moment (`Link.next_waits`, `Link.next_late`).
- `waitOpen` waits until there is a connection, and the exchanges with it. `publish` does that too. `isBlocked` says whether RabbitMQ takes nothing for now, and `version` which one it is.
- Without TLS the password goes over the line as it is. So `rabbitmq` only goes to this computer, `localhost`, `127.0.0.1` or `::1`.
- **For all other computers** there is `rabbitmqTls`, in `public import TsunagiRabbitmq.Tls`, with the same parts. The port is most often 5671. `Server.trust` says whose certificates count, see `trustIn`, and there must be one for `host`. If not, or if the server does no TLS, there is no connection, and nobody hears the password.
- There is one connection for each copy of the library. `tsu use rabbitmq as second` makes one more.
