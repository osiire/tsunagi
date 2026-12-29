# RabbitMQ for Tsunagi

**This is being made: so far there is only the connection.** Nothing can be sent or received yet.

It speaks AMQP 0-9-1 with RabbitMQ 4 itself, without a library in C, so all that is open is known to Tsunagi. One task has the connection, and keeps it until it ends:

```lean
module
public import Tsunagi
public import TsunagiRabbitmq
public section
open Tsunagi

tsu function here (password : text) -> ok (server : rabbitmq.Server) :=
  ok { host := "127.0.0.1", port := 5672, user := "app", password, name := "shop" }
tsu function line (why : text) -> ok (text : text) := ok (why ++ "\n")
tsu function because (problem : rabbitmq.Problem) -> ok (text : text) := ok s!"{problem.code} {problem.text}\n"

/-- What the program is there for. -/
tsu part work -> never
  rabbitmq.waitOpen seconds=30
    | late => finish
  rabbitmq.version
  line why=version
  print
  rabbitmq.leave
  finish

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

- `session` connects, says who we are, and comes back when the connection has ended. `closed`: somebody has said `leave`. `refused`: RabbitMQ has ended it, with a `code`, such as 403 for a wrong password, 530 for a virtual host that is not there, and 320 if it is being stopped. `failed`: it was not to be reached, or the connection broke. It does not connect again by itself yet.
- **A connection that breaks without a word is noticed**, as when a cable is pulled. Both sides say something at least every `heartbeat` seconds (10 if you say nothing, and less if RabbitMQ wants it), and whoever hears nothing for twice as long takes it for broken. It is proved that nothing waits past that moment (`Link.next_waits`, `Link.next_late`).
- `waitOpen` waits until there is a connection, `isBlocked` says whether RabbitMQ takes nothing for now, such as with a full disk, and `version` which one it is.
- Without TLS the password goes over the line as it is. So `rabbitmq` only goes to this computer, `localhost`, `127.0.0.1` or `::1`.
- **For all other computers** there is `rabbitmqTls`, in `public import TsunagiRabbitmq.Tls`, with the same parts. The port is most often 5671. `Server.trust` says whose certificates count, see `trustIn`, and there must be one for `host`. If not, or if the server does no TLS, there is no connection, and nobody hears the password.
- There is one connection for each copy of the library. `tsu use rabbitmq as second` makes one more.
