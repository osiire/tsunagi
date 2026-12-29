# RabbitMQ and PostgreSQL together

**In the code it is called `rmqPostgres`**: the package is `tsunagi-rabbitmq-postgres`, and one imports `TsunagiRabbitmqPostgres`.

RabbitMQ gives each message at least once, so it may come twice. And what a program has not sent yet is gone when it ends. This package takes care of both, with two tables in the database of the program:

- **What a message brings about is kept just once**, together with the note that it was here, and only then RabbitMQ hears `ack`.
- **What is to be sent is kept together with the work**, and is taken out only when RabbitMQ has said that it has it.

```toml
[[require]]
name = "tsunagi-rabbitmq-postgres"
git = "https://github.com/osiire/tsunagi"
subDir = "rabbitmq-postgres"
rev = "main"
```

It is newer than `v0.4.0`, so there is no tag with it yet. This brings `tsunagi`, `tsunagi-rabbitmq` and `tsunagi-postgres` along. `../Tsunagi/README.md` says how to write a program.

`../rabbitmq/README.md` says how to connect to RabbitMQ, and `../postgres/README.md` how to ask the database. [`../programs/Stock/Main.lean`](../programs/Stock/Main.lean) is a whole program.

## The work

It is a plan in plain Lean, a `rmqPostgres.Work`, and ends with `.done`:

    def reduce (m : rmq.Message) : rmqPostgres.Work := do
      let some order := orderIn m.body | rmqPostgres.never "this is no order"
      let n ← postgres.Db.change sql!"update stock set count = count - {order.count}::int where item = {order.item}"
      if n == 0 then rmqPostgres.never "there is no such item"
      rmqPostgres.put { exchange := "stock", key := "stock.reduced", id := m.id ++ "/stock", body := ... }
      return .done

And a part that carries it out:

    repeat
      rmq.receive queue="stock"
        | ended => finish
      reducing                              -- a function of yours that makes the `work` of `received`
      repeat
        rmqPostgres.handle seconds=5
          | done | twice => break
          | later | never => complain; break
          | stuck => complain; continue
      continue

| `handle` says | what has happened | the message |
|---|---|---|
| `done` | the work is kept | is done with |
| `twice` | it was here before, and nothing was done | is done with |
| `later` | the plan has `failed`, or the database did not take what was in the message, such as a rule of a table that it breaks | comes again, and is with the dead ones after `Queue.failures` times |
| `never` | the plan said `rmqPostgres.never`, or the message has no `id` | is with the dead ones |
| `stuck` | the database is not to be had, or something is wrong that has nothing to do with this message, such as a table that is not there | **is still in your hands**: say `handle` again |

- **`stuck` does not give the message back.** It would come again at once, and after 20 times it would be with the dead ones, and all others with it, only since the database was away for a moment. A program that forgets the message there does not build.
- **To say it again is always right**, also if nobody knows whether the work was kept (`unknown` at the `commit`): if it was, it is `twice` now.
- If two have the same message at once, one waits for the other.
- **Only what is in the database counts once.** What the plan cannot take back, such as an e-mail, does not belong here. `put` a message for it, and let somebody else do that.
- `.undone .done` means that nothing is kept, and the message is done with all the same.
- If those who send do not give an `id`, but the body has something that is only there once, put that into `received.message.id` before `handle`.

## What is to be sent

`rmqPostgres.put message` is a part of a plan, in `handle` or in any other. The message is there if the plan is kept, and not otherwise. A task of its own sends what waits:

    repeat
      rmqPostgres.sendNext seconds=10
        | sent => continue
        | trouble => complain; continue
        | ended => finish

- It looks every half second, and at once after `handle`. After another plan with `put` say `rmqPostgres.wake`, if half a second is too long.
- If the program ends between the answer of RabbitMQ and the note of it, the message is sent once more, **with the same `id`**. So whoever receives it must look at that, as `handle` does.
- What RabbitMQ does not accept stays there, and is tried again after 2 seconds, then 4, up to five minutes. The others do not wait for it.
- Several copies of the program can do this at once. The order is not kept.
- `rmqPostgres.queued` is a plan that says how many wait, how old the first one is, and why it did not go. **Look at it from time to time**: if it grows, something is wrong.

This is only for what must not get lost. For all else, `rmq.publish` is enough.

## The tables

`rmqPostgres.tables` is a plan that makes them, if they are not there. If the program may not make tables, somebody else does it with this:

```sql
create table rabbitmq_in (queue text not null, id text not null, at timestamptz not null default now(), primary key (queue, id));
create index rabbitmq_in_at on rabbitmq_in (at);
create table rabbitmq_out (no bigint generated always as identity primary key, id text not null, exchange text not null, key text not null,
  beside bytea not null, body bytea not null, made timestamptz not null default now(), next timestamptz not null default now(),
  tries int not null default 0, why text, unique (id, exchange, key));
```

- **`rabbitmq_in` grows with each message.** `rmqPostgres.forget days` is a plan that takes out what is older, for example once each night (`tsu schedule`). Keep them longer than a message can lie somewhere, also with the dead ones, from where somebody may send it again.
- Each `sendNext` takes one connection of the pool while it sends, and each `handle` one while it works. So the pool needs as many as there are workers, and one more.

## Over TLS

`public import TsunagiRabbitmqPostgres.Tls` brings `rmqPostgresTls`, for `postgresTls` and `rmqTls`. If only one of the two is on another computer, make your own, such as

    tsu use rmqPostgres as rmqPostgresHalf with rmq as rmqTls

What is missing is in `../LIMITS.md`.
