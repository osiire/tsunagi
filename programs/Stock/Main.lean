module
public import Tsunagi.Log
public import Tsunagi.Data.Json
public import Tsunagi.Data.ReadJson
public import TsunagiRabbitmqPostgres
/-! Takes what is ordered out of the stock. An order comes from RabbitMQ, such as `{"item": "pen", "count": 2}` with the key `order.accepted` over the exchange `orders`. The stock is in PostgreSQL, in the table `stock`. When something was taken, `stock.reduced` goes to the exchange `stock`.

**Each order counts just once**, also if it comes twice, and whatever is killed meanwhile. To see that is what this program is for: see `../../rabbitmq-postgres/README.md`.

`DATABASE`, `PGUSER`, `PGDATABASE` and `PGPASSWORD` say where the database is, and `RABBITMQ_PORT`, `RABBITMQ_USER` and `RABBITMQ_PASSWORD` where RabbitMQ, on this computer. -/

public section
open Tsunagi

/-! ## The work, in plain Lean -/

def tables : postgres.Db Nat := do
  rmqPostgres.tables
  postgres.Db.change sql!"create table if not exists stock (item text primary key, count int not null check (count >= 0))"

structure Order where
  item : String
  count : Nat
def orderIn (body : ByteArray) : Option Order := do
  let j ← json.readBytes body
  let count ← (← j.field "count").asInt
  -- Less than none would put something into the stock.
  if count < 1 then none
  return ⟨← (← j.field "item").asText, count.toNat⟩

/-- What an order brings about: less in the stock, and a message about it. Both are kept together, or none. -/
def reduce (m : rmq.Message) : rmqPostgres.Work := do
  let some order := orderIn m.body | rmqPostgres.never "this is no order"
  let some left ← postgres.Db.one? sql!"update stock set count = count - {order.count}::int where item = {order.item} returning count" (·.get (α := Nat) 0) | rmqPostgres.never "there is no such item"
  rmqPostgres.put { exchange := "stock", key := "stock.reduced", id := m.id ++ "/stock", contentType := "application/json", body := (json.Value.object [("item", order.item), ("left", left)]).line.toUTF8 }
  return .done

/-! ## Who carries it out -/

tsu plans setting of nat
tsu function tablesPlan -> ok (plan : setting.Plan) := ok tables
tsu function reducing (received : rmq.Received) -> ok (work : rmqPostgres.Work) := ok (reduce received.message)
tsu function never_ -> ok (seen : nat) := ok 0
def serverOf (port user password : String) : Option rmq.Server := do
  return { host := "127.0.0.1", port := ← port.toNat?, user, password, name := "stock", exchanges := [{ name := "orders" }, { name := "stock" }], queues := [{ name := "stock", bindings := [("orders", "order.accepted")] }] }
tsu function serverAt (port : text, user : text, password : text) -> ok (server : rmq.Server) | bad := match serverOf port user password with | some s => ok s | none => bad
tsu function because (problem : rmq.Problem) -> ok (why : text) := ok s!"{problem.code} {problem.text}"
tsu function whyOf (problem : postgres.Problem) -> ok (why : text) := ok problem.safeText
tsu function idOf (received : rmq.Received) -> ok (id : text) := ok received.message.id

namespace stock
tsu log reduced info "taken out of the stock" (id : text)
tsu log twice info "this order was here before" (id : text)
tsu log later warn "this order comes again" (id : text, why : text)
tsu log never error "nobody can use this order" (id : text, why : text)
tsu log stuck warn "the database is not to be had, so it waits" (why : text)
tsu log sent info "sent" (messages : nat)
tsu log trouble warn "not sent yet" (why : text)
tsu log connected info "connected to RabbitMQ"
tsu log broken warn "no connection to RabbitMQ" (why : text)
tsu log unset error "these must be set: RABBITMQ_PORT, RABBITMQ_USER, RABBITMQ_PASSWORD"
tsu log failed error "it cannot begin" (why : text)
tsu log unfinished warn "not all was done in time, so it comes again" (messages : nat)
end stock

tsu part worker -> never
  repeat
    rmq.receive queue="stock"
      | ended => finish
    idOf
    reducing
    repeat
      rmqPostgres.handle seconds=5
        | done => stock.reduced; break
        | twice => stock.twice; break
        | later => stock.later; break
        | never => stock.never; break
        | stuck => stock.stuck; continue
    continue
tsu function first -> ok (left : nat) := ok 8
tsu function next (left : nat) -> more (left : nat) | none := if left == 0 then none else more (left - 1)
tsu part sender -> never
  repeat
    rmqPostgres.sendNext seconds=10
      | sent => stock.sent; continue
      | trouble => stock.trouble; continue
      | ended => finish
tsu part watcher -> never
  never_
  repeat
    rmq.watch
      | connected => stock.connected; continue
      | broken => stock.broken; continue
      | ended => finish
/-- At Ctrl-C and SIGTERM it takes no more orders, and ends those that it has. -/
tsu part untilStopped -> never
  openSignals
    | err => log.exit status=1
  repeat
    after seconds=3600
    waitRead conn=signals
      | timeout => continue
      | err => close it=signals; log.exit status=1
    nextSignal
      | again | reload => continue
      | err => close it=signals; log.exit status=1
      | stop => close it=signals
    rmq.drain seconds=8
      | ok => rmq.leave; finish
      | late => stock.unfinished; rmq.leave; finish

tsu logged main (outside : outside)
  environment name="RABBITMQ_PORT" text=port
    | missing => stock.unset; log.exit status=2
  environment name="RABBITMQ_USER" text=user
    | missing => stock.unset; log.exit status=2
  environment name="RABBITMQ_PASSWORD" text=password
    | missing => stock.unset; log.exit status=2
  serverAt
    | bad => stock.unset; log.exit status=2
  split
    | new => untilStopped
  -- One for each worker, and one for the sender.
  postgresSettings.setUp most=9 answer=16777216
    | failed => stock.failed; log.exit status=2
  tablesPlan
  setting.poolRun seconds=10
    | none | lost | unknown | failed => stock.failed; log.exit status=1
    | refused => whyOf; stock.failed; log.exit status=1
  split
    | new => watcher
  split
    | new => sender
  -- Eight orders at once.
  first
  repeat
    next
      | none => break
      | more =>
        split
          | new => worker
        continue
  rmq.stay
    | closed => log.exit status=0
    | refused => because; stock.failed; log.exit status=1
