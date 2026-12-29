module
public import TsunagiPostgres
public import TsunagiRabbitmq
/-! What is asked of the database, in plain Lean. There are two tables: `rabbitmq_in` knows which messages were here already, and `rabbitmq_out` has those that are still to be sent. -/

@[expose] public section
namespace Tsunagi.rmqPostgres
open postgres (Db)

/-- Makes the tables, if they are not there. Several programs may do so at the same moment, and then one waits for the other. -/
def tables : Db Unit := do
  let _ ← Db.query sql!"select pg_advisory_xact_lock(7881695254012)"
  let _ ← Db.query sql!"create table if not exists rabbitmq_in (queue text not null, id text not null, at timestamptz not null default now(), primary key (queue, id))"
  let _ ← Db.query sql!"create index if not exists rabbitmq_in_at on rabbitmq_in (at)"
  let _ ← Db.query sql!"create table if not exists rabbitmq_out (no bigint generated always as identity primary key, id text not null, exchange text not null, key text not null, beside bytea not null, body bytea not null, made timestamptz not null default now(), next timestamptz not null default now(), tries int not null default 0, why text, unique (id, exchange, key))"

/-! ## What comes -/

/-- What came of a message, in a plan. -/
inductive Answer
  /-- The work is done. It is kept, and RabbitMQ forgets the message. -/
  | done
  /-- Nobody can ever do it, whoever tries. Nothing is kept, and the message goes to the dead ones. Better say it with `rmqPostgres.never`. -/
  | never (why : String)
  deriving Repr, DecidableEq, Inhabited
/-- What a message brings about. If it is `.failed`, nothing is kept, and the message comes again: after `Queue.failures` times it goes to the dead ones. -/
abbrev Work := Db Answer
/-- Ends the work: nobody can ever do this. -/
def never (why : String) : Work := .undone (.never why)

inductive Outcome
  | done
  /-- It was done before. -/
  | twice
  | never (why : String)
  deriving Repr, DecidableEq, Inhabited
/-- Whether a message is here for the first time. If somebody else is just working on the same one, it waits for the end of that. -/
def first (queue id : String) : Db Bool := return (← Db.change sql!"insert into rabbitmq_in (queue, id) values ({queue}, {id}) on conflict do nothing") > 0
/-- The work, if it was not done before. That it was done is kept together with it, so either both are there or none. -/
def once (queue id : String) (work : Work) : Db Outcome := do
  if id.isEmpty then .undone (.never "it has no id, so nobody can tell whether it was here before") else
  if ← first queue id then
    match ← work with
    | .done => return .done
    | .never why => .undone (.never why)
  else .undone .twice
/-- Forgets which messages were here more than so many days ago, and says how many. One that comes again after that is taken for a new one. -/
def forget (days : Nat) : Db Nat := Db.change sql!"delete from rabbitmq_in where at < now() - {days}::int * interval '1 day'"

/-- **If the database says that a message was here before, nothing of the work is asked of it.** -/
theorem once_twice {σ : Type} (answer : σ → postgres.Sql → Except postgres.Problem postgres.Rows × σ) (s : σ) (queue id : String) (work : Work) (rows : postgres.Rows) (t : σ)
    (h : answer s sql!"insert into rabbitmq_in (queue, id) values ({queue}, {id}) on conflict do nothing" = (.ok rows, t)) (zero : rows.count = 0) (named : id.isEmpty = false) :
    (once queue id work).pretend answer s = (.ok .twice, t) := by
  simp [once, first, Db.change, Db.query, named, bind, pure, Db.bind, Db.pretend, h, zero]

/-! ## What goes -/

/-- The most bytes in the body of a message that waits here. -/
def bodyMost : Nat := 4194304
/-- Puts a message where it waits until RabbitMQ has it. It is there if the rest of the plan is kept, and not otherwise. If the same `id` for the same exchange and key waits there already, that one stays. -/
def put (m : rmq.Message) : Db Unit := do
  if m.id.isEmpty then .failed "a message needs an id"
  if m.body.size > bodyMost then .failed s!"a message that waits in the database has at most {bodyMost} bytes, and this one has {m.body.size}"
  match m.properties with
  | none => .failed "something beside the body of a message is too long"
  | some beside => let _ ← Db.query sql!"insert into rabbitmq_out (id, exchange, key, beside, body) values ({m.id}, {m.exchange}, {m.key}, {beside}, {m.body}) on conflict do nothing"

/-- One that waits. -/
structure Waiting where
  no : Nat
  message : rmq.Message
def waitingIn (row : postgres.Row) : Option Waiting := do
  let beside : ByteArray ← row.get 4
  return ⟨← row.get 0, ← rmq.propertiesAt beside 0 { id := ← row.get 1, exchange := ← row.get 2, key := ← row.get 3, body := ← row.get 5 }⟩
/-- Those that are to be sent now, the oldest first: at most 100, and not more bytes than one answer may have. Until the end of the transaction nobody else gets them. -/
def due : postgres.Sql := sql!"select no, id, exchange, key, beside, body from rabbitmq_out where no in (select no from (select no, row_number() over (order by no) as place, sum(octet_length(body) + octet_length(beside)) over (order by no) as bytes from (select no, beside, body from rabbitmq_out where next <= now() order by no limit 100) a) b where place = 1 or bytes <= {bodyMost}) order by no for update skip locked"
/-- Whether one of `l` is this one. -/
def isIn (l : rmq.Messages) (m : rmq.Message) : Bool := l.any fun x => x.id == m.id && x.exchange == m.exchange && x.key == m.key
def gone (l : List Nat) : postgres.Sql := sql!"delete from rabbitmq_out where no = any({l}::bigint[])"
/-- They are tried again, first after two seconds, later after no more than five minutes. -/
def later (l : List Nat) (why : String) : postgres.Sql := sql!"update rabbitmq_out set tries = tries + 1, next = now() + least(power(2, least(tries + 1, 9)), 300) * interval '1 second', why = {(why.take 1000).toString.replace "\x00" ""} where no = any({l}::bigint[])"

/-- For whoever looks after the program: how many messages wait, since how many seconds the oldest one does, and why the last try with it came to nothing. -/
structure Queued where
  messages : Nat
  seconds : Nat
  why : Option String
  deriving Repr, DecidableEq, Inhabited
def queued : Db Queued := do
  let rows ← Db.all sql!"select count(*) over (), greatest(0, extract(epoch from now() - made))::bigint, why from rabbitmq_out order by no limit 1" fun row => return ⟨← row.get 0, ← row.get 1, ← row.get 2⟩
  return rows.head?.getD ⟨0, 0, none⟩

end Tsunagi.rmqPostgres
