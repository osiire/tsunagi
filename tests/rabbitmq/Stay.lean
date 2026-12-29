/-! `stay HOST PORT USER PASSWORD OTHERS QUEUE COUNT SIZE PAUSE SECONDS TENTHS`: stays connected, sends COUNT times SIZE messages `m0`, `m1`, ... to the exchange `shop`, with PAUSE milliseconds between, and gives each time SECONDS. Receives from QUEUE meanwhile, if there is one, and works 100 milliseconds on what has the body `slow`. Goes when all is sent and TENTHS of a second are over. OTHERS are ports, with `,` between them. -/
structure Plan where
  queue : String
  count : Nat
  size : Nat
  pause : Nat
  seconds : Nat
  stay : Nat
tsu function begin_ (arguments : texts) -> ok (server : rabbitmq.Server, plan : Plan) | bad := match arguments with
  | [host, port, user, password, others, queue, count, size, pause, seconds, stay] =>
    ok { host, port := port.toNat!, others := ((others.splitOn ",").filterMap (·.toNat?)).map (host, ·), user, password, exchanges := [{ name := "shop" }], queues := if queue == "" then [] else [{ name := queue, bindings := [("shop", "#")], failures := 1000 }], name := "stay", heartbeat := 2 }
      { queue, count := count.toNat!, size := size.toNat!, pause := pause.toNat!, seconds := seconds.toNat!, stay := stay.toNat! * 100 }
  | _ => bad
tsu function queueOf (plan : Plan) -> some (queue : text) | none := if plan.queue == "" then none else some plan.queue
tsu function zero -> ok (round : nat, seen : nat) := ok 0 0
tsu function next (plan : Plan, round : nat) -> more (messages : rabbitmq.Messages, seconds : nat, milliseconds : nat, round : nat) | over (milliseconds : nat) :=
  if round < plan.count then more ((List.range plan.size).map fun i => { exchange := "shop", key := "a", id := s!"m{round * plan.size + i}", body := "x".toUTF8 }) plan.seconds plan.pause (round + 1) else over plan.stay
def names (l : rabbitmq.Messages) : String := ",".intercalate (l.map (·.id))
tsu function sentText (messages : rabbitmq.Messages) -> ok (text : text) := ok s!"accepted {names messages}\n"
tsu function leftText (refused : rabbitmq.Messages, unknown : rabbitmq.Messages, why : text) -> ok (text : text) := ok s!"left refused={names refused} unknown={names unknown} {why}\n"
tsu function brokenText (why : text) -> ok (text : text) := ok s!"broken {why}\n"
tsu function endText (problem : rabbitmq.Problem) -> ok (text : text) := ok s!"ended {problem.code} {problem.text}\n"
tsu function doneText (received : rabbitmq.Received) -> ok (text : text) := ok s!"done {received.message.id}\n"
tsu function goneText (received : rabbitmq.Received) -> ok (text : text) := ok s!"gone {received.message.id}\n"
tsu function work (received : rabbitmq.Received) -> ok (milliseconds : nat) := ok (if received.message.body == "slow".toUTF8 then 100 else 0)

namespace stayer
tsu part watcher -> never
  zero
  repeat
    rabbitmq.watch
      | connected => print text="connected\n"; continue
      | broken => brokenText; print; continue
      | ended => print text="ended\n"; finish
tsu part worker (queue : text) -> never
  repeat
    rabbitmq.receive
      | ended => finish
    work
    afterMilliseconds
    sleepUntil
    rabbitmq.ack
      | ok => doneText; print; continue
      | gone => goneText; print; continue
tsu part sender (plan : Plan) -> never
  zero
  repeat
    next
      | over =>
        afterMilliseconds
        sleepUntil
        rabbitmq.drain seconds=5
          | ok | late => rabbitmq.leave; finish
      | more =>
        rabbitmq.publishAll
          | accepted => sentText; print
          | left => leftText; print
        afterMilliseconds
        sleepUntil
        continue
tsu part stayed (server : rabbitmq.Server) -> never
  rabbitmq.stay
    | closed => print text="closed\n"; afterMilliseconds milliseconds=100; sleepUntil; exit status=0
    | refused => endText; print; exit status=3
tsu part go (server : rabbitmq.Server, plan : Plan) -> never
  split
    | new => watcher
  split
    | new => sender
  queueOf
    | none => stayed
    | some =>
      split
        | new => worker
      stayed
end stayer
tsu use stayer as safeStayer with rabbitmq as rabbitmqTls

tsu function trusting (server : rabbitmq.Server, trust : trust) -> ok (server : rabbitmq.Server) := ok { server with trust := some trust }
tsu function bytesOf (pem : text) -> ok (data : bytes) := ok pem.toUTF8
tsu main
  arguments
    | err => exit status=9
  begin_
    | bad => exit status=9
  environment name="TRUST" text=pem
    | missing => stayer.go
  bytesOf
  trustIn
    | bad => exit status=9
  trusting
  safeStayer.go
