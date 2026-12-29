/-! `take HOST PORT USER PASSWORD QUEUES WORKERS TENTHS DRAIN`: receives messages for so many tenths of a second, with so many tasks for each queue, then drains for at most DRAIN seconds. QUEUES are `NAME:ATONCE:FAILURES:yes:KEY` and perhaps `:RETRYAFTER` with `,` between them, bound to the exchange `shop`; `no` is for one that is not made. The body of a message says what becomes of it, such as `200 nack`, after so many milliseconds. -/
abbrev Queues := List String
def queueIn (s : String) : rabbitmq.Queue := match s.splitOn ":" with
  | name :: most :: failures :: make :: key :: rest => { name, retryAfter := (rest.head?.bind (·.toNat?)).getD 0, atOnce := most.toNat!, failures := failures.toNat!, make := make == "yes", bindings := if key == "" then [] else if key == "nowhere" then [("nowhere", key)] else [("shop", key)] }
  | _ => { name := s }
tsu function begin_ (arguments : texts) -> ok (server : rabbitmq.Server, queues : Queues, workers : nat, stay : nat, seconds : nat) | bad := match arguments with
  | [host, port, user, password, queues, workers, stay, seconds] =>
    let queues := (queues.splitOn ",").map queueIn
    ok { host, port := port.toNat!, user, password, exchanges := [{ name := "shop" }], queues, name := "take", heartbeat := 5 } (queues.flatMap fun q => List.replicate workers.toNat! q.name) workers.toNat! (stay.toNat! * 100) seconds.toNat!
  | _ => bad
tsu function nextQueue (queues : Queues) -> more (queue : text, queues : Queues) | none := match queues with | [] => none | q :: rest => more q rest
def headerText : rabbitmq.Value → String | .text s => s | .int n => toString n | .bool b => toString b | _ => "?"
tsu function gotText (received : rabbitmq.Received) -> ok (text : text) :=
  let m := received.message
  let beside := [m.contentType, m.encoding, m.correlation, m.replyTo, m.kind, m.time.elim "" toString, ",".intercalate (m.headers.map fun (n, v) => n ++ "=" ++ headerText v)]
  ok s!"got {m.id} {received.queue} {m.exchange} {m.key} {if received.again then "again" else "new"} {received.failures} {m.body.size} {if beside.all (·.isEmpty) then "" else "|".intercalate beside}\n"
tsu function order (received : rabbitmq.Received) -> ok (milliseconds : nat) := ok (((String.fromUTF8? received.message.body).bind fun s => (s.splitOn " ").head?.bind (·.toNat?)).getD 0)
tsu function verdict (received : rabbitmq.Received) -> ack | nack | reject := let b := received.message.body; let b := b.extract (b.size - 5) b.size
  if b == " nack".toUTF8 then nack else if b == "eject".toUTF8 then reject else ack
tsu function said (received : rabbitmq.Received) -> ok (text : text) := ok s!"said {received.message.id}\n"
tsu function lost (received : rabbitmq.Received) -> ok (text : text) := ok s!"gone {received.message.id}\n"
tsu function lateText (messages : nat) -> ok (text : text) := ok s!"late {messages}\n"
tsu function endText (problem : rabbitmq.Problem) -> ok (text : text) := ok s!"ended {problem.code} {problem.text}\n"
tsu function failedText (why : text) -> ok (text : text) := ok s!"failed {why}\n"

namespace taker
tsu part one (delivery : rabbitmq.delivery, received : rabbitmq.Received) -> ok | gone
  verdict
    | ack =>
      rabbitmq.ack
        | gone => return gone
      return ok
    | nack =>
      rabbitmq.nack
        | gone => return gone
      return ok
    | reject =>
      rabbitmq.reject
        | gone => return gone
      return ok
tsu part worker (queue : text) -> never
  repeat
    rabbitmq.receive
      | ended => finish
    gotText
    print
    order
    afterMilliseconds
    sleepUntil
    one
      | ok => said; print; continue
      | gone => lost; print; continue
tsu part ending (stay : nat, seconds : nat) -> never
  rabbitmq.waitOpen seconds=30
    | late => finish
  afterMilliseconds milliseconds=stay
  sleepUntil
  rabbitmq.drain
    | ok => print text="drained\n"; rabbitmq.leave; finish
    | late => lateText; print; rabbitmq.leave; finish
tsu part go (server : rabbitmq.Server, queues : Queues, stay : nat, seconds : nat) -> never
  repeat
    nextQueue
      | none => break
      | more =>
        split
          | new => worker
        continue
  split
    | new => ending
  rabbitmq.session
    | closed => print text="closed\n"; exit status=0
    | refused => endText; print; exit status=3
    | failed => failedText; print; afterMilliseconds milliseconds=300; sleepUntil; exit status=4
end taker
tsu use taker as safeTaker with rabbitmq as rabbitmqTls

tsu function trusting (server : rabbitmq.Server, trust : trust) -> ok (server : rabbitmq.Server) := ok { server with trust := some trust }
tsu function bytesOf (pem : text) -> ok (data : bytes) := ok pem.toUTF8
tsu main
  arguments
    | err => exit status=9
  begin_
    | bad => exit status=9
  environment name="TRUST" text=pem
    | missing => taker.go
  bytesOf
  trustIn
    | bad => exit status=9
  trusting
  safeTaker.go
