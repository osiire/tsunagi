/-! `send HOST PORT USER PASSWORD EXCHANGES SECONDS STEP...`: does the steps one after the other, and says what became of them. EXCHANGES are `NAME:KIND:yes` with `,` between them; `no` is for one that is not made. A step has tabs between its parts. -/
abbrev Steps := List String
tsu cell steps : Steps := []
tsu cell finished : Bool := false
tsu cell working : nat := 0
def exchangeIn (s : String) : rabbitmq.Exchange := match s.splitOn ":" with | [name, kind, make] => { name, kind, make := make == "yes" } | _ => { name := s }
tsu function begin_ (arguments : texts) -> ok (server : rabbitmq.Server, seconds : nat) | bad writes steps := match arguments with
  | host :: port :: user :: password :: exchanges :: seconds :: rest => ok { host, port := port.toNat!, user, password, exchanges := (exchanges.splitOn ",").filter (· != "") |>.map exchangeIn, name := "send", heartbeat := 5 } seconds.toNat! rest
  | _ => bad steps
def bodyOf (size : Nat) : ByteArray := ⟨(Array.range size).map fun i => (i % 251).toUInt8⟩
def manyOf (exchange key name : String) (count size from_ : Nat) : rabbitmq.Messages := let body := bodyOf size; (List.range count).map fun i => { exchange, key, id := s!"{name}{from_ + i}", body }
tsu function next -> one (message : rabbitmq.Message) | many (messages : rabbitmq.Messages) | flood (count : nat) | tasks (tasks : nat, count : nat) | pause (milliseconds : nat) | done writes steps := match steps with
  | [] => done []
  | s :: rest => match s.splitOn "\t" with
    | ["one", exchange, key, id, body] => one { exchange, key, id, body := body.toUTF8 } rest
    | ["full", exchange, key, id] => one { exchange, key, id, body := "{}".toUTF8, contentType := "application/json", kind := "order.accepted", correlation := "c1", replyTo := "back", time := some 1798333200, headers := [("text", "ü"), ("yes", true), ("less", .int (-5)), ("list", .list [1, "a"]), ("inside", .table [("x", 1)])] } rest
    | ["many", exchange, key, name, count, size] => many (manyOf exchange key name count.toNat! size.toNat! 0) rest
    | ["flood", count] => flood count.toNat! rest
    | ["tasks", tasks_, count] => tasks tasks_.toNat! count.toNat! rest
    | ["pause", n] => pause n.toNat! rest
    | _ => done []
tsu function floodOf (count : nat, round : nat) -> ok (messages : rabbitmq.Messages, round : nat) := ok (manyOf "shop" "a.b" "f" count 200 (count * round)) (round + 1)
def names (l : rabbitmq.Messages) : String := ",".intercalate (l.map (·.id))
tsu function leftText (refused : rabbitmq.Messages, unknown : rabbitmq.Messages, why : text) -> ok (text : text) := ok s!"left refused={names refused} unknown={names unknown} {why}\n"
tsu function roundText (round : nat) -> ok (text : text) := ok s!"round {round}\n"
tsu function refusedText (why : text) -> ok (text : text) := ok s!"refused {why}\n"
tsu function unknownText (why : text) -> ok (text : text) := ok s!"unknown {why}\n"
tsu function endText (problem : rabbitmq.Problem) -> ok (text : text) := ok s!"ended {problem.code} {problem.text}\n"
tsu function failedText (why : text) -> ok (text : text) := ok s!"failed {why}\n"
tsu function zero -> ok (round : nat) := ok 0
tsu function add (tasks : nat) -> ok writes working := ok tasks
tsu function less -> ok writes working := ok (working - 1)
tsu function idle -> yes | no reads working := if working == 0 then yes else no
tsu function down (tasks : nat) -> more (tasks : nat) | none := if tasks == 0 then none else more (tasks - 1)
tsu function own (tasks : nat, count : nat) -> more (message : rabbitmq.Message, count : nat) | none := if count == 0 then none else more { exchange := "shop", key := "a.b", id := s!"t{tasks}-{count}", body := "x".toUTF8 } (count - 1)
tsu function finish_ -> ok writes finished := ok true
tsu function isFinished -> yes | no reads finished := if finished then yes else no

namespace sender
tsu part worker (tasks : nat, count : nat, seconds : nat) -> never
  repeat
    own
      | none => break
      | more =>
        rabbitmq.publish
          | accepted => continue
          | refused => refusedText; print; continue
          | unknown => unknownText; print; continue
  less
  tell key=7
  finish
tsu part steps_ (seconds : nat) -> never
  repeat
    next
      | done => finish_; tell key=8; rabbitmq.leave; finish
      | pause => afterMilliseconds; sleepUntil; continue
      | tasks =>
        add
        repeat
          down
            | none => break
            | more =>
              split
                | new => worker
              continue
        repeat
          idle
            | yes => print text="tasks done\n"; break
            | no =>
              after seconds=60
              waitTold key=7
                | told | timeout => continue
        continue
      | one =>
        rabbitmq.publish
          | accepted => print text="accepted\n"; continue
          | refused => refusedText; print; continue
          | unknown => unknownText; print; continue
      | many =>
        rabbitmq.publishAll
          | accepted => print text="all accepted\n"; continue
          | left => leftText; print; continue
      | flood =>
        zero
        repeat
          floodOf
          rabbitmq.publishAll
            | accepted => roundText; print; continue
            | left => leftText; print; break
        continue
tsu part over (status : nat) -> never
  after seconds=30
  repeat
    isFinished
      | yes => exit
      | no =>
        waitTold key=8
          | told => continue
          | timeout => print text="it hangs\n"; exit
tsu part go (server : rabbitmq.Server, seconds : nat) -> never
  split
    | new => steps_
  rabbitmq.session
    | closed => print text="closed\n"; over status=0
    | refused => endText; print; over status=3
    | failed => failedText; print; over status=4
end sender
tsu use sender as safeSender with rabbitmq as rabbitmqTls

tsu function trusting (server : rabbitmq.Server, trust : trust) -> ok (server : rabbitmq.Server) := ok { server with trust := some trust }
tsu function bytesOf (pem : text) -> ok (data : bytes) := ok pem.toUTF8
tsu main
  arguments
    | err => exit status=9
  begin_
    | bad => exit status=9
  environment name="TRUST" text=pem
    | missing => sender.go
  bytesOf
  trustIn
    | bad => exit status=9
  trusting
  safeSender.go
