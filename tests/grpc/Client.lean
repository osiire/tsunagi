/-! The same questions as `peer.go call`, asked by our client. `client PORT [CA] [one | steady]`: `one` asks only once, and `steady` for four seconds, one question after the other, and none may fail. -/
open test.v1
def Say.is (a b : Say) : Bool := a.text == b.text && a.number == b.number && a.body == b.body
def bodyOf (n : Nat) : ByteArray := ⟨Array.ofFn fun i : Fin n => .ofNat (i.val % 251)⟩
tsu cell bad : nat := 0
tsu function note (name : text, good : Bool, got : text) -> ok (text : text) writes bad :=
  if good then ok s!"ok   {name}\n" bad else ok s!"FAIL {name} {(got.take 600).toString}\n" (bad + 1)
tsu function result -> ok (status : nat) reads bad := ok (if bad == 0 then 0 else 1)
namespace client

tsu part check (name : text, good : Bool, got : text) -> done
  note
  write
    | ok | err => return done
tsu function shown (status : grpc.Status) -> ok (got : text) := ok s!"{status.code} {status.text}"

tsu function asks (name : text, count : nat, size : nat) -> ok (message : Ask) := ok { name, count := Int32.ofNat count, body := bodyOf size }
tsu function isSay (message : Say, name : text, count : nat, size : nat) -> ok (good : Bool, got : text) := ok (Say.is message ⟨"hello " ++ name, Int64.ofNat count, bodyOf size⟩) s!"{message.text} {message.number} {message.body.size}"
tsu function no -> ok (good : Bool) := ok false
tsu function yes -> ok (good : Bool) := ok true
/-- `one` with this must be answered well -/
tsu part one (what : text, name : text, count : nat, size : nat) -> done
  asks
  Talk.One seconds=8
    | failed => no; shown; check name=what; return done
  isSay
  check name=what
  return done
tsu function isFail (status : grpc.Status, code : nat, words : text) -> ok (good : Bool) := ok (status.code == code && (words == "" || status.message == words))
/-- and with this badly -/
tsu part wrong (what : text, name : text, count : nat, size : nat, seconds : nat, code : nat, words : text) -> done
  asks
  Talk.One
    | ok => no; check name=what got="it was answered"; return done
    | failed => isFail; shown; check name=what; return done
tsu function isNone (status : grpc.Status) -> ok (good : Bool) := ok (status.code == 12)
tsu function empty -> ok (data : bytes) := ok .empty

tsu function xAsk -> ok (headers : grpc.Headers) := ok [("X-Ask", "a, b"), ("te", "not ours to say")]
tsu function tailOf (status : grpc.Status) -> ok (good : Bool, got : text) := ok (status.code == 0 && status.trailers.lookup "x-tail" == some "a, b") s!"{status.trailers}"
tsu part metadata -> done
  asks name="x" count=0 size=0
  Talk.writeAsk
  xAsk
  grpc.openCall method="/test.v1.Talk/One" seconds=8
    | failed => no; shown; check name="metadata"; return done
  grpc.askMore
  grpc.endAsking
  grpc.nextAnswer
    | got => grpc.nextAnswer
        | got => grpc.cancel; no; check name="metadata" got="two answers"; return done
  tailOf
  check name="metadata"
  return done

tsu function zero -> ok (n : nat) := ok 0
tsu function more (n : nat) -> ok (n : nat) := ok (n + 1)
tsu function isNumber (message : Say, n : nat, size : nat) -> yes | no := if message.number == Int64.ofNat n && message.body == bodyOf size then yes else no
tsu function ended (status : grpc.Status, n : nat, want : nat) -> ok (good : Bool, got : text) := ok (status.code == 0 && n == want) s!"{n} answers, {status.code} {status.text}"
tsu function count_ (n : nat) -> ok (got : text) := ok s!"wrong at {n}"
/-- a stream of answers, `want` of them -/
tsu part many (what : text, want : nat, size : nat) -> done
  asks name="m" count=want
  Talk.writeAsk
  Talk.Many
  grpc.noHeaders
  grpc.openCall seconds=20
    | failed => no; shown; check name=what; return done
  grpc.askMore
  grpc.endAsking
  zero
  repeat
    grpc.nextAnswer
      | over => ended; check name=what; return done
    Talk.readSay
      | bad => grpc.cancel; no; shown; check name=what; return done
    isNumber
      | no => grpc.cancel; no; count_; check name=what; return done
    more

tsu function under (n : nat, want : nat) -> yes | no := if n < want then yes else no
tsu function sumIs (message : Say, want : nat, size : nat) -> ok (good : Bool, got : text) := ok (message.text.length == want && message.number == Int64.ofNat (want * (size + 1))) s!"{message.text.length} {message.number}"
/-- a stream of questions and one answer -/
tsu part collect (what : text, want : nat, size : nat) -> done
  Talk.Collect
  grpc.noHeaders
  grpc.openCall seconds=20
    | failed => no; shown; check name=what; return done
  asks name="a" count=1
  Talk.writeAsk
  zero
  repeat
    under
      | no => break
    grpc.askMore
    more
  grpc.endAsking
  grpc.nextAnswer
    | over => no; shown; check name=what; return done
  Talk.readSay
    | bad => grpc.cancel; no; shown; check name=what; return done
  sumIs
  grpc.nextAnswer
    | got => grpc.cancel; no; check name=what got="two answers"; return done
  check name=what
  return done
/-- one question, one answer, and so on -/
tsu part toAndFro (what : text, want : nat, size : nat) -> done
  Talk.Both
  grpc.noHeaders
  grpc.openCall seconds=20
    | failed => no; shown; check name=what; return done
  zero
  repeat
    under
      | no => break
    asks name="p" count=n
    Talk.writeAsk
    grpc.askMore
    grpc.nextAnswer
      | over => no; shown; check name=what; return done
    Talk.readSay
      | bad => grpc.cancel; no; shown; check name=what; return done
    isNumber
      | no => grpc.cancel; no; count_; check name=what; return done
    more
  grpc.endAsking
  grpc.nextAnswer
    | got => grpc.cancel; no; check name=what got="an answer too many"; return done
  ended
  check name=what
  return done
tsu part giveUp -> done
  asks name="m" count=1000000 size=1000
  Talk.writeAsk
  Talk.Many
  grpc.noHeaders
  grpc.openCall seconds=8
    | failed => no; shown; check name="given up"; return done
  grpc.askMore
  grpc.endAsking
  grpc.nextAnswer
    | over => no; shown; check name="given up"; return done
  grpc.cancel
  one what="a stream that is given up, and it goes on" name="after" count=0 size=0
  return done

tsu cell good_ : nat := 0
tsu cell over_ : nat := 0
tsu function plus -> ok writes good_ := ok (good_ + 1)
tsu function gone -> ok writes over_ := ok (over_ + 1)
tsu function all (want : nat) -> yes (good : Bool, got : text) | no reads good_, over_ := if over_ == want then yes (good_ == want) s!"{good_}" else no
tsu function isGood (good : Bool) -> yes | no := if good then yes else no
/-- one of many at the same time -/
tsu part among (count : nat) -> done
  asks name="slow" size=count
  Talk.One seconds=20
    | failed => gone; tell key=5; return done
  isSay name="slow" size=count
  isGood
    | yes => plus
  gone
  tell key=5
  return done
tsu part waitAll (want : nat) -> done
  after seconds=20
  repeat
    all
      | yes => check name="500 at once"; return done
    waitTold key=5
      | told => continue
      | timeout => no; check name="500 at once" got="too slow"; return done

tsu function pick (mode : text) -> all | once | steady := match mode with | "one" => once | "steady" => steady | _ => all
tsu function sure (n : nat) -> ok (good : Bool, got : text) := ok (n > 20) s!"{n}"
tsu part steady -> done
  after seconds=4
  zero
  repeat
    isOver
      | yes => sure; check name="steady"; return done
    asks name="slow" count=20 size=10
    Talk.One seconds=8
      | failed => no; shown; check name="steady"; return done
    more
/-- Everything but what needs tasks of its own. -/
tsu part checks (mode : text) -> done | all
  pick
    | once => one what="one answer" name="" count=0 size=0; return done
    | steady => steady; return done
  one what="one answer" name="wörld" count=7 size=0
  one what="an empty question" name="" count=0 size=0
  wrong what="a status with a text" name="fail" count=0 size=0 seconds=8 code=3 words="näme is wrong: 100%\n"
  empty
  grpc.ask method="/test.v1.Talk/Nothing" seconds=8
    | ok => no; check name="a method that is not there" got="answered"
    | failed => isNone; shown; check name="a method that is not there"
  metadata
  one what="3 MB there and back" name="big" count=0 size=3000000
  many what="9 MB in 3000 answers" want=3000 size=3000
  many what="a stream with nothing in it" want=0 size=0
  collect what="6 MB in 2000 questions" want=2000 size=3000
  toAndFro what="to and fro 200 times" want=200 size=0
  wrong what="no more time" name="slow" count=5000 size=0 seconds=1 code=4 words=""
  giveUp
  return all

end client
tsu use test.v1.Talk as client.tls.Talk with grpc as grpcTlsClient
tsu use client as clientTls with grpc as grpcTlsClient, test.v1.Talk as client.tls.Talk

tsu function portIn (arguments : texts) -> plain (server : grpc.Server, mode : text) | secure (server : grpc.Server, ca : text, mode : text) | bad := match arguments with
  | p :: more =>
    let port := p.toNat?.getD 0; let (files, modes) := more.partition (·.contains '/')
    match files with | [] => plain { host := "127.0.0.1", port } (modes.headD "") | ca :: _ => secure { host := "localhost", port } ca (modes.headD "")
  | _ => bad
tsu function with_ (server : grpc.Server, trust : trust) -> ok (server : grpc.Server) := ok { server with trust }
tsu function start -> ok (i : nat) := ok 0
tsu function next (i : nat) -> some (count : nat, i : nat) | none := if i < 500 then some (i % 100) (i + 1) else none
tsu main (outside : outside)
  arguments
    | err => exit status=1
  portIn
    | bad => exit status=1
    | secure =>
      placeOf text=ca
        | bad => exit status=2
      loadFile
        | missing | err => exit status=2
      trustIn
        | bad => exit status=2
      with_
      split
        | new => grpcTlsClient.keep; finish
      split
        | new => grpcTlsClient.keep; finish
      clientTls.checks
        | done => result; exit
      start
      repeat
        next
          | none => break
        split
          | new => clientTls.among; finish
      clientTls.waitAll want=500
      grpcTlsClient.stop
      result
      exit
  split
    | new => grpc.keep; finish
  split
    | new => grpc.keep; finish
  client.checks
    | done => result; exit
  start
  repeat
    next
      | none => break
    split
      | new => client.among; finish
  client.waitAll want=500
  grpc.stop
  result
  exit
