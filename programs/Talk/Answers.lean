module
public import TsunagiGrpc.Tls
public import Talk.Talk
/-! What the server of `talk.proto` answers: `talk`, and `talkTls` for calls that come over TLS. -/

@[expose] public section
open Tsunagi test.v1
namespace talk

tsu function names -> ok (names : texts) := ok ["test.v1.Talk"]
tsu function kind (message : Ask) -> fail (status : grpc.Status) | slow (milliseconds : nat) | usual :=
  match message.name with | "fail" => fail (.invalidArgument "näme is wrong: 100%\n") | "slow" => slow message.count.toInt.toNat | _ => usual
tsu function hello (asked : Ask) -> ok (message : Say) := ok { text := "hello " ++ asked.name, number := asked.count.toInt64, body := asked.body }
/-- What the client sends as `x-ask` it gets back, before the message and after it. -/
tsu function extra (request : grpc.Request) -> ok (headers : grpc.Headers, status : grpc.Status) :=
  match request.header "x-ask" with | none => ok [] {} | some v => ok [("x-head", v)] { trailers := [("x-tail", v)] }

tsu part one (call : grpc.call, request : grpc.Request) -> over
  grpc.receiveOne
    | over => return over
  Talk.readAsk message=asked
    | bad => grpc.finish; return over
  kind message=asked
    | fail => grpc.finish; return over
    | slow =>
      afterMilliseconds deadline=until_
      grpc.pause
        | over => return over
  hello
  extra
  Talk.writeSay
  grpc.sendHeaders
  grpc.send
    | over => return over
  grpc.finish
  return over

tsu function first -> ok (i : nat) := ok 0
tsu function part_ (asked : Ask, i : nat) -> some (message : Say, i : nat) | none :=
  if (i : Int) < asked.count.toInt then some { text := asked.name, number := i.toInt64, body := asked.body } (i + 1) else none
tsu function good -> ok (status : grpc.Status) := ok {}
tsu part many (call : grpc.call) -> over
  grpc.receiveOne
    | over => return over
  Talk.readAsk message=asked
    | bad => grpc.finish; return over
  first
  repeat
    part_
      | none => good; grpc.finish; return over
    Talk.writeSay
    grpc.send
      | over => return over

tsu function empty -> ok (sum : Say) := ok {}
tsu function add (sum : Say, asked : Ask) -> ok (sum : Say) := ok { sum with text := sum.text ++ asked.name, number := sum.number + asked.count.toInt64 + asked.body.size.toInt64 }
tsu part collect (call : grpc.call) -> over
  empty
  repeat
    grpc.receive
      | over => return over
      | last => Talk.writeSay message=sum; grpc.reply; return over
    Talk.readAsk message=asked
      | bad => grpc.finish; return over
    add

tsu function same (asked : Ask) -> ok (message : Say) := ok { text := asked.name, number := asked.count.toInt64, body := asked.body }
tsu part both (call : grpc.call) -> over
  repeat
    grpc.receive
      | over => return over
      | last => good; grpc.finish; return over
    Talk.readAsk message=asked
      | bad => grpc.finish; return over
    same
    Talk.writeSay
    grpc.send
      | over => return over

/-- Each call has a task of its own. -/
tsu part answer (call : grpc.call, request : grpc.Request) -> over
  Talk.which
    | One => one; return over
    | Many => many; return over
    | Collect => collect; return over
    | Both => both; return over
    | other => grpc.noMethod; grpc.finish; return over

end talk
tsu use talk as talkTls with grpc as grpcTls
