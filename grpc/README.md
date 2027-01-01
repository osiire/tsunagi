# gRPC for Tsunagi

Servers and clients of gRPC, over HTTP/2, in the clear or over TLS. A call that came must be ended, once and with a status, or the program does not build; and who asks must look at how the call ended. All of HTTP/2 that this needs is written here, in Lean and `tsu`, so all that is open is known to Tsunagi.

```toml
[[require]]
name = "tsunagi-grpc"
git = "https://github.com/osiire/tsunagi"
subDir = "grpc"
rev = "v0.4.0"
```

This brings `tsunagi` along, in the version that belongs to it. `../Tsunagi/README.md` says how to write a program.

## From a `.proto` file

    lake build tsunagi-grpc/protoc-gen-tsunagi
    protoc --plugin=.lake/packages/tsunagi-grpc/grpc/.lake/build/bin/protoc-gen-tsunagi --tsunagi_out=. Talk/talk.proto

`protoc` is that of Google, 3.15 or later. It makes `Talk/Talk.lean`, a file for each `.proto`: `foo/bar_baz.proto` becomes `Foo/BarBaz.lean`. Put these into your project and into git, and do not change them. The `lakefile.toml` needs a `[[lean_lib]]` with `name = "Talk"` for that directory. The files of Google itself (`google/protobuf/timestamp.proto` and so on) are in this package already, as `TsunagiGrpc.Google.Protobuf.Timestamp`. Only `syntax = "proto3"` is known.

| In `.proto`, in the package `test.v1` | In Lean |
|---|---|
| `message Ask` | `structure test.v1.Ask`, and each field has its usual value: `{ name := "Ann" }`. `Ask.write` gives the bytes, `Ask.read` an `Option` |
| `int32 sint32 sfixed32`, `int64 …`, `uint32 fixed32`, `uint64 …` | `Int32 Int64 UInt32 UInt64`. `n.toInt` is an `Int` |
| `string bytes bool double float` | `String ByteArray Bool Float Float32` |
| a message, or `optional` | `Option` |
| `repeated X`, `map<K, V>` | `Array X`, `Array (K × V)`. `proto.find` looks into a map |
| `enum Color` | `inductive Color`, with `other n` for numbers that have no name here |
| `oneof pick` | `Option All.PickChoice`, one constructor for each: `some (.text "a")` |
| `service Talk` | for servers `Talk.which`, for clients a part for each method, `Talk.One`, and for both `Talk.readAsk writeAsk` for each message |

A field that this program does not know is left out when a message is written again.

## A server

```lean
module
public import Tsunagi
public import TsunagiGrpc
public import Talk.Talk
public section
open Tsunagi test.v1

tsu function hello (message : Ask) -> ok (answer : Say) | nameless (status : grpc.Status) :=
  if message.name.isEmpty then nameless (.invalidArgument "who are you?") else ok { text := s!"hello {message.name}" }

tsu part one (call : grpc.call) -> done
  grpc.receiveOne
    | over => return done
  Talk.readAsk
    | bad => grpc.finish; return done
  hello
    | nameless => grpc.finish; return done
  Talk.writeSay message=answer
  grpc.reply
  return done

tsu part answer -> ok
  grpc.takeCall
    | none => return ok
  Talk.which
    | One => one; return ok
    | Many | Collect | Both | other => grpc.noMethod; grpc.finish; return ok
/-- Each call has a task of its own. -/
tsu part calls -> never
  repeat
    grpc.waitCall
    answer.spawn

tsu part guest (conn : connection, seat : door.seat) -> done
  grpc.serveOn
  door.leave
  return done

tsu main
  calls.spawn
  net.listenOn port=18209
    | failed => print text="the port is in use\n"; exit status=1
  repeat
    door.next most=1000
      | over | failed => exit status=1
    guest.spawn
```

One task has a connection and does all the sending and taking for it: `grpc.serveOn`. The calls over all connections come to whoever does `grpc.waitCall`, and each gets a task of its own. So a slow call holds up no other, also over the same connection. These tasks go on in whichever thread has time, several at once, so look at a cell and change it in one `tsu update`, and not in two steps.

`grpc.call` is a call that still needs its end. Lean refuses a way through the program on which it has none, or two. These end it:

- `grpc.reply data=bytes`: the last message and a good status. For a method without streams that is all.
- `grpc.finish status=status`: only a status. `{}` is a good one, and `.notFound "no such thing"` and the others are in `grpc.Status`. `trailers` go with it.
- An outcome `over` of any part: the client has gone, or has no more time, or has sent nonsense. The call is ended already.

And these go on with it:

| Part | |
|---|---|
| `grpc.receiveOne` | the one message of a method that takes no stream |
| `grpc.receive` | the next message, `got`, or `last` if the client sends no more. That can be the middle of our own answers |
| `grpc.send data=bytes` | one message of a stream. If 64 KB wait already since the client takes nothing, it waits too |
| `grpc.sendHeaders headers=headers` | headers before the first message |
| `grpc.pause until_=time` | waits, and says `over` if meanwhile nobody wants the answer any more |

`request` has the `method` and the headers (metadata), `request.header "x-user"`. A value that is no text has a name that ends with `-bin`: `grpc.binary` and `grpc.ofBinary`.

The time that a client gives (`grpc-timeout`) is kept: when it is over, the client gets `DEADLINE_EXCEEDED`, and the next part that touches the call says `over`. A calculation or a question to a database is not broken off by it.

`grpc.serveNames names=names` with `["test.v1.Talk"]` names the services for `grpc.health.v1.Health`, which is answered by `takeCall` itself. A balancer (ELB) or Kubernetes asks for it. The name `""` is always there.

`grpc.drain seconds=10` ends well, for example after SIGTERM: clients are told to go elsewhere, health says that we do not serve, and it waits until all calls have ended. Nobody new comes in meanwhile. `../programs/Talk/Main.lean` does all of this.

`grpc.limitMessages most=bytes` is how long a message may be that comes, 4 MB if nothing is said, and `grpc.limitCalls most=100` how many calls a client may have at once over one connection.

## A client

    tsu function there -> ok (server : grpc.Server) := ok { host := "talk.example.com", port := 50051 }
    tsu function ann -> ok (message : Ask) := ok { name := "Ann" }
    tsu function line (message : Say) -> ok (text : text) := ok (message.text ++ "\n")
    tsu function why (status : grpc.Status) -> ok (text : text) := ok (status.text ++ "\n")

    tsu main
      there
      grpc.keep.spawn
      grpc.keep.spawn
      ann
      Talk.One seconds=5
        | failed => why; print; exit status=1
      line
      print
      exit status=0

`grpc.keep` is a task that has a connection to the server. It makes one when there is a call for it, asks DNS each time, and makes a new one when the old one ends. All calls of the program share it. Begin two: a server that is about to end lets the calls that are there go on, and new ones need the other. If there is no server, calls fail at once with `UNAVAILABLE`, and it is tried again after half a second, then one, and so on up to 30. `grpc.stop` ends them.

`Talk.One` asks and gives the answer or a `status`. `seconds` is for all of it, and the server hears of it too. If it is certain that the server has not seen the question (`status.untouched`), it is asked again, twice at most. All else is for you to decide.

With streams, and with headers, it is a `grpc.asked`, which must be ended too:

    Talk.Many
    grpc.noHeaders
    grpc.openCall seconds=30
      | failed => ...
    grpc.askMore data=question
    grpc.endAsking
    repeat
      grpc.nextAnswer
        | over => ...        -- `status` says how it ended, and it is ended: `status.code` 0 is good
      ...
      continue

`grpc.askMore` is one message, `grpc.endAsking` says that there are no more, and `grpc.cancel` ends a call whose answer nobody needs. Both directions can go on at once, but only one task has the call.

All of a program asks one server. For a second one take the library once more: `tsu use grpc as stock`, and `tsu use test.v1.Talk as StockTalk with grpc as stock`.

## TLS

`public import TsunagiGrpc.Tls`. The words are the same in `grpcTls`, for servers, and `grpcTlsClient`, for clients. Both sides agree on HTTP/2 together with the secret (ALPN, `h2`).

- A server takes `grpcTls.serveSecure identity=identity` in place of `grpc.serveOn`, and `grpcTls.waitCall` and so on. `identityIn` makes an `identity` of two files. A client that says that it speaks only something else is turned away; who says nothing about it is not.
- A client says in `grpc.Server` whom it trusts: `{ host, port := 443, trust := some trust }`, with `trustIn` for a file such as `/etc/ssl/certs/ca-certificates.crt`. The server must have a certificate for `host`, and must speak `h2`.
- What is made of a `.proto` file, and your own parts, are for `grpc`. For TLS take them once more: `tsu use test.v1.Talk as TalkTls with grpc as grpcTlsClient`. `../programs/Talk/Answers.lean` does so for a server.

## Behind a balancer

This is what is known of those of AWS from their manuals. **It was not tried with a real one.**

- ALB: a target group with the protocol version gRPC. It speaks HTTP/2 to us, and ends connections that say nothing for 60 seconds, if nobody has changed that; a stream that is silent for longer is cut. Its health check asks a path of your choice, such as `/grpc.health.v1.Health/Check`, and looks at the status.
- NLB: TCP goes through as it is, and so does TLS. A connection stays with one server, and so all calls of a client that has one connection. It forgets a connection that is silent for 350 seconds. Each connection here asks after 60 seconds whether the other side is there (keepalive of TCP), so that should not happen.

## Tests

`../tests/grpc.py`: our client and our server, and clients and servers that misbehave. `../tests/plugin.py`: 200 messages with all types that `protoc` has written come back byte for byte. `../tests/grpc/real.py` (Docker, not in `all.sh`): grpc-go asks us and we ask it, in the clear and over TLS, and h2spec, all of whose 146 cases pass. What is missing is in [`../LIMITS.md`](../LIMITS.md).
