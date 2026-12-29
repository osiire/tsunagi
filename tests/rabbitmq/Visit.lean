/-! `visit HOST PORT USER PASSWORD SPACE HEARTBEAT STAY`: connects, says what it sees, and goes after STAY tenths of a second. With `TRUST`, a certificate, over TLS. -/
tsu function serverOf (arguments : texts) -> ok (server : rabbitmq.Server, stay : nat) | bad := match arguments with
  | [host, port, user, password, space, beat, stay] => ok { host, port := port.toNat!, user, password, space, name := "visit", heartbeat := beat.toNat! } stay.toNat!
  | _ => bad
tsu function trusting (server : rabbitmq.Server, trust : trust) -> ok (server : rabbitmq.Server) := ok { server with trust := some trust }
tsu function bytesOf (pem : text) -> ok (data : bytes) := ok pem.toUTF8
tsu function openText (version : text) -> ok (text : text) := ok s!"open {version}\n"
tsu function blockedText (why : text) -> ok (text : text) := ok s!"blocked {why}\n"
tsu function refusedText (problem : rabbitmq.Problem) -> ok (text : text) := ok s!"refused {problem.code} {problem.text}\n"
tsu function failedText (why : text) -> ok (text : text) := ok s!"failed {why}\n"

namespace visitor
tsu part watch (stay : nat) -> never
  rabbitmq.waitOpen seconds=60
    | late => print text="never open\n"; finish
  rabbitmq.version
  openText
  print
  afterMilliseconds milliseconds=stay
  sleepUntil
  rabbitmq.isBlocked
    | yes => blockedText; print; rabbitmq.leave; finish
    | no => rabbitmq.leave; finish
tsu part go (server : rabbitmq.Server, stay : nat) -> never
  split
    | new => watch
  rabbitmq.session
    | closed => print text="closed\n"; exit status=0
    | refused => refusedText; print; exit status=3
    | failed => failedText; print; exit status=4
end visitor
tsu use visitor as safeVisitor with rabbitmq as rabbitmqTls

tsu main
  arguments
    | err => exit status=9
  serverOf
    | bad => exit status=9
  environment name="TRUST" text=pem
    | missing => visitor.go
  bytesOf
  trustIn
    | bad => exit status=9
  trusting
  safeVisitor.go
