/-! `visit HOST PORT USER PASSWORD SPACE HEARTBEAT STAY`: connects, says what it sees, and goes after STAY tenths of a second. With `TRUST`, a certificate, over TLS. -/
tsu function serverOf (arguments : texts) -> ok (server : rmq.Server, stay : nat) | bad := match arguments with
  | [host, port, user, password, space, beat, stay] => ok { host, port := port.toNat!, user, password, space, name := "visit", heartbeat := beat.toNat! } stay.toNat!
  | _ => bad
tsu function trusting (server : rmq.Server, trust : trust) -> ok (server : rmq.Server) := ok { server with trust := some trust }
tsu function bytesOf (pem : text) -> ok (data : bytes) := ok pem.toUTF8
tsu function openText (version : text) -> ok (text : text) := ok s!"open {version}\n"
tsu function blockedText (why : text) -> ok (text : text) := ok s!"blocked {why}\n"
tsu function refusedText (problem : rmq.Problem) -> ok (text : text) := ok s!"refused {problem.code} {problem.text}\n"
tsu function failedText (why : text) -> ok (text : text) := ok s!"failed {why}\n"

namespace visitor
tsu part watch (stay : nat) -> never
  rmq.waitOpen seconds=60
    | late => print text="never open\n"; finish
  rmq.version
  openText
  print
  afterMilliseconds milliseconds=stay
  sleepUntil
  rmq.isBlocked
    | yes => blockedText; print; rmq.leave; finish
    | no => rmq.leave; finish
tsu part go (server : rmq.Server, stay : nat) -> never
  split
    | new => watch
  rmq.session
    | closed => print text="closed\n"; exit status=0
    | refused => refusedText; print; exit status=3
    | failed => failedText; print; exit status=4
end visitor
tsu use visitor as safeVisitor with rmq as rmqTls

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
