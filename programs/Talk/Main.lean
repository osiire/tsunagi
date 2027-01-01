module
public import Tsunagi
public import Talk.Answers
/-! A server of gRPC with each kind of method, for `talk.proto`. `talk [PORT [CERTIFICATE KEY]]`, and 18090 if nothing is said; the last two are files here, as PEM, and then it is over TLS. `Talk/Talk.lean` is made of `talk.proto`: see `grpc/README.md`. -/

public section
open Tsunagi

tsu function read_ (arguments : texts) -> plain (port : nat) | secure (port : nat, certificate : text, key : text) | bad := match arguments with
  | [] => plain 18090
  | [p] => match p.toNat? with | .some p => plain p | .none => bad
  | [p, c, k] => match p.toNat? with | .some p => secure p c k | .none => bad
  | _ => bad

/-- until the program is asked to end -/
tsu part untilStopped -> over
  openSignals
    | err => return over
  repeat
    after seconds=3600
    waitRead conn=signals
      | timeout => continue
      | err => close it=signals; return over
    nextSignal
      | again | reload => continue
      | err | stop => close it=signals; return over

tsu part calls.stopper -> never
  untilStopped
  tell key=9
  -- Calls that are there have ten seconds to end.
  grpc.drain seconds=10
    | done | late => exit status=0
tsu part calls.one -> ok
  grpc.takeCall
    | none => return ok
  talk.answer
  return ok
/-- Each call has a task of its own. -/
tsu part calls.taker -> never
  repeat
    grpc.waitCall
    calls.one.spawn
tsu use calls as callsTls with grpc as grpcTls, talk as talkTls

/-- `calls.stopper` ends the program, and `main` waits for that: if it were over, the program would be too. -/
tsu part rest -> never
  repeat
    after seconds=3600
    sleepUntil

tsu main (outside : outside)
  arguments
    | err => exit status=1
  read_
    | bad => print text="talk [PORT [CERTIFICATE KEY]]\n"; exit status=2
    | secure =>
      placeOf text=certificate path=certificates
        | bad => exit status=2
      placeOf text=key path=keys
        | bad => exit status=2
      loadFile path=certificates data=certificate
        | missing | err => print text="there is no such certificate\n"; exit status=2
      loadFile path=keys data=key
        | missing | err => print text="there is no such key\n"; exit status=2
      identityIn
        | bad => print text="certificate and key do not fit\n"; exit status=2
      talkTls.names
      grpcTls.serveNames
      callsTls.stopper.spawn
      callsTls.taker.spawn
      net.listenOn
        | failed => print text="the port is in use\n"; exit status=1
      serveOrTold most=1000 key=9
        | told => close it=socket; rest
        | err => close it=socket; exit status=1
      grpcTls.serveSecure
      finish
  talk.names
  grpc.serveNames
  calls.stopper.spawn
  calls.taker.spawn
  net.listenOn
    | failed => print text="the port is in use\n"; exit status=1
  serveOrTold most=1000 key=9
    | told => close it=socket; rest
    | err => close it=socket; exit status=1
  grpc.serveOn
  finish
