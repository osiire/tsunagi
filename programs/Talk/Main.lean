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
      split
        | new =>
          -- Calls that are there have ten seconds to end.
          untilStopped
          tell key=9
          grpcTls.drain seconds=10
            | done | late => exit status=0
      split
        | new =>
          repeat
            grpcTls.waitCall
            -- Each call has a task of its own.
            split
              | new =>
                grpcTls.takeCall
                  | none => finish
                talkTls.answer
                finish
      net.listenOn
        | failed => print text="the port is in use\n"; exit status=1
      serveOrTold most=1000 key=9
        | told => close it=socket; finish
        | err => close it=socket; exit status=1
      grpcTls.serveSecure
      finish
  talk.names
  grpc.serveNames
  split
    | new =>
      -- Calls that are there have ten seconds to end.
      untilStopped
      tell key=9
      grpc.drain seconds=10
        | done | late => exit status=0
  split
    | new =>
      repeat
        grpc.waitCall
        -- Each call has a task of its own.
        split
          | new =>
            grpc.takeCall
              | none => finish
            talk.answer
            finish
  net.listenOn
    | failed => print text="the port is in use\n"; exit status=1
  serveOrTold most=1000 key=9
    | told => close it=socket; finish
    | err => close it=socket; exit status=1
  grpc.serveOn
  finish
