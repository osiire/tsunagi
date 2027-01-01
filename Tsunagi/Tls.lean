module
public import Tsunagi.Net
public import Tsunagi.Linux.Openssl
/-! TLS. First for who connects: `net` once more, but nobody else can read it, and the other side has shown who it is. There is no way
to leave that out. The waiting is inside. `import Tsunagi` does not bring this.

The secrets are the work of OpenSSL, and it is that of this computer (`libssl.so.4` or `libssl.so.3`): so it gets its mends together with all else,
and the program only has to be started again. `Tsunagi.TlsInside` puts one into the program instead. -/

public section
namespace Tsunagi.tls

/-- which OpenSSL this is. `missing`: this computer has none that fits, and then `trustIn` and `identityIn` say `bad`. A system often mends an old version without a new number -/
tsu function library -> ok (version : text) | missing :=
  match Linux.opensslVersion 0 with | "" => missing | v => ok v

/-- all steps of the agreement -/
tsu part shake (conn : securing, seconds : nat) -> ok (conn : secure) | failed (why : reason)
  after
  repeat
    isOver
      | yes => close it=conn; net.tooSlow; return failed
    handshake
      | done => return ok
      | err => close it=conn; return failed
      | again =>
        waitRead
          | ready => continue
          | timeout => close it=conn; net.tooSlow; return failed
          | err => close it=conn; return failed
      | part =>
        waitWrite
          | ready => continue
          | timeout => close it=conn; net.tooSlow; return failed
          | err => close it=conn; return failed

/-- makes a new connection secure, such as one of `net.connectTo` or `dns.connectTo`. The other side must have a certificate for `host`, which is a name or an IP address, from somebody in `trust`. Whether that was called back since is not asked here: go on with `revocation.check` in `tsunagi-http` -/
tsu part agree (conn : connection, host : text, trust : trust, seconds : nat) -> ok (conn : secure) | failed (why : reason)
  -- Small messages go out at once, and do not wait until the other side has said that it has the last one.
  noDelay
    | err => close it=conn; return failed
  secure
    | err => close it=conn; return failed
  shake
    | failed => return failed
  return ok

tsu function wrongProtocol -> ok (why : reason) := ok (.tls 235)
/-- the same for a protocol that is agreed on together with the secret (ALPN), such as `h2` for HTTP/2. If the other side does not say that it speaks it, it is `failed` -/
tsu part agreeOn (conn : connection, host : text, trust : trust, protocols : texts, seconds : nat) -> ok (conn : secure, protocol : text) | failed (why : reason)
  noDelay
    | err => close it=conn; return failed
  secure
    | err => close it=conn; return failed
  offer
    | err => close it=conn; return failed
  shake
    | failed => return failed
  agreed
    | none => close it=conn; wrongProtocol; return failed
  return ok

/-- a new connection to `host`; whoever answers at `address` must have a certificate for it. `seconds` is for connecting, and once more for the agreement -/
tsu part connectTo (address : address, host : text, trust : trust, seconds : nat) -> ok (conn : secure) | failed (why : reason)
  net.connectTo
    | failed => return failed
  agree
    | failed => return failed
  return ok

/-- sends all of `data`; fails if the other side takes nothing for `seconds` -/
tsu part sendAll (conn : secure, data : bytes, seconds : nat) -> done (conn : secure) | failed (conn : handle, why : reason)
  send
    | done => return done
    | err => return failed
    | part =>
      repeat
        after
        waitWrite
          | timeout => net.tooSlow; return failed
          | err => return failed
        sendRest
          | done => return done
          | err => return failed
          | part => continue

/-- the next piece. `eof`: the other side has said that this was all. `cut`: the connection ended without that, so something may be missing. `failed`: an error, or nothing for `seconds` -/
tsu part receiveSome (conn : secure, seconds : nat) -> got (conn : secure, data : bytes) | eof (conn : secure) | cut (conn : handle) | failed (conn : handle, why : reason)
  after
  repeat
    receive most=65536
      | got => return got
      | eof => return eof
      | cut => return cut
      | err => return failed
    waitRead
      | timeout => net.tooSlow; return failed
      | err => return failed

/-- the next piece, though not all that we `send` has gone out yet: takes what comes, and sends more whenever the other side takes some. After `got` call it again, until `sent`. Two that both only send, and take nothing meanwhile, wait for each other forever, so whoever sends much to somebody who also sends much needs this and not `sendAll` -/
tsu part receiveWhileSending (conn : unsentSecure, most : nat, deadline : time) -> sent (conn : secure) | got (conn : unsentSecure, data : bytes) | eof (conn : unsentSecure) | late (conn : unsentSecure) | cut (conn : handle) | failed (conn : handle, why : reason)
  repeat
    sendRest
      | done => return sent
      | err => return failed
      | part =>
        receive
          | got => return got
          | eof => return eof
          | cut => return cut
          | err => return failed
          | again =>
            waitEither
              | ready => continue
              | timeout => return late
              | err => return failed

/-- says that this was all, and closes. If the other side has not taken what we sent, it has 10 seconds for that -/
tsu part close (conn : secure) -> closed
  after seconds=10
  -- Else there may be no room for it, and all would look cut off.
  waitWrite
    | timeout | err => close it=conn; return closed
  endSecure
  close it=conn
  return closed

end Tsunagi.tls

/-! For servers: `net` once more, but nobody else can read it. Who calls does not say who that is, so the connection is not
`secure` but `served`. -/
namespace Tsunagi.tlsServer

@[expose] def Shown := Option Linux.Identity
tsu cell now : Shown := none
/-- what this server shows from now on. Connections that are there already stay as they are, so a new certificate needs no new start -/
tsu function setIdentity (identity : identity) -> ok writes now := ok (some identity)
/-- what `setIdentity` has got last -/
tsu function currentIdentity -> ok (identity : identity) | missing reads now :=
  match now with | some i => ok i | none => missing

/-- all steps of the agreement -/
tsu part shake (conn : greeting, seconds : nat) -> ok (conn : served) | failed (why : reason)
  after
  repeat
    isOver
      | yes => close it=conn; net.tooSlow; return failed
    handshake
      | done => return ok
      | err => close it=conn; return failed
      | again =>
        waitRead
          | ready => continue
          | timeout => close it=conn; net.tooSlow; return failed
          | err => close it=conn; return failed
      | part =>
        waitWrite
          | ready => continue
          | timeout => close it=conn; net.tooSlow; return failed
          | err => close it=conn; return failed

/-- agrees on a secret with who has called; the client has `seconds` for that -/
tsu part agree (conn : connection, identity : identity, seconds : nat) -> ok (conn : served) | failed (why : reason)
  noDelay
    | err => close it=conn; return failed
  secureAs
    | err => close it=conn; return failed
  shake
    | failed => return failed
  return ok

/-- the same for a protocol that is agreed on together with the secret (ALPN), such as `h2` for HTTP/2: the first of `protocols` that the client speaks. If it speaks none of them, it is `failed`. `silent`: the client has not said what it speaks -/
tsu part agreeOn (conn : connection, identity : identity, protocols : texts, seconds : nat) -> ok (conn : served, protocol : text) | silent (conn : served) | failed (why : reason)
  noDelay
    | err => close it=conn; return failed
  secureAs
    | err => close it=conn; return failed
  offer
    | err => close it=conn; return failed
  shake
    | failed => return failed
  agreed
    | none => return silent
  return ok

/-- One step of the agreement, which may have to make a signature. It does not wait. -/
tsu part step (conn : greeting) -> done (conn : served) | again (conn : greeting) | part (conn : greeting) | failed (why : reason) apart
  handshake
    | done => return done
    | again => return again
    | part => return part
    | err => close it=conn; return failed

/-- the same as `agree`, but other threads do the calculations, so nobody else has to wait for these. The first thread still does all the waiting, so slow clients keep no thread busy. It is worth it with an RSA key; with the usual kind of today, ECDSA, a signature takes hardly longer than the way to another thread -/
tsu part agreeApart (conn : connection, identity : identity, seconds : nat) -> ok (conn : served) | failed (why : reason)
  noDelay
    | err => close it=conn; return failed
  secureAs
    | err => close it=conn; return failed
  after
  repeat
    isOver
      | yes => close it=conn; net.tooSlow; return failed
    step
      | done => return ok
      | failed => return failed
      | again =>
        waitRead
          | ready => continue
          | timeout => close it=conn; net.tooSlow; return failed
          | err => close it=conn; return failed
      | part =>
        waitWrite
          | ready => continue
          | timeout => close it=conn; net.tooSlow; return failed
          | err => close it=conn; return failed

/-- sends all of `data`; fails if the other side takes nothing for `seconds` -/
tsu part sendAll (conn : served, data : bytes, seconds : nat) -> done (conn : served) | failed (conn : handle, why : reason)
  send
    | done => return done
    | err => return failed
    | part =>
      repeat
        after
        waitWrite
          | timeout => net.tooSlow; return failed
          | err => return failed
        sendRest
          | done => return done
          | err => return failed
          | part => continue

tsu function brokenOff -> ok (why : reason) := ok .reset

/-- the next piece before `deadline`; `eof`: the other side has said that this was all. If it ends without that, it is `failed`. `most` is about what Linux gives, which is a little more -/
tsu part receiveBy (conn : served, most : nat, deadline : time) -> got (conn : served, data : bytes) | eof (conn : served) | late (conn : served) | failed (conn : handle, why : reason)
  repeat
    receive
      | got => return got
      | eof => return eof
      | cut => brokenOff; return failed
      | err => return failed
    waitRead
      | timeout => return late
      | err => return failed

/-- what is there now, at most `most` bytes, without waiting; `again`: nothing. It is for after a wait, such as the `ready` of an `orRead` -/
tsu part receiveNow (conn : served, most : nat) -> got (conn : served, data : bytes) | again (conn : served) | eof (conn : served) | failed (conn : handle, why : reason)
  receive
    | again => return again
    | eof => return eof
    | cut => brokenOff; return failed
    | err => return failed
  return got

/-- the next piece, or `told` if a task says `tell` with this key first: see `net.receiveOrTold` -/
tsu part receiveOrTold (conn : served, most : nat, key : nat, deadline : time) -> got (conn : served, data : bytes) | told (conn : served) | eof (conn : served) | late (conn : served) | failed (conn : handle, why : reason)
  repeat
    receive
      | got => return got
      | eof => return eof
      | cut => brokenOff; return failed
      | err => return failed
    waitReadOrTold
      | told => return told
      | timeout => return late
      | err => return failed

/-- the next piece, though not all that we `send` has gone out yet: takes what comes, and sends more whenever the other side takes some. After `got` call it again, until `sent`. Two that both only send, and take nothing meanwhile, wait for each other forever, so whoever sends much to somebody who also sends much needs this and not `sendAll` -/
tsu part receiveWhileSending (conn : unsentServed, most : nat, deadline : time) -> sent (conn : served) | got (conn : unsentServed, data : bytes) | eof (conn : unsentServed) | late (conn : unsentServed) | failed (conn : handle, why : reason)
  repeat
    sendRest
      | done => return sent
      | err => return failed
      | part =>
        receive
          | got => return got
          | eof => return eof
          | cut => brokenOff; return failed
          | err => return failed
          | again =>
            waitEither
              | ready => continue
              | timeout => return late
              | err => return failed

/-- the next piece; `eof`: the other side has said that this was all; `failed`: an error, an end without that, or nothing for `seconds` -/
tsu part receiveSome (conn : served, seconds : nat) -> got (conn : served, data : bytes) | eof (conn : served) | failed (conn : handle, why : reason)
  after
  receiveBy most=65536
    | eof => return eof
    | late => net.tooSlow; return failed
    | failed => return failed
  return got

/-- says that this was all, lets the other side finish for at most `seconds`, and closes. To close while something of the other side is unread would break the connection off, and what we sent last could be lost -/
tsu part closeGently (conn : served, seconds : nat) -> closed
  after
  waitWrite
    | timeout | err => close it=conn; return closed
  endSending
    | err => close it=conn; return closed
  repeat
    receive most=65536
      | got => continue
      | eof | err => break
    waitRead
      | timeout | err => break
  close it=conn
  return closed

/-- says that this was all, and closes. If the other side has not taken what we sent, it has 10 seconds for that -/
tsu part close (conn : served) -> closed
  after seconds=10
  waitWrite
    | timeout | err => close it=conn; return closed
  endSecure
  close it=conn
  return closed

end Tsunagi.tlsServer
