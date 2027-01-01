module
public import Tsunagi.Syntax
/-! TCP for all kinds of servers and clients. How to wait is inside: whoever calls these parts never sees `again` or `more`. A connection that failed comes back as a `handle`: it can only be closed. `why` is there for who wants to know. -/

public section
namespace Tsunagi.net

tsu function tooSlow -> ok (why : reason) := ok .timeout

/-! `queue` is for those who have come and whom nobody has taken yet. With 128, some of 500 who came at once had to try again, and that took long. -/

/-- a listening port on this computer, for IPv4. With `listenAt` it can be at another address -/
tsu part listenOn (port : nat) -> ok (socket : listener) | failed (why : reason)
  socket
    | err => return failed
  reuse
    | err => close it=socket; return failed
  bind
    | err => close it=socket; return failed
  listen queue=1024
    | err => close it=socket; return failed
  return ok

/-- a listening port at an address of either kind: `127.0.0.1:80` or `[::1]:80` for this computer only, `0.0.0.0:80` for all over IPv4 -/
tsu part listenAt (address : address) -> ok (socket : listener) | failed (why : reason)
  bindTo
    | err => return failed
  listen queue=1024
    | err => close it=socket; return failed
  return ok

/-- the same as `listenAt`, but other programs of the same user that call this too can listen at the same address. Linux gives each new connection to one of them, and it stays there -/
tsu part listenShared (address : address) -> ok (socket : listener) | failed (why : reason)
  bindShared
    | err => return failed
  listen queue=1024
    | err => close it=socket; return failed
  return ok

tsu function everyAddress (port : nat) -> ok (all : address, four : address) | bad (why : reason) :=
  if port ≥ 65536 then bad .impossible else ok ⟨.six 0 0 0, .ofNat port⟩ ⟨.four 0, .ofNat port⟩
/-- `yes`: this computer runs without IPv6 (EAFNOSUPPORT) -/
tsu function onlyFour (why : reason) -> yes | no := if why = .other 97 then yes else no
/-- a listening port for everybody, over IPv6 and IPv4. Is there no IPv6 on this computer, it is over IPv4 alone -/
tsu part listenForAll (port : nat) -> ok (socket : listener) | failed (why : reason)
  everyAddress
    | bad => return failed
  listenAt address=all
    | ok => return ok
    | failed => onlyFour
        | no => return failed
  listenAt address=four
    | failed => return failed
  return ok

/-- a new connection; `seconds` is for connecting -/
tsu part connectTo (address : address, seconds : nat) -> ok (conn : connection) | failed (why : reason)
  after
  connect
    | err => return failed
  waitWrite
    | timeout => close it=conn; tooSlow; return failed
    | err => close it=conn; return failed
  connected
    | err => close it=conn; return failed
  return ok

/-- sends all of `data`; fails if the other side takes nothing for `seconds` -/
tsu part sendAll (conn : connection, data : bytes, seconds : nat) -> done (conn : connection) | failed (conn : handle, why : reason)
  send
    | done => return done
    | err => return failed
    | part =>
      repeat
        after
        waitWrite
          | timeout => tooSlow; return failed
          | err => return failed
        sendRest
          | done => return done
          | err => return failed
          | part => continue

/-- the next piece, at most `most` bytes, before `deadline`; `eof`: the other side has ended -/
tsu part receiveBy (conn : connection, most : nat, deadline : time) -> got (conn : connection, data : bytes) | eof (conn : connection) | late (conn : connection) | failed (conn : handle, why : reason)
  repeat
    receive
      | got => return got
      | eof => return eof
      | err => return failed
    waitRead
      | timeout => return late
      | err => return failed

/-- what is there now, at most `most` bytes, without waiting; `again`: nothing. It is for after a wait, such as the `ready` of an `orRead` -/
tsu part receiveNow (conn : connection, most : nat) -> got (conn : connection, data : bytes) | again (conn : connection) | eof (conn : connection) | failed (conn : handle, why : reason)
  receive
    | again => return again
    | eof => return eof
    | err => return failed
  return got

/-- the next piece, or `told` if a task says `tell` with this key first. Between the look at what is there and the wait no other task runs. So look at the cells first, then call this, and no word is missed -/
tsu part receiveOrTold (conn : connection, most : nat, key : nat, deadline : time) -> got (conn : connection, data : bytes) | told (conn : connection) | eof (conn : connection) | late (conn : connection) | failed (conn : handle, why : reason)
  repeat
    receive
      | got => return got
      | eof => return eof
      | err => return failed
    waitReadOrTold
      | told => return told
      | timeout => return late
      | err => return failed

/-- the next piece, though not all that we `send` has gone out yet: takes what comes, and sends more whenever the other side takes some. After `got` call it again, until `sent`. Two that both only send, and take nothing meanwhile, wait for each other forever, so whoever sends much to somebody who also sends much needs this and not `sendAll` -/
tsu part receiveWhileSending (conn : unsent, most : nat, deadline : time) -> sent (conn : connection) | got (conn : unsent, data : bytes) | eof (conn : unsent) | late (conn : unsent) | failed (conn : handle, why : reason)
  repeat
    sendRest
      | done => return sent
      | err => return failed
      | part =>
        receive
          | got => return got
          | eof => return eof
          | err => return failed
          | again =>
            waitEither
              | ready => continue
              | timeout => return late
              | err => return failed

/-- the next piece; `eof`: the other side has ended, `failed`: an error, or nothing for `seconds` -/
tsu part receiveSome (conn : connection, seconds : nat) -> got (conn : connection, data : bytes) | eof (conn : connection) | failed (conn : handle, why : reason)
  after
  receiveBy most=65536
    | eof => return eof
    | late => tooSlow; return failed
    | failed => return failed
  return got

/-- ends what we send, lets the other side finish for at most `seconds`, and closes. To close while something of the other side is unread would break the connection off, and what we sent last could be lost -/
tsu part closeGently (conn : connection, seconds : nat) -> closed
  after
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

/-- closes -/
tsu part close (conn : connection) -> closed
  close it=conn
  return closed

end Tsunagi.net
