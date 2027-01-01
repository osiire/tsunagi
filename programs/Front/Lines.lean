module
public import Tsunagi.Net
/-! Asks servers that answer one line with one line, such as many small databases. Connections are used again: what nobody uses is with a task of its own, which gives it to the next who wants one for this address. -/

@[expose] public section
namespace lines
open Tsunagi

tsu queue handed of connection most 1
tsu queue wishes of handed.to most 1
/-- Where those can be reached who have a connection that nobody uses, each with the key of its address. The last one comes first. -/
abbrev Holders := List (Nat × To)
tsu cell idle : Holders := []

tsu function keyOf (address : address) -> ok (key : nat) := ok <|
  match address.ip with
  | .four n => n.toNat * 65536 + address.port.toNat
  | .six high low zone => (((high.toNat + 1) * 2 ^ 64 + low.toNat) * 2 ^ 32 + zone.toNat) * 65536 + address.port.toNat
tsu function oneOf (key : nat) -> one (holder : wishes.to) | nobody writes idle :=
  match idle.find? (·.1 == key) with
  | some (_, to) => one to (idle.eraseP (·.1 == key))
  | none => nobody idle
/-- there is room for 50 -/
tsu function lies (key : nat, to : wishes.to) -> ok | full writes idle := if idle.length < 50 then ok ((key, to) :: idle) else full idle
tsu function nothing -> ok (answer : bytes) := ok .empty
/-- `more`: something came after the line, so nobody knows what the next answer would be -/
tsu function lineIn (answer : bytes, data : bytes) -> whole (answer : bytes) | part (answer : bytes) | more :=
  let all := answer ++ data
  match all.data.findIdx? (· == 10) with
  | none => if all.size > 65536 then more else part all
  | some i => if i + 1 = all.size then whole (all.extract 0 i) else more

/-- one question on one connection, which is free again after `ok`. `stale`: it broke before any answer came, as an old connection may -/
tsu part askOn (conn : connection, line : bytes, seconds : nat) -> ok (conn : connection, answer : bytes) | stale (conn : handle) | failed (conn : handle)
  net.sendAll data=line
    | failed => return stale
  after
  net.receiveBy most=65536 data=answer
    | eof | failed => return stale
    | late => return failed
  nothing answer=data
  repeat
    lineIn
      | whole => return ok
      | more => return failed
    net.receiveBy most=65536
      | eof | late | failed => return failed

/-- has a connection until somebody wants it -/
tsu part holder (conn : connection, inbox : wishes.inbox) -> done
  wishes.receive data=to
  wishes.close
  handed.send it=conn
    | ok => return done
    | full | gone => close it=conn; return done
tsu part keep (conn : connection, key : nat) -> done
  wishes.open
  lies
    | full => wishes.close; close it=conn; return done
  holder.spawn
  return done
tsu part take (key : nat) -> ok (conn : connection) | none
  oneOf
    | nobody => return none
  handed.open to=mine
  wishes.send to=holder data=mine
    | full | gone => handed.close; return none
  handed.receive it=conn
  handed.close
  return ok

/-- `line` ends with a newline, `answer` has none. If an old connection turns out to be broken, the question is asked again, so it must do no harm to ask twice. Who is only slow, or answers nonsense, is not asked again -/
tsu part ask (address : address, line : bytes, seconds : nat) -> ok (answer : bytes) | failed
  keyOf
  repeat
    take
      | none =>
        net.connectTo
          | failed => return failed
        askOn
          | stale | failed => close it=conn; return failed
        break
    askOn
      | stale => close it=conn; continue
      | failed => close it=conn; return failed
    break
  keep
  return ok

end lines
