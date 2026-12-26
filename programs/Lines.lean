module
public import Tsunagi.Net
/-! Asks servers that answer one line with one line, such as many small databases. Connections are used again: who is done with one puts it into the pool, and the next takes it from there. -/

@[expose] public section
namespace lines
open Tsunagi

tsu pool idle of connection most 50

tsu function keyOf (address : address) -> ok (key : nat) := ok <|
  match address.ip with
  | .four n => n.toNat * 65536 + address.port.toNat
  | .six high low zone => (((high.toNat + 1) * 2 ^ 64 + low.toNat) * 2 ^ 32 + zone.toNat) * 65536 + address.port.toNat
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

/-- `line` ends with a newline, `answer` has none. If an old connection turns out to be broken, the question is asked again, so it must do no harm to ask twice. Who is only slow, or answers nonsense, is not asked again -/
tsu part ask (address : address, line : bytes, seconds : nat) -> ok (answer : bytes) | failed
  keyOf
  repeat
    idle.take it=conn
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
  idle.put it=conn
    | full => close it=conn; return ok
  return ok

end lines
