module
public import TsunagiRedis.Session
/-! To hear what is published. Redis keeps nothing of it, so what is said while we do not listen is gone. **Whoever receives hears of that**, and a program that does not say what to do then does not build. -/

@[expose] public section
namespace Tsunagi.redis

tsu function takeOne (channel : text) -> got (received : Received) | missed | ended | none writes all :=
  if all.left then ended all else
  let { boxes, .. } := all
  let a := { all with boxes := ∅ }
  match boxes[channel]? with
  | .none => none { a with boxes }
  | .some b => match b.take with
    | .none => none { a with boxes }
    | .some (i, b) =>
      let a := { a with boxes := boxes.insert channel b }
      match i with
      | .message m => got m a
      | .missed => missed a
tsu function inbox -> ok (key : nat) := ok inboxBell

/-- the next message of a channel or a pattern, which must be in `Server.channels` or `Server.patterns`. It waits until there is one, also while there is no connection.
`missed`: something may be gone. So read anew what the messages are about: all that is published from now on comes. This is the first thing that everybody hears, then again after each time that the connection was broken, and if more came than `Server.waitMost`. `ended`: somebody has said `leave`.
Each message goes to one task only. If several want it, let one receive it, put it into a cell, and `tell` the others -/
tsu part receive (channel : text) -> got (received : Received) | missed | ended
  inbox
  repeat
    takeOne
      | got => return got
      | missed => return missed
      | ended => return ended
      | none =>
        after seconds=3600
        waitTold
          | told | timeout => continue

end Tsunagi.redis
