module
public import TsunagiRedis.Session
/-! To publish. Any task can do it, many at once, over the one connection: `carry` in `Session.lean` does the sending. -/

@[expose] public section
namespace Tsunagi.redis

/-- waits until Redis can take it -/
tsu updateWhenBy put (channel : text, body : bytes) -> ok (ticket : nat) | never (why : text) of all :=
  if all.left then never "somebody has said leave" all else
  if !all.link.any Link.ready then wait else
  if channel.isEmpty then never "a channel needs a name" all else
  if all.link.any fun l => body.size > l.server.messageMost then never "the message is too long, see Server.messageMost" all else
  let ticket := all.next
  let a := { all with next := ticket + 1, fates := all.fates.insert ticket .none }
  ok ticket (a.on (·.publish ticket channel body))
tsu function notThere -> ok (why : text) reads all := ok (if all.isOpen then "Redis takes too little" else "there is no connection to Redis")
/-- waits until it is known what has become of it -/
tsu updateWhenBy fateOf (ticket : nat) -> sent | refused (why : text) | unknown (why : text) of all :=
  match all.fates[ticket]? with
  | .some (.some fate) =>
    let { fates, .. } := all
    let a := { all with fates := ∅ }
    let a := { a with fates := fates.erase ticket }
    match fate with | .sent => sent a | .refused why => refused why a | .unknown why => unknown why a
  | _ => wait
tsu function giveUp (ticket : nat) -> ok (why : text) writes all := ok "Redis has not answered in time" { all with fates := all.fates.erase ticket }

/-- tells all who hear this channel at the moment. `sent`: Redis has it, but whoever does not hear it now never gets it, and nobody says how many did. `refused`: nobody gets it. There was no connection for `seconds`, or Redis said no. `unknown`: the connection broke before the answer, or the time was over. It is never published twice by itself -/
tsu part publish (channel : text, body : bytes, seconds : nat) -> sent | refused (why : text) | unknown (why : text)
  after
  put
    | never => return refused
    | late => notThere; return refused
  fateOf
    | sent => return sent
    | refused => return refused
    | unknown => return unknown
    | late => giveUp; return unknown

end Tsunagi.redis
