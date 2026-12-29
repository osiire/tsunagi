module
public import TsunagiRedis.Session
/-! To publish. Any task can do it, many at once, over the one connection: `carry` in `Session.lean` does the sending. -/

@[expose] public section
namespace Tsunagi.redis

tsu function put (channel : text, body : bytes) -> ok (ticket : nat) | wait | never (why : text) writes all :=
  if all.left then never "somebody has said leave" all else
  if !all.link.any Link.ready then wait all else
  if channel.isEmpty then never "a channel needs a name" all else
  if all.link.any fun l => body.size > l.server.messageMost then never "the message is too long, see Server.messageMost" all else
  let ticket := all.next
  let a := { all with next := ticket + 1, fates := all.fates.insert ticket .none }
  ok ticket (a.on (·.publish ticket channel body))
tsu function notThere -> ok (why : text) reads all := ok (if all.isOpen then "Redis takes too little" else "there is no connection to Redis")
tsu function bellOf (ticket : nat) -> ok (key : nat) := ok (ticketBell ticket)
tsu function fateOf (ticket : nat) -> sent | refused (why : text) | unknown (why : text) | none writes all :=
  let a := { all with fates := all.fates.erase ticket }
  match all.fates[ticket]? with
  | .some (.some .sent) => sent a
  | .some (.some (.refused why)) => refused why a
  | .some (.some (.unknown why)) => unknown why a
  | _ => none all
tsu function giveUp (ticket : nat) -> ok (why : text) writes all := ok "Redis has not answered in time" { all with fates := all.fates.erase ticket }

/-- tells all who hear this channel at the moment. `sent`: Redis has it, but whoever does not hear it now never gets it, and nobody says how many did. `refused`: nobody gets it. There was no connection for `seconds`, or Redis said no. `unknown`: the connection broke before the answer, or the time was over. It is never published twice by itself -/
tsu part publish (channel : text, body : bytes, seconds : nat) -> sent | refused (why : text) | unknown (why : text)
  after
  bells
  repeat
    put
      | ok => break
      | never => return refused
      | wait =>
        waitTold key=state
          | told => continue
          | timeout => notThere; return refused
  tell key=mine
  bellOf
  repeat
    fateOf
      | sent => return sent
      | refused => return refused
      | unknown => return unknown
      | none =>
        waitTold
          | told => continue
          | timeout => giveUp; return unknown

end Tsunagi.redis
