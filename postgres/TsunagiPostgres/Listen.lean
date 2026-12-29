module
public import TsunagiPostgres.Client
/-! `LISTEN`: the server says at once what others have said with `NOTIFY`, or with `Db.notify`. A connection that listens is `listening`, and can do
nothing else. So give it a task of its own, and ask over other connections.

What was said while nobody listened is lost. So whoever keeps something in memory listens first and then reads it, and does both again after `lost`. -/

@[expose] public section
namespace Tsunagi.postgres

/-- It hears what is said in its channels. There is no transaction. -/
tsu state listening of connection with session : Session

/-- All of it is done, or nothing. PostgreSQL would cut off a name that is too long, and then listen to another channel. -/
tsu function listenTo (channels : texts) -> ok (data : bytes, said : Asked) | bad (problem : Problem) :=
  if channels.isEmpty then bad { message := "there is no channel to listen to" } else
  match channels.find? fun c => c.isEmpty || c.utf8ByteSize > 63 with
  | some c => bad { message := s!"a channel has 1 to 63 bytes, and not {c.utf8ByteSize}" }
  | none =>
    let texts := channels.map fun c => s!"LISTEN {marked c}"
    match texts.mapM fun t => statement t [] with
    | .ok l => ok (l.foldr (· ++ ·) sync) { sql := "; ".intercalate texts }
    | .error p => bad p
tsu function openEars (session : Session) -> ok (session : Session) := ok { session with heard := .some #[] }
tsu function closeEars (session : Session) -> ok (session : Session) := ok { session with heard := none }

/-- from now on the connection hears what is said in these channels. A name is taken as it stands: `Orders` is not `orders`, but for `NOTIFY Orders` in SQL it is, as there is no `"` around it -/
tsu part listen (conn : ready, channels : texts, seconds : nat) -> ok (conn : listening) | refused (conn : ready, problem : Problem) | lost (why : text)
  listenTo
    | bad => return refused
  ready.open it=conn
  -- Something may be said before the server has answered.
  openEars
  exchange
    | lost => return lost
    | inside | spoilt => Tsunagi.close it=conn; outOfStep; return lost
    | refused => closeEars; ready.make it=conn; return refused
    | idle => listening.make it=conn; return ok

/-- What came unasked: what was heard, and what is left, which is a message whose end is not here yet. -/
def heardIn (b : ByteArray) (heard : Array Notice) : Except String (Array Notice × ByteArray) :=
  let rec go : Nat → Nat → Array Notice → Except String (Array Notice × ByteArray)
    | 0, _, _ => .error "this cannot be"
    | fuel + 1, i, heard => match take b i 65536 with
      | .part => .ok (heard, b.extract i b.size)
      | .message kind body next => match kind with
        | 0x4e | 0x53 => go fuel next heard
        | 0x41 => match noticeIn body with
          | some notice => go fuel next (heard.push notice)
          | none => .error "what somebody has said makes no sense"
        | 0x45 => .error s!"the server has ended the connection: {(problemIn body).text}"
        | _ => .error "the server does not speak as PostgreSQL does"
      | _ => .error "the server does not speak as PostgreSQL does"
  go (b.size / 5 + 1) 0 heard
tsu function heard (session : Session) -> some (session : Session, notices : Notices) | none (session : Session) | bad (why : text) :=
  match heardIn session.rest (session.heard.getD #[]) with
  | .error why => bad why
  | .ok (l, rest) => let session := { session with rest, heard := .some #[] }; if l.isEmpty then none session else some session l.toList
tsu function more (session : Session, data : bytes) -> ok (session : Session) := ok { session with rest := session.rest ++ data }

/-- waits until something is said, for at most `seconds`; with 0 it only looks. `some`: all that has come by now, in its order. `none` does not say that the server is still there: ask `stillThere` for that -/
tsu part waitNotices (conn : listening, seconds : nat) -> some (conn : listening, notices : Notices) | none (conn : listening) | lost (why : text)
  listening.open it=conn
  after
  repeat
    heard
      | some => listening.make it=conn; return some
      | bad => Tsunagi.close it=conn; return lost
      | none =>
        net.receiveBy most=65536
          | late => listening.make it=conn; return none
          | eof => Tsunagi.close it=conn; wentAway; return lost
          | failed => Tsunagi.close it=conn; textOf; return lost
          | got => more

/-- asks the server for a sign of life. If its computer, or the way to it, is gone without a word, only this shows it. What is said meanwhile comes with the next `waitNotices` -/
tsu part stillThere (conn : listening, seconds : nat) -> ok (conn : listening) | lost (why : text)
  listening.open it=conn
  word sql="select 1"
  exchange
    | lost => return lost
    | inside | spoilt => Tsunagi.close it=conn; outOfStep; return lost
    | refused => Tsunagi.close it=conn; whyOf; return lost
    | idle => listening.make it=conn; return ok

/-- says goodbye, and closes -/
tsu part closeListening (conn : listening) -> closed
  listening.open it=conn
  goodbye
  net.sendAll seconds=1
    | failed => Tsunagi.close it=conn; return closed
  net.close
  return closed

end Tsunagi.postgres
