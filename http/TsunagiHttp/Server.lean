module
public import Tsunagi.Net
public import TsunagiHttp.Message
public import TsunagiHttp.Log
/-! Requests and answers, for servers. These are for one request to each connection, which is closed after it. For clients that stay there is `Session.lean`.

Whoever has an `owing` can only answer it with one of the parts here, and only once: they all take it, and the connection does not come back.

All that goes over the connection goes through `net`: so `TsunagiHttp/Https.lean` is this once more, with something else in its place. -/

@[expose] public section

/-! What `http` needs of a connection besides `net`. For TLS see `Https.lean`. -/
namespace Tsunagi.httpDoor

/-- small pieces go out at once, and do not wait until the client has said that it has the last one -/
tsu part atOnce (conn : connection) -> done (conn : connection)
  noDelay
    | err => return done
  return done
/-- who the client is, for the log. Without a log Linux is not asked -/
tsu part who (conn : connection) -> ok (conn : connection, peer : log.Fields)
  httpLog.used
    | no => httpLog.nobody; return ok
  peerAddress
    -- It has gone already, as whoever reads from it will see.
    | err => httpLog.nobody; return ok
  httpLog.someone
  return ok

end Tsunagi.httpDoor

namespace Tsunagi.http

/-! For functions that read a request themselves: `http.decode` takes the `%2F` out of a name, `http.safe` is what a `path`
must be, and `http.plainHeader` makes a text fit for a header. -/

/-- a whole short answer in plain text -/
tsu function respond (status : nat, body : text) -> ok (data : bytes) :=
  let body := body.toUTF8
  ok (headOf status body.size "text/plain; charset=utf-8" ++ body)
/-- the head of an answer -/
tsu function head (status : nat, type : text, size : nat) -> ok (data : bytes) := ok (headOf status size type)
/-- the type of a file, by the end of its name -/
tsu function typeOf (path : path) -> ok (type : text) := ok (contentType path.1.data.toList)
/-- the file that a request names after `start`; one with a `%` is refused -/
tsu function pathIn (request : bytes, start : text) -> ok (path : path) | no :=
  match nameIn request start plain plain_safe with | some p => ok p | none => no
/-- the same, but `%2F` and the like count for what they mean -/
tsu function decodedPathIn (request : bytes, start : text) -> ok (path : path) | no :=
  match nameIn request start decoded decoded_safe with | some p => ok p | none => no

def ends (data : ByteArray) (start : Nat) : Bool :=
  Nat.any (data.size - 3 - start) fun i _ =>
    let i := start + i
    data[i]! == 13 && data[i+1]! == 10 && data[i+2]! == 13 && data[i+3]! == 10

/-- a connection with a request that has got no answer yet -/
tsu state owing of connection with now : Exchange

/-- an answer whose head is sent, and its body not all yet -/
tsu state sending of connection with out : Out

/-- puts a piece behind what came before, and says how many bytes may still come if the head is not complete -/
tsu function headSoFar (first : bytes, second : bytes) -> complete (data : bytes) | part (data : bytes, most : nat) | tooLong :=
  let data := first ++ second
  if ends data (first.size - 3) then complete data
  else if data.size ≥ 4096 then tooLong else part data (4096 - data.size)

tsu function none -> ok (data : bytes) := ok .empty

/-- nobody has looked at what this request says -/
tsu function unread -> ok (now : Exchange) := ok {}
/-- how a piece of the body goes over the connection -/
tsu function portion (out : Out, data : bytes) -> ok (out : Out, data : bytes) | pack (out : Out, packing : gzip.Packing, data : bytes) | nothing (out : Out) | tooMuch :=
  if out.left.any (· < data.size) then tooMuch else
  let out := { out with left := out.left.map (· - data.size) }
  if out.bare || data.isEmpty then nothing out
  else match out.toPack data with
  | some packing => pack out packing data
  | none => let (out, data) := out.wrap data; ok (out.adds data) data
tsu function packedPortion (out : Out, packing : gzip.Packing, data : bytes) -> ok (out : Out, data : bytes) := let (out, data) := out.packed packing data; ok (out.adds data) data
/-- what comes behind the whole body. `short`: some of it is missing -/
tsu function finishing (out : Out) -> send (data : bytes) | nothing | short :=
  if out.bare then nothing
  else if out.left.any (· > 0) then short
  else if out.chunked then send out.stop else nothing
/-- what the client has of an answer that breaks off between two pieces -/
tsu function soFar (out : Out) -> ok (sent : Sent) := ok out.sent
/-- the same, if `data` was on its way -/
tsu function without (out : Out, data : bytes) -> ok (sent : Sent) := ok { out.sent with bytes := out.sent.bytes - data.size }
tsu function wholeOf (out : Out) -> ok (sent : Sent) := ok out.ended
tsu function nowOf (out : Out) -> ok (now : Exchange) := ok out.now

/-- whether something of the client may still be on its way -/
tsu function unfinished (now : Exchange) -> yes | no := if now.unfinished then yes else no
/-- closes after an answer, but not before the client can have it -/
tsu part leave (conn : connection, now : Exchange) -> done
  unfinished
    | yes => net.closeGently seconds=2; return done
  net.close
  return done

/-- `readHead`, but the log does not hear of it -/
tsu part readHead_ (conn : connection, seconds : nat) -> got (conn : owing, request : bytes) | tooLong (conn : owing) | late (conn : owing) | gone (conn : handle)
  after
  none data=request
  net.receiveBy most=4096
    | eof | failed => return gone
    | late => unread; owing.make it=conn; return late
  repeat
    headSoFar first=request second=data data=request
      | complete => unread; owing.make it=conn; return got
      | tooLong => unread; owing.make it=conn; return tooLong
    net.receiveBy
      | eof | failed => return gone
      | late => unread; owing.make it=conn; return late

/-- only for the log: nobody has looked at whether it makes sense -/
tsu function firstLine (request : bytes) -> ok (asked : Request) :=
  let line := ((String.fromUTF8Lossy request).takeWhile (· != '\r')).toString
  ok (match line.splitOn " " with | method :: target :: _ => { method, target } | _ => {})
/-- the head of a request, at most 4096 bytes; a body is not read. `seconds` is for all of it, so a client cannot hold a slot by sending little by little. Behind the head, `request` has what came of the body already, which need not be text -/
tsu part readHead (conn : connection, seconds : nat) -> got (conn : owing, request : bytes) | tooLong (conn : owing) | late (conn : owing) | gone (conn : handle)
  httpDoor.who
  readHead_
    | gone => return gone
    | tooLong => owing.open it=conn; httpLog.unclear; owing.make it=conn; return tooLong
    | late => owing.open it=conn; httpLog.unclear; owing.make it=conn; return late
  owing.open it=conn
  firstLine
  httpLog.from_
  httpLog.wanted
    | no => owing.make it=conn; return got
  httpLog.begins request=asked
  owing.make it=conn
  return got

/-- what came of the body with the head, and how long the body will be; `bad` also for bodies in chunks, and if there is more than one length -/
tsu function bodyBegin (request : bytes) -> ok (body : bytes, size : nat) | bad :=
  let start := (Nat.fold request.size (fun i _ found => if found == 0 && ends (request.extract 0 (i + 1)) (i - 3) then i + 1 else found) 0)
  match String.fromUTF8? (request.extract 0 start) with
  | none => bad
  | some head =>
    let values (name : String) := ((head.splitOn "\r\n").drop 1).filterMap fun l =>
      if l.toLower.startsWith (name ++ ":") then some (l.drop (name.length + 1)).trimAscii.toString else none
    let have_ := request.extract start request.size
    let result (n : Nat) := if have_.size ≤ n then ok have_ n else bad
    match values "transfer-encoding", values "content-length" with
    | [], [] => result 0
    | [], [n] => if n.length ≤ 12 && !n.isEmpty && n.all Char.isDigit then result (n.toNat?.getD 0) else bad
    | _, _ => bad

tsu function bodyLeft (body : bytes, size : nat) -> more (left : nat) | whole :=
  if body.size < size then more (size - body.size) else whole

/-- the body that belongs to `request` from `readHead`, at most `most` bytes; `seconds` is for all of it. After `tooLong` and `bad` answer with `refuse`, since the rest is not read -/
tsu part readBody (conn : owing, request : bytes, most : nat, seconds : nat) -> got (conn : owing, body : bytes) | tooLong (conn : owing) | bad (conn : owing) | late (conn : owing) | gone (conn : handle)
  bodyBegin
    | bad => return bad
  atMost number=size
    | no => return tooLong
  after
  owing.open it=conn
  repeat
    bodyLeft
      | whole => owing.make it=conn; return got
    net.receiveBy most=left
      | eof | failed => httpLog.left; return gone
      | late => owing.make it=conn; return late
    join first=body second=data data=body

/-- what became of an answer that is there as bytes: its status stands behind `HTTP/1.1 ` -/
def sentOf (data : ByteArray) (whole : Bool) : Sent := { status := ((String.fromUTF8Lossy (data.extract 9 12)).toNat?).getD 0, bytes := if whole then data.size else 0, whole }
tsu function wasSent (data : bytes) -> ok (sent : Sent) := ok (sentOf data true)
tsu function notSent (data : bytes) -> ok (sent : Sent) := ok (sentOf data false)
/-- how much of the answer of a server behind has gone on, for the log. Its status is in the first piece -/
tsu function passedNone (piece : bytes) -> ok (sent : Sent) := ok (sentOf piece false)
tsu function passed (sent : Sent, piece : bytes) -> ok (sent : Sent) := ok { sent with bytes := sent.bytes + piece.size }
tsu function passedAll (sent : Sent) -> ok (sent : Sent) := ok { sent with whole := true }

/-- a whole answer that has its head already; closes the connection -/
tsu part answerWith (conn : owing, data : bytes, seconds : nat) -> done | failed
  owing.open it=conn
  net.sendAll
    | failed => close it=conn; notSent; httpLog.answered; return failed
  wasSent
  httpLog.answered
  leave
  return done

/-- the same as `respond`, but `HEAD` gets no body -/
tsu function shortAnswer (now : Exchange, status : nat, body : text) -> ok (data : bytes) :=
  let body := body.toUTF8
  let head := headOf status body.size "text/plain; charset=utf-8"
  ok (if now.head then head else head ++ body)
/-- a whole short answer; closes the connection -/
tsu part answer (conn : owing, status : nat, body : text) -> done
  owing.open it=conn
  shortAnswer
  owing.make it=conn
  answerWith seconds=10
    | failed => return done
  return done

/-- a whole short answer to a request that was not read to its end, for example since it is too long; without this, the client could get an error in place of the answer -/
tsu part refuse (conn : owing, status : nat, body : text) -> done
  respond
  owing.open it=conn
  net.sendAll seconds=2
    | failed => close it=conn; notSent; httpLog.answered; return done
  wasSent
  httpLog.answered
  net.closeGently seconds=2
  return done

tsu function outOf (now : Exchange, status : nat, size : nat, data : bytes) -> ok (out : Out) := ok { sent := { status, bytes := data.size }, left := some size, bare := now.head, now }
/-- sends the head of an answer of `size` bytes, which `more` sends and `end` ends; `failed`: the connection is closed -/
tsu part begin (conn : owing, status : nat, type : text, size : nat, seconds : nat) -> ok (conn : sending) | failed
  head
  owing.open it=conn
  net.sendAll
    | failed => close it=conn; notSent; httpLog.answered; return failed
  outOf
  sending.make it=conn
  return ok

/-- sends a piece; `tooMuch`: there would be more than the head said, and nothing of the piece is sent; `failed`: the connection is closed, and `sent` says what the client has -/
tsu part more (conn : sending, data : bytes, seconds : nat) -> ok (conn : sending) | tooMuch (conn : sending) | failed (sent : Sent)
  sending.open it=conn
  portion
    | tooMuch => sending.make it=conn; return tooMuch
    | nothing => sending.make it=conn; return ok
    | pack => gzip.pieceApart; packedPortion
  net.sendAll
    | failed => without; close it=conn; httpLog.answeredOut; return failed
  sending.make it=conn
  return ok

/-- ends the answer, and closes the connection; `short`: less was sent than the head said, and the client can see that -/
tsu part «end» (conn : sending) -> done | short
  sending.open it=conn
  nowOf
  finishing
    | short => soFar; httpLog.answered; net.close; return short
    | nothing => wholeOf; httpLog.answered; leave; return done
  net.sendAll seconds=10
    | failed => soFar; close it=conn; httpLog.answered; return short
  wholeOf
  httpLog.answered
  leave
  return done

/-- answers 200 with the file, and closes both; `size` is what fileSize said; if the file got shorter meanwhile, the answer ends early -/
tsu part sendFile (conn : owing, file : file, path : path, size : nat, seconds : nat) -> done | failed
  typeOf
  begin status=200
    | failed => close it=file; return failed
  repeat
    readFile left=size
      | done | short | err => break
    more
      | tooMuch => break
      | failed => close it=file; return failed
  close it=file
  «end»
    | short => return failed
  return done

end Tsunagi.http
