module
public import Tsunagi.Net
public import TsunagiHttp.Words
/-! Requests and answers, for servers. Whoever has an `owing` can only answer it with one of the parts here, and only once: they all take it, and the connection does not come back.

All that goes over the connection goes through `net`: so `TsunagiHttp/Https.lean` is this once more, with something else in its place. -/

@[expose] public section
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
tsu state owing of connection

/-- an answer whose head is sent, and `left` bytes of it are not -/
tsu state sending of connection with left : nat

/-- puts a piece behind what came before, and says how many bytes may still come if the head is not complete -/
tsu function headSoFar (first : bytes, second : bytes) -> complete (data : bytes) | part (data : bytes, most : nat) | tooLong :=
  let data := first ++ second
  if ends data (first.size - 3) then complete data
  else if data.size ≥ 4096 then tooLong else part data (4096 - data.size)

tsu function none -> ok (data : bytes) := ok .empty

tsu function minus (left : nat, size : nat) -> ok (left : nat) | less :=
  if size ≤ left then ok (left - size) else less

/-- the head of a request, at most 4096 bytes; a body is not read. `seconds` is for all of it, so a client cannot hold a slot by sending little by little. Behind the head, `request` has what came of the body already, which need not be text -/
tsu part readHead (conn : connection, seconds : nat) -> got (conn : owing, request : bytes) | tooLong (conn : owing) | late (conn : owing) | gone (conn : handle)
  after
  none data=request
  net.receiveBy most=4096
    | eof | failed => return gone
    | late => owing.make it=conn; return late
  repeat
    headSoFar first=request second=data data=request
      | complete => owing.make it=conn; return got
      | tooLong => owing.make it=conn; return tooLong
    net.receiveBy
      | eof | failed => return gone
      | late => owing.make it=conn; return late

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
      | eof | failed => return gone
      | late => owing.make it=conn; return late
    join first=body second=data data=body

/-- a whole answer that has its head already; closes the connection -/
tsu part answerWith (conn : owing, data : bytes, seconds : nat) -> done | failed
  owing.open it=conn
  net.sendAll
    | failed => close it=conn; return failed
  net.close
  return done

/-- a whole short answer; closes the connection -/
tsu part answer (conn : owing, status : nat, body : text) -> done
  respond
  answerWith seconds=10
    | failed => return done
  return done

/-- a whole short answer to a request that was not read to its end, for example since it is too long; without this, the client could get an error in place of the answer -/
tsu part refuse (conn : owing, status : nat, body : text) -> done
  respond
  owing.open it=conn
  net.sendAll seconds=2
    | failed => close it=conn; return done
  net.closeGently seconds=2
  return done

/-- sends the head of an answer of `size` bytes, which `more` sends and `end` ends; `failed`: the connection is closed -/
tsu part begin (conn : owing, status : nat, type : text, size : nat, seconds : nat) -> ok (conn : sending) | failed
  head
  owing.open it=conn
  net.sendAll
    | failed => close it=conn; return failed
  sending.make it=conn left=size
  return ok

/-- sends a piece; `tooMuch`: there would be more than the head said, and nothing of the piece is sent; `failed`: the connection is closed -/
tsu part more (conn : sending, data : bytes, seconds : nat) -> ok (conn : sending) | tooMuch (conn : sending) | failed
  sending.open it=conn
  size
  minus left=left
    | less => sending.make it=conn; return tooMuch
  net.sendAll
    | failed => close it=conn; return failed
  sending.make it=conn
  return ok

/-- closes the connection; `short`: less was sent than the head said, and the client can see that -/
tsu part «end» (conn : sending) -> done | short
  sending.open it=conn
  net.close
  atMost number=left most=0
    | no => return short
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
