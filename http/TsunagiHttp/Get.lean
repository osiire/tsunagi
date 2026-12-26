module
public import Tsunagi.Dns
/-! For who asks a web server: one request for each connection, with HTTP/1.0. What an answer says about itself is read here, for any kind
of connection, and `httpClient.get` fetches something small without TLS. It does not follow an answer that names another place. -/

@[expose] public section
namespace Tsunagi.httpClient

/-- What is still missing of the page. If the server does not say, it ends when the connection ends. -/
abbrev Left := Option Nat

def plain (s : String) : Bool := s.toList.all fun c => 0x20 < c.toNat && c.toNat < 0x7f && c != '#'
tsu function nothing -> ok (head : bytes) := ok .empty

/-- Where the lines before the page end. -/
def headEnd (b : ByteArray) (i : Nat) : Option Nat :=
  (List.range' i (b.size - 3 - i)).find? fun i => b.data[i]? == some 13 && b.data[i + 1]? == some 10 && b.data[i + 2]? == some 13 && b.data[i + 3]? == some 10
/-- `good`: the status begins with 2. A page in pieces ("chunked") is not for who asks with HTTP/1.0. -/
def readHead (b : ByteArray) : Option (Bool × Left) := do
  let first :: lines := (← String.fromUTF8? b).splitOn "\r\n" | none
  let _ :: status :: _ := first.splitOn " " | none
  guard (first.startsWith "HTTP/1." && status.length == 3 && status.isNat)
  let fields := lines.map fun l => ((l.takeWhile (· != ':')).toString.toLower, ((l.dropWhile (· != ':')).drop 1).toString.trimAscii.toString)
  guard !(fields.any (·.1 == "transfer-encoding"))
  match fields.filter (·.1 == "content-length") with
  | [] => return (status.startsWith "2", none)
  | [(_, n)] => return (status.startsWith "2", some (← n.toNat?))
  | _ => none
tsu function headIn (head : bytes, data : bytes) -> more (head : bytes) | good (data : bytes, left : Left) | other (data : bytes, left : Left) | bad :=
  let all := head ++ data
  match headEnd all (head.size - 3) with
  | none => if all.size > 65536 then bad else more all
  | some i => match readHead (all.extract 0 i) with
    | none => bad
    | some (true, left) => good (all.extract (i + 4) all.size) left
    | some (false, left) => other (all.extract (i + 4) all.size) left
/-- What of it belongs to the page. -/
tsu function pageIn (data : bytes, left : Left) -> all (data : bytes) | more (data : bytes, left : Left) :=
  match left with
  | none => more data none
  | some n => if data.size ≥ n then all (data.extract 0 n) else more data (some (n - data.size))

/-- What came until now, in pieces: to put them together each time would take long. -/
structure Pieces where
  all : Array ByteArray := #[]
  size : Nat := 0
tsu function noPieces -> ok (pieces : Pieces) := ok {}
tsu function addPiece (pieces : Pieces, data : bytes, most : nat) -> ok (pieces : Pieces) | tooMuch :=
  if pieces.size + data.size > most then tooMuch else ok ⟨pieces.all.push data, pieces.size + data.size⟩
tsu function together (pieces : Pieces) -> ok (data : bytes) := ok (pieces.all.foldl (· ++ ·) (.emptyWithCapacity pieces.size))
tsu function complete (left : Left) -> yes | no := if left.isNone then yes else no

/-- `host` and `path` must not have a space or the end of a line in them -/
tsu function request (host : text, port : nat, path : text) -> ok (data : bytes) | bad :=
  if !(plain host && plain path && path.startsWith "/") then bad else
  let host := if host.contains ':' then s!"[{host}]" else host
  let host := if port == 80 then host else s!"{host}:{port}"
  ok s!"GET {path} HTTP/1.0\r\nHost: {host}\r\nUser-Agent: tsunagi\r\nAccept: */*\r\nConnection: close\r\n\r\n".toUTF8

/-- `http://host:port/path`, of at most `most` bytes. Anybody on the way can read and change it. `failed` also if the server has anything else to say than the page. `seconds` is for connecting to an address, and once for all the rest -/
tsu part get (host : text, port : nat, path : text, server : address, most : nat, seconds : nat) -> got (data : bytes) | failed
  request data=asked
    | bad => return failed
  dns.connectTo
    | failed => return failed
  after
  net.sendAll data=asked
    | failed => close it=conn; return failed
  nothing
  repeat
    net.receiveBy most=65536
      | eof | late => net.close; return failed
      | failed => close it=conn; return failed
    headIn
      | more => continue
      | bad | other => net.close; return failed
      | good => break
  noPieces
  repeat
    pageIn
      | all =>
        net.close
        addPiece
          | tooMuch => return failed
        together
        return got
    addPiece
      | tooMuch => net.close; return failed
    net.receiveBy most=65536
      | got => continue
      | late => net.close; return failed
      | failed => close it=conn; return failed
      | eof =>
        net.close
        complete
          | no => return failed
        together
        return got

end Tsunagi.httpClient
