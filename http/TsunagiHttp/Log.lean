module
public import TsunagiHttp.Message
/-! The access log. `http` and `https` call these parts themselves, at the one place where a request is there and at those where an answer ends. So a program with `tsu logged main` has these lines without doing anything, and one without a log has none. `.log.conf` says how much there is: `level httpLog = error`, or `off`. -/

@[expose] public section
namespace Tsunagi.httpLog

/-! ## What a line shows of a request -/

/-- What lines show of a request, besides the client and the method. -/
abbrev Show := http.Request → List (String × json.Value)
/-- As much of a path as a line shows. Otherwise a client could fill the log with long ones. -/
def longestPath : Nat := 1000
def pathShown (path : String) : String := if path.utf8ByteSize ≤ longestPath then path else (path.take longestPath).toString ++ "..."
/-- The path. What comes after `?` can have a secret in it more easily, such as the code of a login, and is never shown. -/
def showPath : Show := fun r => [("path", log.shown (pathShown r.path))]
/-- The names that a line has itself. Those count, so nothing else gets one of them. -/
def own : List String := log.reserved ++ ["method", "status", "bytes", "whole", "milliseconds"]
def clean (l : List (String × json.Value)) : List (String × json.Value) := l.filter (!own.contains ·.1)
/-- One for `http` and `https` together: who hides something must not forget one of them. -/
tsu cell shown : Show := showPath
/-- what lines show of a request from now on, in place of its path: a Lean function that gives names and values. **For programs in which a path is a secret**, such as a link that lets in whoever knows it. Say it before anybody can connect -/
tsu function shows (what : Show) -> ok writes shown := ok fun r => clean (what r)

/-! ## What the library calls -/

/-- whether the program has a log at all. The levels can still change while a client is there -/
tsu part used -> yes | no
  log.onInLibrary name="httpLog" level=5
    | no => return no
  return yes
tsu function nobody -> ok (peer : log.Fields) := ok {}
tsu function someone (address : address) -> ok (peer : log.Fields) := ok (({} : log.Fields).and "client" address)

tsu function from_ (now : http.Exchange, peer : log.Fields) -> ok (now : http.Exchange) := ok { now with note := { peer } }

/-! Each step of a part takes about as long as to write a third of a line. So what is only calculated is in one function for each line, also whether its level is on. -/

/-- Whether there can be a line about a request. `http` asks this at each one. -/
def wantedIn (s : log.State) : Bool := s.used && ((s.settings.least "httpLog.answered").rank < 5 || (s.settings.least "httpLog.asked").rank ≤ 2)
tsu function wanted -> yes | no reads log.state := if wantedIn state then yes else no
def put (s : log.State) (e : log.Event) (made : log.Made) (milliseconds : Nat) : log.State :=
  if (s.settings.least e.name).rank ≤ e.level.rank then s.addLine (e.lineWith made) milliseconds else s
/-- Ask this before `put`: whoever still has the old state afterwards makes Lean copy all that waits. -/
def nothing (s : log.State) : Bool := s.lines == 0 && s.lost == 0

/-- The client, the method, and what is shown of the request. If both of these have a name, that of the request counts. -/
def fieldsOf (peer : log.Fields) (request : http.Request) (shown : Show) : List (String × json.Value) :=
  let mine := shown request
  (clean peer.all.get).filter (fun one => !mine.any (·.1 == one.1)) ++ ("method", .text (http.usualMethod request.method)) :: mine
/-- `httpLog.asked`: a request is there, and its body perhaps not yet. From here on it is known when it came -/
tsu function noted (now : http.Exchange, request : http.Request, began : time, milliseconds : nat) -> ok (now : http.Exchange) | first (now : http.Exchange) reads shown writes log.state :=
  let made := log.Made.of (fieldsOf now.note.peer request shown) state.settings.format
  let before := nothing state
  let new := put state { name := "httpLog.asked", level := .info, message := "asked" } made milliseconds
  let now := { now with note := { now.note with began := some began, made } }
  if before && !nothing new then first now new else ok now new
/-- only after `wanted` -/
tsu part begins (now : http.Exchange, request : http.Request) -> ok (now : http.Exchange)
  moment
  noted
    | first => log.changes; tell
  return ok
tsu function unclearNote (now : http.Exchange, peer : log.Fields, began : time) -> ok (now : http.Exchange) reads log.state := ok { now with note := { peer, began := some began, made := .of (clean peer.all.get) state.settings.format } }
/-- the same for what is no whole request, but gets an answer from the program -/
tsu part unclear (now : http.Exchange, peer : log.Fields) -> ok (now : http.Exchange)
  wanted
    | no => return ok
  Tsunagi.now
  unclearNote
  return ok

/-- From 500 on, the fault is here, and somebody should look. All else anybody can cause. -/
def levelOf (status : Nat) : log.Level := if status ≥ 500 then .error else .info
tsu function isNoted (now : http.Exchange) -> yes | no := if now.note.began.isSome then yes else no
/-- `began` is this moment here -/
tsu function ended (now : http.Exchange, sent : http.Sent, began : time, milliseconds : nat) -> ok | first writes log.state :=
  let took := began.ms - (now.note.began.getD began).ms
  let before := nothing state
  let new := put state { name := "httpLog.answered", level := levelOf sent.status, message := "answered", fields := [("status", .int sent.status), ("bytes", .int sent.bytes), ("whole", .bool sent.whole), ("milliseconds", .int took)] } now.note.made milliseconds
  if before && !nothing new then first new else ok new
/-- `httpLog.answered`: an answer has ended, whole or not. From the status 500 on, the line is an `error` -/
tsu part answered (now : http.Exchange, sent : http.Sent) -> ok
  isNoted
    | no => return ok
  moment
  ended
    | first => log.changes; tell
  return ok
tsu function exchangeOf (out : http.Out) -> ok (now : http.Exchange) := ok out.now
tsu part answeredOut (out : http.Out, sent : http.Sent) -> ok
  exchangeOf
  answered
  return ok
tsu function noteOf (now : http.Exchange) -> ok (note : http.Note) := ok now.note
/-- there was a request -/
tsu log gone info "the client went before it had an answer" (note : http.Note)
tsu part left (now : http.Exchange) -> ok
  isNoted
    | no => return ok
  noteOf
  gone
  return ok
/-- the library itself has said no to what was no request. Anybody can cause it, so it is no warning -/
tsu log refused info "this was no request, or it took too long" (peer : log.Fields, status : nat)

end Tsunagi.httpLog
