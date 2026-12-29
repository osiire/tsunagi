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
/-- One for `http` and `https` together: who hides something must not forget one of them. -/
tsu cell shown : Show := showPath
/-- what lines show of a request from now on, in place of its path: a Lean function that gives names and values. **For programs in which a path is a secret**, such as a link that lets in whoever knows it. Say it before anybody can connect -/
tsu function shows (what : Show) -> ok writes shown := ok what

/-! ## What the library calls -/

/-- whether the program has a log at all. The levels can still change while a client is there -/
tsu part used -> yes | no
  log.onInLibrary name="httpLog" level=5
    | no => return no
  return yes
tsu function nobody -> ok (peer : log.Fields) := ok {}
tsu function someone (address : address) -> ok (peer : log.Fields) := ok (({} : log.Fields).and "client" address)

tsu function noted (now : http.Exchange, request : http.Request, began : time) -> ok (now : http.Exchange, note : http.Note) reads shown :=
  let peer := now.note.peer
  let note : http.Note := { peer, began := some began, fields := peer.also fun _ => ("method", log.shown (http.usualMethod request.method)) :: shown request }
  ok { now with note } note
tsu function from_ (now : http.Exchange, peer : log.Fields) -> ok (now : http.Exchange) := ok { now with note := { peer } }
/-- a request is there, and its body perhaps not yet -/
tsu log asked info "asked" (note : http.Note)
/-- whether there can be a line about a request. This is asked at each one, so it is one step, and a short one for a program without a log -/
tsu function wanted -> yes | no reads log.state :=
  if state.used && ((state.settings.least "httpLog.answered").rank < 5 || (state.settings.least "httpLog.asked").rank ≤ 2) then yes else no
/-- from here on it is known when the request came. If nobody wants to know, the clock is not asked -/
tsu part begins (now : http.Exchange, request : http.Request) -> ok (now : http.Exchange)
  wanted
    | no => return ok
  Tsunagi.now
  noted
  asked
  return ok
tsu function unclearNote (now : http.Exchange, peer : log.Fields, began : time) -> ok (now : http.Exchange) := ok { now with note := { peer, began := some began, fields := peer } }
/-- the same for what is no whole request, but gets an answer from the program -/
tsu part unclear (now : http.Exchange, peer : log.Fields) -> ok (now : http.Exchange)
  log.onInLibrary name="httpLog.answered" level=4
    | no => return ok
  Tsunagi.now
  unclearNote
  return ok

/-- From 500 on, the fault is here, and somebody should look. All else anybody can cause. -/
def levelOf (status : Nat) : log.Level := if status ≥ 500 then .error else .info
tsu function rankOf (sent : http.Sent) -> ok (level : nat) := ok (levelOf sent.status).rank
tsu function eventOf (note : http.Note, sent : http.Sent, milliseconds : nat) -> ok (event : log.Event) :=
  let rest := log.Spread.spread sent ++ [("milliseconds", log.shown milliseconds)]
  ok { name := "httpLog.answered", level := levelOf sent.status, message := "answered", fields := log.spreadOver (rest.map (·.1)) note rest }
tsu function noteOf (now : http.Exchange) -> yes (note : http.Note, began : time) | no := match now.note.began with | some began => yes now.note began | none => no
/-- an answer has ended, whole or not. From the status 500 on, the line is an `error` -/
-- Not two `tsu log`: they would have two names, and it is one kind of line.
tsu part answered (now : http.Exchange, sent : http.Sent) -> ok
  noteOf
    | no => return ok
  rankOf
  log.onInLibrary name="httpLog.answered"
    | no => return ok
  elapsed
  eventOf
  clockMilliseconds
  log.add
    | first => log.changes; tell
  return ok
tsu function exchangeOf (out : http.Out) -> ok (now : http.Exchange) := ok out.now
tsu part answeredOut (out : http.Out, sent : http.Sent) -> ok
  exchangeOf
  answered
  return ok
/-- `gone`, if there was a request -/
tsu log gone info "the client went before it had an answer" (note : http.Note)
tsu part left (now : http.Exchange) -> ok
  noteOf
    | no => return ok
  gone
  return ok
/-- the library itself has said no to what was no request. Anybody can cause it, so it is no warning -/
tsu log refused info "this was no request, or it took too long" (peer : log.Fields, status : nat)

end Tsunagi.httpLog
