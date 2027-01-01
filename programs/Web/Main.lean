module
public import TsunagiHttp
/-! What `http` can do for clients that stay: serves the files below the directory where it runs, takes uploads of any size, tells browsers what is new while they wait (`EventSource`), and sends an answer whose length it does not know at the begin. `web`, then open http://127.0.0.1:18084/ -/

public section
open Tsunagi

/-- The sum of all bytes, so that whoever sent them can compare. -/
def add (sum : Nat) (data : ByteArray) : Nat := data.foldl (fun a b => (a * 31 + b.toNat) % 1000003) sum

tsu function route (request : http.Request) -> file (path : path) | upload | numbers (most : nat) | echo | events | say | large | small | missing (answer : http.Answer) :=
  if request.path == "/upload" && request.method == "POST" then upload
  else if request.path == "/echo" && request.method == "POST" then echo
  else if request.path.startsWith "/numbers/" && request.reads then numbers (min 1000000 (((request.path.drop 9).toString.toNat?).getD 0))
  else if request.path == "/events" && request.reads then events
  else if request.path == "/say" && request.method == "POST" then say
  else if request.path == "/large" then large
  else if request.path == "/small" then small
  else match (http.fileOf.run request "/").1 with
    | .inl (p, _) => file p
    | .inr _ => missing (.text "not found\n" 404)
tsu function notFound -> ok (answer : http.Answer) := ok (.text "not found\n" 404)

tsu function nothing -> ok (size : nat, sum : nat) := ok 0 7
tsu function count (size : nat, sum : nat, data : bytes) -> ok (size : nat, sum : nat) := ok (size + data.size) (add sum data)
tsu function counted (size : nat, sum : nat) -> ok (answer : http.Answer) := ok (.text s!"{size} {sum}\n")
tsu function broken -> ok (answer : http.Answer) := ok (.text "This upload makes no sense.\n" 400)
tsu function late -> ok (answer : http.Answer) := ok (.text "This upload took too long.\n" 408)
tsu function large -> ok (answer : http.Answer) := ok (http.Answer.html (String.join (List.replicate 20000 "<p>all the same</p>\n"))).packed
tsu function small -> ok (answer : http.Answer) := ok ((http.Answer.html (String.join (List.replicate 100 "<p>all the same</p>\n"))).with "ETag" "\"1\"").packed
tsu function same (body : bytes) -> ok (answer : http.Answer) := ok { type := "application/octet-stream", body }

/-- adds up what comes, without keeping it -/
tsu part upload (conn : http.owing) -> done (conn : http.owing, answer : http.Answer) | gone
  nothing
  after seconds=600
  repeat
    http.takePiece
      | whole => counted; return done
      | bad => broken; return done
      | late => late; return done
      | gone => close it=conn; return gone
    count

tsu function next (at_ : nat, most : nat) -> ok (data : bytes, at_ : nat) | done :=
  if at_ ≥ most then done else
  let last := min most (at_ + 1000)
  ok (String.join ((List.range' at_ (last - at_)).map fun n => s!"{n}\n")).toUTF8 last

/-- the answer, with the first of them in it -/
tsu function start (most : nat) -> ok (answer : http.Answer, at_ : nat) :=
  match (next.run 0 most).1 with
  | .inl (data, at_, _) => ok { http.Answer.text "" with body := data, packs := true } at_
  | .inr _ => ok (http.Answer.text "").packed 0

/-- numbers, one to a line, made while they are sent -/
tsu part numbers (conn : http.owing, most : nat) -> next (conn : http.client) | over
  start
  http.replyStream seconds=5
    | over => return over
  repeat
    next
      | done => break
    http.more seconds=5
      | tooMuch => http.breakOff; return over
      | failed => return over
  http.last seconds=5
    | over => return over
  return next

/-- What was said, and how much that was in all. Only the last hundred are kept. -/
structure Said where
  count : Nat := 0
  last : Array String := #[]
tsu cell said : Said := {}
tsu function keep (body : bytes) -> ok (answer : http.Answer) | noText writes said :=
  match String.fromUTF8? body with
  | none => noText said
  | some s => ok (.text "said\n") ⟨said.count + 1, (said.last.push s).extract (said.last.size - 99) (said.last.size + 1)⟩
tsu function noText -> ok (answer : http.Answer) := ok (.text "This is no text.\n" 400)
/-- Who comes again says what it has seen. Others hear only what is new. -/
tsu function listening (request : http.Request) -> ok (answer : http.Answer, seen : nat) reads said :=
  let seen := ((request.header "last-event-id").bind (·.toNat?)).getD said.count
  ok { type := "text/event-stream", headers := [("Cache-Control", "no-cache")], body := http.quietEvent } (min seen said.count)
tsu updateWhenBy news (seen : nat) -> some (data : bytes, seen : nat) | over reads said, httpEnd.ending :=
  if ending then over else if seen ≥ said.count then wait else
  let first := max seen (said.count - said.last.size)
  some (http.event (said.last[first - (said.count - said.last.size)]!) (id := toString (first + 1))) (first + 1)
tsu function quiet -> ok (data : bytes) := ok http.quietEvent

/-- tells one browser all that is said, until it goes -/
tsu part events (conn : http.owing, request : http.Request) -> over
  listening
  http.replyStream seconds=5
    | over => return over
  repeat
    after seconds=2
    news.orRead
      | over | err => http.breakOff; return over
      | ready =>
        http.heard
          | over => return over
        continue
      | late => quiet
    http.more seconds=5
      | tooMuch => http.breakOff; return over
      | failed => return over

tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=5 seconds=2
      | over => return done
    route
      | file =>
        http.replyFile cache="no-cache" seconds=5
          | next => continue
          | over => return done
          | missing => notFound
      | upload =>
        upload
          | gone => return done
      | events =>
        events
        return done
      | say =>
        http.takeBody most=10000 seconds=2
          | over => return done
        keep
          | noText => noText
      | large => large
      | small => small
      | echo =>
        http.takeBody most=1000000 seconds=2
          | over => return done
        same
      | numbers =>
        numbers
          | over => return done
        continue
    http.reply seconds=5
      | over => return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=18084
    | failed => print text="the port is in use\n"; exit status=1
  http.limitIdle most=40
  repeat
    door.next most=60
      | over | failed => exit status=1
    guest.spawn
