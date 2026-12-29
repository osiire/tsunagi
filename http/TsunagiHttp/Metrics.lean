module
public import Tsunagi.Metrics
public import TsunagiHttp.Session
/-! For Prometheus: counts what clients got, and answers with all numbers of the program. `keep` does so at an address of its own, so that those who use the program do not see them. It is the same for programs over TLS (`https`), and for those that are no web server at all. -/

@[expose] public section
namespace Tsunagi.httpMetrics

/-- Clients can write anything as a method. Each other one would be a new label. -/
def methodText (method : String) : String := if ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE", "OPTIONS"].contains method then method else "other"

def requests : metrics.Metric := { name := "http_requests_total", help := "Requests that were answered.", kind := .counter, labels := ["method", "route", "status"] }
def durations : metrics.Metric := { name := "http_request_duration_seconds", help := "From the request until the answer was sent.", kind := .histogram, labels := ["method", "route"], bounds := metrics.usualBounds }
def sizes : metrics.Metric := { name := "http_response_bytes_total", help := "Bytes of answers, with their heads.", kind := .counter, labels := ["route"] }
def cuts : metrics.Metric := { name := "http_answers_cut_total", help := "Answers of which the client did not take all.", kind := .counter, labels := ["route"] }
def refusals : metrics.Metric := { name := "http_refused_total", help := "What was no request, or too long or too slow.", kind := .counter, labels := ["status"] }

tsu function entriesOf (route : text, request : http.Request, sent : http.Sent, milliseconds : nat) -> ok (all : metrics.Entries) :=
  let method := methodText request.method
  let all : metrics.Entries := [⟨requests, [method, route, toString sent.status], .add 1⟩, ⟨durations, [method, route], .took milliseconds⟩, ⟨sizes, [route], .add sent.bytes⟩]
  ok (if sent.whole then all else ⟨cuts, [route], .add 1⟩ :: all)
/-- counts an answer, with `next` and with `over`. `route` is a word of the program for what was asked, such as `/orders/{id}`. **Do not take the path of the request**: anybody can ask for any, and each one would be kept -/
tsu part answered (route : text, request : http.Request, sent : http.Sent, milliseconds : nat) -> ok
  entriesOf
  metrics.changeAll
  return ok

tsu function refusal (status : nat) -> ok (all : metrics.Entries) := ok (if status == 0 then [] else [⟨refusals, [toString status], .add 1⟩])
/-- counts what `nextRequest` and `takeBody` give with `over`. With the status 0 the client has just gone, and nothing is counted -/
tsu part refused (status : nat) -> ok
  refusal
  metrics.changeAll
  return ok

/-- The version is part of the type: Prometheus asks for it. -/
def pageType : String := "text/plain; version=0.0.4; charset=utf-8"
tsu function asAnswer (text : text) -> ok (answer : http.Answer) := ok { type := pageType, body := text.toUTF8, packs := true }
/-- all numbers as an answer, for a program that gives them to Prometheus itself. Whoever can ask for it sees them. `keep` is better if the program is open to everybody -/
tsu part page -> ok (answer : http.Answer)
  metrics.page
  asAnswer
  return ok

/-- The first line of a request, up to the path. -/
def wantsPage (request : ByteArray) : Bool := ["GET /metrics ", "GET /metrics?"].any fun s => http.startsWith request s.toUTF8
tsu function wanted (request : bytes) -> yes | no := if wantsPage request then yes else no
tsu function whole (text : text) -> ok (data : bytes) := let body := text.toUTF8; ok (http.headOf 200 body.size pageType ++ body)

/-- one who asks, and one answer. A silent one is let go after two seconds, since the next one waits -/
tsu part one (conn : connection) -> done
  http.readHead seconds=2
    | gone => close it=conn; return done
    | tooLong => http.refuse status=431 body="too long\n"; return done
    | late => http.refuse status=408 body="too slow\n"; return done
  wanted
    | no => http.answer status=404 body="only /metrics is here\n"; return done
  metrics.page
  whole
  http.answerWith seconds=5
    | done | failed => return done

/-- answers at this address to `GET /metrics`, as long as the program runs. It is for a task of its own (`split`), and it is there until the very end, also while `http.drain` waits. It answers one after the other, and without TLS. `failed`: the address cannot be had, for example since another program has it -/
tsu part keep (address : address) -> failed (why : reason)
  metrics.begin
  net.listenAt
    | failed => return failed
  repeat
    after seconds=3600
    waitRead conn=socket
      | timeout => continue
      | err => close it=socket; return failed
    accept
      | again => continue
      -- Too much is open, for example. That can be better soon.
      | err => afterMilliseconds milliseconds=100; sleepUntil; continue
    one

end Tsunagi.httpMetrics
