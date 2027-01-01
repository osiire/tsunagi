module
public import Tsunagi
public import Tsunagi.Metrics
public import TsunagiHttp
public import TsunagiHttp.Metrics
/-! A web server that says how it is, for Prometheus and Grafana. It answers at http://127.0.0.1:18095/, and at http://127.0.0.1:18096/metrics are its numbers: requests and how long they took, processor time, memory, and what it counts itself. `compose.yml` beside this file starts a Prometheus that asks for them every five seconds, and a Grafana with a page of charts. -/

public section
open Tsunagi

namespace shop
/-- `size` is one of three words, and never what somebody has written. -/
tsu counter ordersTaken "orders that were taken" (size : text)
tsu gauge waiting "orders that nobody has looked at yet"
tsu histogram packing "how long it took to pack an order"
end shop

/-- What is asked for, in a word of ours. This is the label `route`, so there are only as many as stand here. -/
tsu function route (request : http.Request) -> start (route : text) | order (route : text) | pack (route : text) | nowhere (route : text) :=
  match request.method, request.path with
  | "GET", "/" => start "/"
  | "POST", "/order" => order "/order"
  | "POST", "/pack" => pack "/pack"
  | _, _ => nowhere "other"
tsu function startPage -> ok (answer : http.Answer) := ok (.html "<!doctype html><meta charset=\"utf-8\"><title>Shop</title><form method=\"post\" action=\"/order\"><input name=\"count\" value=\"1\"> <button>Order</button></form><form method=\"post\" action=\"/pack\"><button>Pack one</button></form>\n")
tsu function nothingHere -> ok (answer : http.Answer) := ok (.text "There is nothing here.\n" 404)
tsu function thanks -> ok (answer : http.Answer) := ok (.goTo "/")
tsu function noSense -> ok (answer : http.Answer) := ok (.text "This is no order.\n" 400)
tsu function sizeOf (body : bytes) -> ok (size : text) | bad :=
  match ((http.formOf body).bind (·.lookup "count")).bind (·.toNat?) with
  | none | some 0 => bad
  | some n => ok (if n < 10 then "small" else if n < 100 then "medium" else "large")

tsu cell orders : nat := 0
tsu update oneMore -> ok of orders := ok (orders + 1)
tsu update oneLess -> ok | none of orders := if orders == 0 then none orders else ok (orders - 1)

/-- the answer, and the word for what was asked -/
tsu part answerTo (conn : http.owing, request : http.Request) -> ok (conn : http.owing, answer : http.Answer, route : text) | over (status : nat)
  route
    | start => startPage; return ok
    | nowhere => nothingHere; return ok
    | pack =>
      now
      oneLess
        | none => thanks; return ok
      -- Here somebody would do the work.
      afterMilliseconds milliseconds=30
      sleepUntil
      elapsed
      shop.packing
      -- Not `shop.waiting` with the number that it was: another task may have said a newer one meanwhile.
      shop.waiting.down
      thanks
      return ok
  http.takeBody most=1000 seconds=5
    | over => return over
  sizeOf
    | bad => noSense; return ok
  shop.ordersTaken
  oneMore
  shop.waiting.up
  thanks
  return ok

tsu function here -> ok (address : address) := ok ⟨.four 0x7f000001, 18096⟩

tsu part forPrometheus -> never
  here
  httpMetrics.keep
  print text="the port for the metrics is in use\n"
  exit status=1

tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => httpMetrics.refused; return done
    now
    answerTo
      | over => httpMetrics.refused; return done
    http.reply seconds=10
      | over => elapsed; httpMetrics.answered; return done
    elapsed
    httpMetrics.answered
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  -- So that they are there from the beginning, and Prometheus sees the first one come.
  shop.ordersTaken.add size="small" amount=0
  shop.ordersTaken.add size="medium" amount=0
  shop.ordersTaken.add size="large" amount=0
  shop.waiting value=0
  forPrometheus.spawn
  net.listenOn port=18095
    | failed => print text="the port is in use\n"; exit status=1
  repeat
    door.next most=200
      | over | failed => exit status=1
    guest.spawn
