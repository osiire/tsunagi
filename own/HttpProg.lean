module
public import Tsunagi public import TsunagiHttp
public section
open Tsunagi
tsu threads 1

def line (i : Nat) : String := s!"{i}: the quick brown fox {i * i % 97} jumps over the lazy dog\n"
def long : String := String.join ((List.range 150).map line)
def huge : String := String.join ((List.range 3000).map line)
tsu function route (request : http.Request) -> ok (answer : http.Answer) :=
  if request.path == "/plain" then ok (.text "hello, world\n")
  else if request.path == "/json" then ok (json.Value.answer (.list ((List.range (10 * request.method.length / 3)).map fun (i : Nat) => .object [("id", (i : json.Value)), ("name", "Ann"), ("tags", .list ["a", "b"])])))
  else if request.path == "/long" then ok (.text long)
  else if request.path == "/huge" then ok (.text huge)
  else ok (.text "not found\n" 404)
tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    route
    http.reply seconds=10
      | over => return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  net.listenOn port=18391
    | failed => print text="the port is in use\n"; exit status=1
  http.limitIdle most=2000
  repeat
    door.next most=2000
      | over | failed => exit status=1
    guest.spawn
