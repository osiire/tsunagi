module
public import Tsunagi.Syntax
/-! The door of a server: who comes in, how many may be there at once, and that nobody new comes in while the program ends. There is one for the whole program. Whoever comes in gets a `seat`, and has to give it back with `door.leave` on every way: a program that forgets it does not build. -/

@[expose] public section
namespace Tsunagi.door

/-- No longer open. It never opens again. -/
tsu cell shut : Bool := false
/-- How many seats are taken. -/
tsu cell guests : nat := 0
/-- It belongs to one connection, and goes with it into whichever thread there is time. -/
tsu state seat of nothing with number : nat

/-- from now on nobody comes in, and `next` says `over`. `http.drain` and `grpc.drain` do it themselves -/
tsu update stop -> ok of shut := ok true
tsu updateWhenBy stops -> ok reads shut := if shut then ok else wait
/-- waits until there is a seat, and takes it. It is taken before anybody comes in, so that nobody is here who does not count -/
tsu updateWhen room (most : nat) -> ok (number : nat) | over of guests reads shut := if shut then over guests else if guests < max 1 most then ok (guests + 1) (guests + 1) else wait
tsu update rise -> ok of guests := ok (guests - 1)
/-- This computer has no more of something, such as open files. `wait`: somebody is here, who will give something back when they go. -/
tsu function othersHere -> yes (seen : nat) | no reads guests := if guests == 0 then no else yes guests
tsu updateWhenBy fewer (seen : nat) -> ok reads shut, guests := if shut || guests < seen then ok else wait
/-- how many are here -/
tsu function count -> ok (guests : nat) reads guests := ok guests

/-- the next who comes in, with a seat: then `spawn` a part that takes both. No more than `most` are here at a time; whoever comes then has to wait outside. `over`: somebody has said `stop`, and the port is closed already. `failed`: the port is of no use any more, and closed too -/
tsu part next (socket : listener, most : nat) -> ok (socket : listener, conn : connection, seat : seat) | over | failed (why : reason)
  repeat
    room
      | over => close it=socket; return over
    accept
      | ok =>
        seat.make it=seat
        return ok
      | err =>
        rise
        othersHere
          | no => close it=socket; return failed
        after seconds=1
        fewer
          | ok | late => continue
      | again => rise
    after seconds=3600
    stops.orRead conn=socket
      | ok => close it=socket; return over
      | ready | late => continue
      | err => close it=socket; return failed

/-- gives the seat back, when the connection is closed -/
tsu part leave (seat : seat) -> ok
  seat.open it=seat
  rise
  return ok

/-- for `main`, when `next` says `over`: waits until another task ends the program. If `main` were over, the program would be too, with all who still wait for an answer -/
tsu part rest -> never
  repeat
    after seconds=3600
    sleepUntil

end Tsunagi.door
