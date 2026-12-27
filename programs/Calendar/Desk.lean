module
public import Calendar.Data
public import Calendar.Log
/-! `room` is what browsers look at, whoever keeps it. `desk` keeps the calendars in the file `.calendars`. Browsers only wish for changes. One task takes all wishes that are there, sees what becomes of them, has another thread write that to the disk, and only then is it true. So nobody hears of a change that a power cut could take back, two people cannot change the same at the same moment, and while the disk works on some wishes, the next ones gather. -/

@[expose] public section
open Tsunagi

/-! ## What browsers look at -/
namespace room


abbrev All := calendar.All
abbrev Calendar := calendar.Calendar
structure Visitor where
  number : Nat
  key : String
  name : String
abbrev Visitors := List Visitor

/-- All that is saved, and nothing else: whoever keeps the calendars puts it here when that is sure. -/
tsu cell all : All := {}
/-- Who looks at a calendar now. -/
tsu cell visitors : Visitors := []
tsu cell visits : nat := 0

def names (all : Visitors) (key : String) : String := json.Value.line (.list ((((all.filter (·.key == key)).reverse.map (·.name)).take 100).map .text))
tsu function enter (key : text, name : text) -> ok (visitor : nat) writes visitors, visits := ok visits (⟨visits, key, name⟩ :: visitors) (visits + 1)
tsu function leave (visitor : nat) -> ok writes visitors := ok (visitors.filter (·.number != visitor))
/-- what a browser has to hear that knows all up to change `seen`, and that `shown` are here. To look and then to wait is safe: no other task runs in between -/
tsu function news (key : text, seen : nat, shown : text) -> some (data : bytes, seen : nat, shown : text) | none | gone reads all, visitors :=
  match all[key]? with
  | .none => gone
  | .some c =>
    let here := names visitors key
    let data := c.since seen ++ (if here == shown then .empty else http.event here "people")
    if data.isEmpty then none else some data c.seq here
end room

/-! ## Who keeps them -/
namespace desk

abbrev Wish := calendar.Wish
abbrev Outcome := calendar.Outcome
abbrev Wishes := List (Nat × calendar.Wish)
abbrev Outcomes := List (Nat × calendar.Outcome)
abbrev Answers := Std.TreeMap Nat calendar.Outcome
/-- The newest is first. -/
tsu cell wishes : Wishes := []
tsu cell tickets : nat := 0
/-- What became of wishes, until somebody takes it. -/
tsu cell answers : Answers := {}
tsu cell isRead : nat := 0

/-! ## What it logs -/

tsu log opened info "the calendars were read" (calendars : nat, bytes : nat)
tsu log cutOff warn "the end of .calendars could not be read, perhaps after a power cut. It is now in .calendars.cut" (bytes : nat)
tsu log notSaved error "changes could not be saved, and those who wanted them were told" (why : reason)
tsu log rewritten info "the file .calendars was written anew" (bytes : nat)
tsu log notRewritten warn "the file .calendars could not be written anew. The old one stays, and is right" (why : reason)

/-! ## Who keeps them. Key 1: there are wishes. Key 2: there are outcomes. Key 3: there is something new to see. -/

tsu function restore (data : bytes) -> ok (size : nat, cut : bytes) | bad writes room.all :=
  match calendar.readFile data with
  | some (new, size) => ok size (data.extract size data.size) new
  | none => bad all
tsu function nothing -> ok (since : bytes) := ok .empty
tsu function together (since : bytes, bytes : bytes) -> ok (since : bytes) := ok (since ++ bytes)
tsu function whole (file : bytes, since : bytes) -> ok (file : bytes) := ok (file ++ since)
tsu function empty -> ok (data : bytes) := ok calendar.firstRecord
tsu function isOpen -> ok writes isRead := ok 1
tsu function anyCut (cut : bytes) -> yes | no := if cut.isEmpty then no else yes
/-- `quiet`: nothing changes -/
tsu function gathered (size : nat) -> some (new : room.All, bytes : bytes, outcomes : Outcomes, longer : nat) | quiet (outcomes : Outcomes) | none reads room.all writes wishes :=
  if wishes.isEmpty then none [] else
  let (new, bytes, outcomes) := calendar.All.work all wishes.reverse
  if bytes.isEmpty then quiet outcomes [] else some new bytes outcomes (size + bytes.size) []
tsu function same (outcomes : Outcomes) -> ok writes answers := ok (answers.insertMany outcomes)
tsu function accept (new : room.All, outcomes : Outcomes) -> ok writes room.all, answers := ok new (answers.insertMany outcomes)
tsu function refuse (outcomes : Outcomes, why : reason) -> ok writes answers :=
  ok (answers.insertMany (outcomes.map fun (n, o) => (n, match o with | .done _ => .failed why.text | o => o)))
/-- Whether most of the file is old. `least`: how long it was when it was written anew. -/
tsu function tooOld (size : nat, least : nat) -> yes | no := if size > 1000000 + 4 * least then yes else no
tsu function everything -> ok (kept : room.All) reads room.all := ok all
tsu function fileOf (kept : room.All) -> ok (data : bytes) apart := ok kept.file
tsu function sizeOf (data : bytes) -> ok (size : nat, least : nat) := ok data.size data.size
tsu function justOpened (size : nat) -> ok (least : nat) := ok (size / 4)
tsu function grown (longer : nat) -> ok (size : nat) := ok longer
tsu function later (size : nat) -> ok (least : nat) := ok size

/-- writes at the end. What a failed try may have left there is cut off first, so it never counts -/
tsu part append (place : nat, bytes : bytes) -> ok | failed (why : reason) apart
  openData name=".calendars"
    | err => return failed
  resize size=place
    | err => close it=data; return failed
  writeAt
    | err => close it=data; return failed
  dataToDisk
    | err => close it=data; return failed
  close it=data
  return ok
tsu part anew (data : bytes) -> ok | failed (why : reason) apart
  saveToDisk name=".calendars"
    | err => return failed
  return ok

tsu function cannotRead (why : reason) -> ok (why : text) := ok why.text
tsu function unreadable -> ok (why : text) := ok ".calendars is not a file of this program. It stops, so as not to write over it"
tsu function twice -> ok (why : text) := ok "another one runs in this directory"
tsu function howMany -> ok (calendars : nat) reads room.all := ok all.size

/-- does the next wishes. `idle`: there were none until `deadline` -/
tsu part step (size : nat, deadline : time) -> ok (size : nat, bytes : bytes) | idle
  repeat
    gathered
      | none =>
        waitTold key=1
          | told => continue
          | timeout => return idle
      | quiet => same; tell key=2; continue
    append place=size
      | failed => notSaved; refuse; tell key=2; continue
    accept
    grown
    tell key=2
    tell key=3
    return ok

/-- the only task that writes. It ends only if it cannot begin -/
tsu part keep -> failed (why : text)
  openData name=".calendars.lock"
    | err => cannotRead; return failed
  -- It stays open and locked as long as the program runs.
  lock
    | taken => close it=data; twice; return failed
    | err => close it=data; cannotRead; return failed
  loadFile name=".calendars" data=file
    | missing =>
      empty data=file
      saveToDisk name=".calendars" data=file
        | err => close it=data; cannotRead; return failed
    | err => close it=data; cannotRead; return failed
  restore data=file
    | bad => close it=data; unreadable; return failed
  anyCut
    | yes =>
      saveToDisk name=".calendars.cut" data=cut
        | err => close it=data; cannotRead; return failed
      Tsunagi.size data=cut size=bytes
      cutOff
  howMany
  opened bytes=size
  justOpened
  isOpen
  tell key=2
  repeat
    after seconds=3600
    step
      | idle => continue
    tooOld
      | no => continue
    -- Another thread puts the new file together. Until then all goes on, and what is written meanwhile is remembered.
    everything
    fileOf.begin it=job
    nothing
    after seconds=3
    repeat
      step
        | idle => break
      together
      isOver
        | yes => break
        | no => continue
    fileOf.await it=job data=file
    whole
    -- If this fails, the old file is still there and right.
    anew data=file
      | failed => notRewritten; later; continue
    sizeOf data=file
    rewritten bytes=size

/-- waits until all is read -/
tsu function ready -> yes | no reads isRead := if isRead == 1 then yes else no
tsu part waitOpen -> ok
  repeat
    ready
      | yes => return ok
      | no =>
        after seconds=60
        waitTold key=2
          | told | timeout => continue

/-! ## Who asks -/

tsu function put (wish : Wish) -> ok (ticket : nat) writes wishes, tickets := ok tickets ((tickets, wish) :: wishes) (tickets + 1)
tsu function taken (ticket : nat) -> yes (outcome : Outcome) | no writes answers :=
  match answers[ticket]? with | some o => yes o (answers.erase ticket) | none => no answers
/-- what became of a wish. If it is `.done`, it is on the disk -/
tsu part settle (wish : Wish) -> ok (outcome : Outcome)
  put
  tell key=1
  repeat
    taken
      | yes => return ok
      | no =>
        after seconds=60
        waitTold key=2
          | told | timeout => continue

/-- a calendar. `failed` never happens here -/
tsu function known (key : text) -> yes (kept : room.Calendar) | no | failed (answer : http.Answer) reads room.all := match all[key]? with | some c => yes c | none => no

end desk
