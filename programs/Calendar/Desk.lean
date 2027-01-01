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
/-- what a browser has to hear that knows all up to change `seen`, and that `shown` are here, as soon as there is something. `gone`: the calendar, or the server is to end -/
tsu updateWhenBy news (key : text, seen : nat, shown : text) -> some (data : bytes, seen : nat, shown : text) | gone reads all, visitors, httpEnd.ending :=
  if ending then gone else match all[key]? with
  | .none => gone
  | .some c =>
    let here := names visitors key
    let data := c.since seen ++ (if here == shown then .empty else http.event here "people")
    if data.isEmpty then wait else some data c.seq here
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

/-! ## Who keeps them -/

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
/-- all wishes that are there, as soon as there is one. `quiet`: nothing changes -/
tsu updateWhenBy gathered (size : nat) -> some (new : room.All, bytes : bytes, outcomes : Outcomes, longer : nat) | quiet (outcomes : Outcomes) of wishes reads room.all :=
  if wishes.isEmpty then wait else
  let (new, bytes, outcomes) := calendar.All.work all wishes.reverse
  if bytes.isEmpty then quiet outcomes [] else some new bytes outcomes (size + bytes.size) []
tsu function same (outcomes : Outcomes) -> ok writes answers := ok (answers.insertMany outcomes)
tsu function accept (new : room.All, outcomes : Outcomes) -> ok writes room.all, answers := ok new (answers.insertMany outcomes)
tsu function refuse (outcomes : Outcomes, why : reason) -> ok writes answers :=
  ok (answers.insertMany (outcomes.map fun (n, o) => (n, match o with | .done _ => .failed why.text | o => o)))
/-- Whether most of the file is old. `least`: how long it was when it was written anew. -/
tsu function tooOld (size : nat, least : nat) -> yes | no := if size > 1000000 + 4 * least then yes else no
tsu function everything -> ok (kept : room.All) reads room.all := ok all
tsu function fileOf (kept : room.All) -> ok (data : bytes) := ok kept.file
tsu queue files of bytes most 1
/-- Puts the new file together, which takes long, and sends it. -/
tsu part maker (kept : room.All, to : files.to) -> done
  fileOf
  files.send
    | ok | full | gone => return done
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
      | late => return idle
      | quiet => same; continue
    append place=size
      | failed => notSaved; refuse; continue
    accept
    grown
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
  repeat
    after seconds=3600
    step
      | idle => continue
    tooOld
      | no => continue
    -- Another task, and so another thread, puts the new file together. Until then all goes on, and what is written meanwhile is remembered.
    everything
    files.open inbox=made
    maker.spawn
    nothing
    after seconds=3
    repeat
      step
        | idle => break
      together
      isOver
        | yes => break
        | no => continue
    files.receive inbox=made data=file
    files.close inbox=made
    whole
    -- If this fails, the old file is still there and right.
    anew data=file
      | failed => notRewritten; later; continue
    sizeOf data=file
    rewritten bytes=size

/-- waits until all is read -/
tsu updateWhen waitOpen -> ok reads isRead := if isRead == 1 then ok else wait

/-! ## Who asks -/

tsu function put (wish : Wish) -> ok (ticket : nat) writes wishes, tickets := ok tickets ((tickets, wish) :: wishes) (tickets + 1)
tsu updateWhen taken (ticket : nat) -> ok (outcome : Outcome) of answers :=
  match answers[ticket]? with | some o => ok o (answers.erase ticket) | none => wait
/-- what became of a wish. If it is `.done`, it is on the disk -/
tsu part settle (wish : Wish) -> ok (outcome : Outcome)
  put
  taken
  return ok

/-- a calendar. `failed` never happens here -/
tsu function known (key : text) -> yes (kept : room.Calendar) | no | failed (answer : http.Answer) reads room.all := match all[key]? with | some c => yes c | none => no

end desk
