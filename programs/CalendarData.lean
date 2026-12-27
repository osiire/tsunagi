module
public import Texts
public import Std.Data.TreeMap
public import Std.Time.DateTime
/-! What a shared calendar is: its events, the rules by which they change, and how it all is in a file, in JSON for the browser, and in iCalendar for other programs. Plain Lean, nothing here asks Linux for anything. -/

@[expose] public section
namespace calendar
open Tsunagi

/-! ## Days and times

`2026-12-27` for a whole day, and `2026-12-27T10:30` for a moment in it. They are what a clock on the wall shows: there is no time zone. Written like this, the earlier one is also the smaller text. -/

def digits (l : List Char) : Option Nat := if !l.isEmpty && l.all (fun c => '0' ≤ c && c ≤ '9') then (String.ofList l).toNat? else none
def daysIn (year month : Nat) : Nat :=
  if month == 2 then (if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28)
  else if [4, 6, 9, 11].contains month then 30 else 31
def readDay (l : List Char) : Option (Nat × Nat × Nat) := do
  let [a, b, c, d, '-', e, f, '-', g, h] := l | none
  let year ← digits [a, b, c, d]; let month ← digits [e, f]; let day ← digits [g, h]
  guard (1900 ≤ year && 1 ≤ month && month ≤ 12 && 1 ≤ day && day ≤ daysIn year month)
  return (year, month, day)
def isDay (s : String) : Bool := (readDay s.toList).isSome
def isMoment (s : String) : Bool :=
  let l := s.toList
  (readDay (l.take 10)).isSome && match l.drop 10 with
    | ['T', a, b, ':', c, d] => (match digits [a, b], digits [c, d] with | some h, some m => h < 24 && m < 60 | _, _ => false)
    | _ => false
def dayOf (s : String) : String := String.ofList (s.toList.take 10)
def padded (width n : Nat) : String := let s := toString n; String.ofList (List.replicate (width - s.length) '0') ++ s
/-- The day after a day. -/
def tomorrow (s : String) : String :=
  match readDay s.toList with
  | none => s
  | some (y, m, d) =>
    let (y, m, d) := if d < daysIn y m then (y, m, d + 1) else if m < 12 then (y, m + 1, 1) else (y + 1, 1, 1)
    s!"{padded 4 y}-{padded 2 m}-{padded 2 d}"

/-! ## Events -/

structure Event where
  /-- The browser makes it. So whoever does not know whether something was saved can send it again, and it is there once. -/
  id : String
  /-- The number of the change that made it so, or in a wish: of the one that the browser has seen, 0 for a new event. -/
  rev : Nat
  title : String
  start : String
  /-- For whole days the last one, which belongs to it. -/
  stop : String
  /-- Empty, `daily`, `weekly`, `monthly` or `yearly`. -/
  repeats : String := ""
  /-- The last day on which it can begin again, or empty. -/
  till : String := ""
  color : Nat := 0
  note : String := ""
  /-- Who wrote it last, as they call themselves. -/
  author : String := ""

def isId (s : String) : Bool := 8 ≤ s.length && s.length ≤ 40 && s.all fun c => c.isAlphanum && c.val < 128
def Event.fits (e : Event) : Bool :=
  isId e.id && !e.title.isEmpty && e.title.length ≤ 200 && e.note.length ≤ 4000 && e.author.length ≤ 40 && e.color < 8
  && ((isDay e.start && isDay e.stop) || (isMoment e.start && isMoment e.stop)) && !(decide (e.stop < e.start))
  && ["", "daily", "weekly", "monthly", "yearly"].contains e.repeats
  && (e.till.isEmpty || (!e.repeats.isEmpty && isDay e.till && !(decide (e.till < dayOf e.start))))
/-- Whether they say the same, no matter who wrote it and when. -/
def Event.same (a b : Event) : Bool :=
  a.title == b.title && a.start == b.start && a.stop == b.stop && a.repeats == b.repeats && a.till == b.till && a.color == b.color && a.note == b.note

/-- For the browser. -/
def Event.json (e : Event) : http.Json :=
  .object [("id", e.id), ("rev", e.rev), ("color", e.color), ("title", e.title), ("start", e.start), ("stop", e.stop), ("repeats", e.repeats), ("till", e.till), ("note", e.note), ("author", e.author)]

/-! ## Changes -/

inductive Change
  /-- A new calendar. -/
  | new (name : String)
  | rename (name author : String)
  | put (e : Event)
  | remove (id author : String)

structure Calendar where
  name : String := ""
  /-- The number of the last change. -/
  seq : Nat := 0
  events : Std.TreeMap String Event := {}
  /-- What browsers are told about the last changes, with their numbers. The newest is at the end. It is not in the file: who has missed more gets everything. -/
  last : Array (Nat × ByteArray) := #[]
/-- By their keys. Whoever knows the key of a calendar can read and change it. -/
abbrev All := Std.TreeMap String Calendar

def Change.told (c : Change) (seq : Nat) : ByteArray :=
  let id := toString seq
  match c with
  | .new name => http.Json.event (.object [("name", name), ("author", "")]) "name" id
  | .rename name author => http.Json.event (.object [("name", name), ("author", author)]) "name" id
  | .put e => { e with rev := seq }.json.event "put" id
  | .remove event author => http.Json.event (.object [("rev", seq), ("id", event), ("author", author)]) "remove" id
def keepLast : Nat := 200
/-- The calendar after change number `seq`. -/
def Calendar.on (c : Calendar) (seq : Nat) (change : Change) : Calendar :=
  let last := (if c.last.size < 2 * keepLast then c.last else c.last.extract keepLast c.last.size).push (seq, change.told seq)
  let c := { c with seq := max c.seq seq, last }
  match change with
  | .new name | .rename name _ => { c with name }
  | .put e => { c with events := c.events.insert e.id { e with rev := seq } }
  | .remove id _ => { c with events := c.events.erase id }

/-- What a browser wants. -/
inductive Wish
  | new (key name : String)
  | rename (key name author : String)
  | put (key : String) (e : Event)
  /-- `seen`: the `rev` of the event that they saw. -/
  | remove (key id : String) (seen : Nat) (author : String)
def Wish.key : Wish → String | .new key _ | .rename key _ _ | .put key _ | .remove key _ _ _ => key
inductive Outcome
  /-- It is so, and on the disk. -/
  | done (now : Option Event)
  /-- Somebody else was first. This is what is there now, if it is there. -/
  | conflict (now : Option Event)
  | missing
  | full
  | failed (why : String)

def mostCalendars : Nat := 1000
def mostEvents : Nat := 5000

/-- What becomes of a wish. Only `.inr` changes anything. -/
def Calendar.decide (c : Calendar) : Wish → Outcome ⊕ Change
  | .new .. => .inl .missing
  | .rename _ name author => if name == c.name then .inl (.done none) else .inr (.rename name author)
  | .put _ e => match c.events[e.id]? with
    | none => if e.rev != 0 then .inl (.conflict none) else if c.events.size ≥ mostEvents then .inl .full else .inr (.put e)
    | some old => if old.same e then .inl (.done (some old)) else if old.rev != e.rev then .inl (.conflict (some old)) else .inr (.put e)
  | .remove _ id seen author => match c.events[id]? with
    | none => .inl (.done none)
    | some old => if old.rev != seen then .inl (.conflict (some old)) else .inr (.remove id author)

/-- **Nobody writes over what they have not seen**: an event changes only for who names the change that made it as it is. -/
theorem Calendar.put_seen (c : Calendar) (key : String) (e old : Event) (change : Change)
    (there : c.events[e.id]? = some old) (yes : c.decide (.put key e) = .inr change) : old.rev = e.rev := by
  simp only [Calendar.decide, there] at yes
  split at yes
  · cases yes
  · split at yes
    · cases yes
    · rename_i same; simpa using same
/-- The same for who takes one away. -/
theorem Calendar.remove_seen (c : Calendar) (key id author : String) (seen : Nat) (old : Event) (change : Change)
    (there : c.events[id]? = some old) (yes : c.decide (.remove key id seen author) = .inr change) : old.rev = seen := by
  simp only [Calendar.decide, there] at yes
  split at yes
  · cases yes
  · rename_i same; simpa using same

/-! ## The file: one record after the other -/

/-- FNV-1a. A record that was cut off by a power cut must not be taken for a real one. -/
def checksum (b : ByteArray) : UInt32 := b.foldl (fun h c => (h ^^^ c.toUInt32) * 16777619) 2166136261
def number (n : UInt32) : ByteArray := ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩
def numberAt (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat + 256 * (b[i + 1]!.toNat + 256 * (b[i + 2]!.toNat + 256 * b[i + 3]!.toNat))
/-- The checksum, the length, and the fields with tabs between them. -/
def record (fields : List String) : ByteArray :=
  let body := ("\t".intercalate (fields.map packed)).toUTF8
  let rest := number (.ofNat body.size) ++ body
  number (checksum rest) ++ rest
/-- How each file of this program begins. -/
def firstRecord : ByteArray := record ["tsunagi calendars", "1"]

def Change.record (key : String) (seq : Nat) (c : Change) : ByteArray :=
  calendar.record (key :: toString seq :: match c with
    | .new name => ["new", name]
    | .rename name author => ["name", name, author]
    | .put e => ["put", e.id, e.title, e.start, e.stop, e.repeats, e.till, toString e.color, e.note, e.author]
    | .remove id author => ["remove", id, author])
def readChange (body : ByteArray) : Option (String × Nat × Change) := do
  let key :: seq :: rest := ← ((← String.fromUTF8? body).splitOn "\t").mapM (fun s => unpacked s.toList []) | none
  let change ← match rest with
    | ["new", name] => some (.new name)
    | ["name", name, author] => some (.rename name author)
    | ["put", id, title, start, stop, repeats, till, color, note, author] => return (key, ← seq.toNat?, .put { id, rev := 0, title, start, stop, repeats, till, color := ← color.toNat?, note, author })
    | ["remove", id, author] => some (.remove id author)
    | _ => none
  return (key, ← seq.toNat?, change)
def All.on (all : All) (key : String) (seq : Nat) (c : Change) : All := all.insert key ((all[key]?.getD {}).on seq c)

/-- Reads all whole records, and says where they end. -/
partial def readFrom (b : ByteArray) (at_ : Nat) (all : All) : All × Nat :=
  if at_ + 8 > b.size then (all, at_) else
  let end_ := at_ + 8 + numberAt b (at_ + 4)
  if end_ > b.size || checksum (b.extract (at_ + 4) end_) != .ofNat (numberAt b at_) then (all, at_) else
  match readChange (b.extract (at_ + 8) end_) with
  | some (key, seq, c) => readFrom b end_ (all.on key seq c)
  | none => (all, at_)
def readFile (b : ByteArray) : Option (All × Nat) :=
  if b.extract 0 firstRecord.size != firstRecord then none
  else
    let (all, size) := readFrom b firstRecord.size {}
    -- What was told before the start is told to nobody again.
    some (all.map fun _ c => { c with last := #[] }, size)
/-- A file with what there is now, and nothing of how it came about. -/
def All.file (all : All) : ByteArray :=
  all.foldl (init := firstRecord) fun out key c =>
    c.events.foldl (init := out ++ (Change.new c.name).record key c.seq) fun out _ e => out ++ (Change.put e).record key e.rev

/-- Does wishes one after the other. What it gives is not true before `new` is on the disk. -/
def All.work (all : All) (wishes : List (Nat × Wish)) : All × ByteArray × List (Nat × Outcome) :=
  wishes.foldl (init := (all, .empty, [])) fun (all, bytes, outcomes) (ticket, wish) =>
    let say (o : Outcome) := (all, bytes, (ticket, o) :: outcomes)
    let go (c : Change) (seq : Nat) :=
      let new := all.on wish.key seq c
      (new, bytes ++ c.record wish.key seq, (ticket, .done (match c with | .put e => (new[wish.key]?).bind (·.events[e.id]?) | _ => none)) :: outcomes)
    match wish, all[wish.key]? with
    | .new _ name, none => if all.size ≥ mostCalendars then say .full else go (.new name) 1
    | _, none => say .missing
    | _, some c => match c.decide wish with | .inl o => say o | .inr change => go change (c.seq + 1)

/-! ## What browsers send and get -/

/-- One line of text. -/
def line (s : String) : String := (((cleaned s).map fun c => if c == '\n' || c == '\t' then ' ' else c).trimAscii).toString
def readWish (act key : String) (body : ByteArray) : Option Wish := do
  let f ← http.formOf body
  let get (x : String) := (f.lookup x).getD ""
  let author := line (get "author")
  guard (author.length ≤ 40)
  match act with
  | "name" => let name := line (get "name"); guard (!name.isEmpty && name.length ≤ 100); return .rename key name author
  | "remove" => return .remove key (get "id") (← (get "rev").toNat?) author
  | "put" =>
    let e : Event := { id := get "id", rev := ← (get "rev").toNat?, title := line (get "title"), start := get "start", stop := get "stop", repeats := get "repeats", till := get "till", color := ← (get "color").toNat?, note := cleaned (get "note"), author }
    guard e.fits
    return .put key e
  | _ => none

def private_ (a : http.Answer) : http.Answer := (a.with "Cache-Control" "no-store").with "X-Content-Type-Options" "nosniff"
def Outcome.answer (o : Outcome) : http.Answer :=
  let event (e : Option Event) : http.Json := .object [("event", .option (e.map (·.json)))]
  private_ (match o with
    | .done e => (event e).answer
    | .conflict e => (event e).answer 409
    | .missing => .text "There is no such calendar.\n" 404
    | .full => .text "There is no more room.\n" 507
    | .failed why => .text s!"This could not be saved: {why}\n" 503)

/-- All of a calendar, for a browser that has just come. -/
def Calendar.whole (c : Calendar) : ByteArray :=
  http.Json.event (.object [("name", c.name), ("events", .list (c.events.toList.map (·.2.json)))]) "all" (toString c.seq)
/-- What a browser has to hear that knows all up to change `seen`. 0: it knows nothing. -/
def Calendar.since (c : Calendar) (seen : Nat) : ByteArray :=
  if seen == c.seq then .empty
  else if 0 < seen && seen < c.seq && (c.last[0]?).any (·.1 ≤ seen + 1) then c.last.foldl (fun out (n, b) => if n > seen then out ++ b else out) .empty
  else c.whole

/-! ## iCalendar (RFC 5545), so that telephones and others can show it too -/

/-- A line may have 75 bytes. What is longer goes on in the next one, after a space. -/
def folded (s : String) : String :=
  let (out, _) := s.toList.foldl (init := (([] : List Char), 0)) fun (out, n) c =>
    let size := (String.singleton c).utf8ByteSize
    if n + size > 74 then (c :: ' ' :: '\n' :: '\r' :: out, 1 + size) else (c :: out, n + size)
  String.ofList out.reverse ++ "\r\n"
def icalText (s : String) : String := String.ofList (s.toList.flatMap fun c =>
  match c with | '\\' => ['\\', '\\'] | ';' => ['\\', ';'] | ',' => ['\\', ','] | '\n' => ['\\', 'n'] | '\t' => [' '] | c => [c])
def bare (s : String) : String := String.ofList (s.toList.filter fun c => c != '-' && c != ':')
def Event.ical (e : Event) (stamp : String) : String :=
  let whole := isDay e.start
  let time (name value : String) := if whole then s!"{name};VALUE=DATE:{bare value}" else s!"{name}:{bare value}00"
  let till := if e.till.isEmpty then "" else if whole then s!";UNTIL={bare e.till}" else s!";UNTIL={bare e.till}T235959"
  String.join ((["BEGIN:VEVENT", s!"UID:{e.id}@tsunagi", s!"DTSTAMP:{stamp}", s!"SEQUENCE:{e.rev}", time "DTSTART" e.start, time "DTEND" (if whole then tomorrow e.stop else e.stop)]
    ++ (if e.repeats.isEmpty then [] else [s!"RRULE:FREQ={e.repeats.toUpper}{till}"])
    ++ [s!"SUMMARY:{icalText e.title}"] ++ (if e.note.isEmpty then [] else [s!"DESCRIPTION:{icalText e.note}"]) ++ ["END:VEVENT"]).map folded)
def Calendar.ical (c : Calendar) (seconds : Nat) : String :=
  let t := (Std.Time.DateTime.ofTimestampWithZone (.ofSecondsSinceUnixEpoch (.ofNat seconds)) .UTC).toPlainDateTime
  let stamp := s!"{t.year}{padded 2 t.month.val.toNat}{padded 2 t.day.val.toNat}T{padded 2 t.hour.val.toNat}{padded 2 t.minute.val.toNat}{padded 2 t.second.val.toNat}Z"
  String.join (["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//tsunagi//calendar//EN", "CALSCALE:GREGORIAN", s!"X-WR-CALNAME:{icalText c.name}"].map folded)
  ++ String.join (c.events.toList.map (·.2.ical stamp)) ++ folded "END:VCALENDAR"

end calendar
