module
public import Tsunagi
/-! A small database for `nc` and programs: `set NAME TEXT`, `get NAME`, `del NAME`, `count`, one to a line. What it
says `ok` to is on the disk, also after a power cut. All changes go to the end of a file, and one task writes them:
while the disk works on some, the next ones gather, so many clients need few writes. When too much of the file is
old, it is written anew. -/

public section
open Tsunagi

/-! ## The file: one record after the other -/

abbrev Table := Std.HashMap String String

/-- FNV-1a. A record that was cut off by a power cut must not be taken for a real one. -/
def checksum (b : ByteArray) : UInt32 := b.foldl (fun h c => (h ^^^ c.toUInt32) * 16777619) 2166136261
def number (n : UInt32) : ByteArray := ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩
def numberAt (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat + 256 * (b[i + 1]!.toNat + 256 * (b[i + 2]!.toNat + 256 * b[i + 3]!.toNat))
/-- The checksum, the length of the name, 0 or the length of the text and 1, the name, the text. -/
def record (name : String) (text : Option String) : ByteArray :=
  let name := name.toUTF8; let body := (text.map (·.toUTF8)).getD .empty
  let rest := number (.ofNat name.size) ++ number (.ofNat (if text.isSome then body.size + 1 else 0)) ++ name ++ body
  number (checksum rest) ++ rest
def Table.change (t : Table) (name : String) : Option String → Table | some s => t.insert name s | none => t.erase name
/-- Reads all whole records, and says where they end. -/
partial def readRecords (b : ByteArray) (at_ : Nat := 0) (t : Table := {}) : Table × Nat :=
  if at_ + 12 > b.size then (t, at_) else
  let name := numberAt b (at_ + 4); let body := numberAt b (at_ + 8)
  let end_ := at_ + 12 + name + (body - 1)
  if end_ > b.size || checksum (b.extract (at_ + 4) end_) != .ofNat (numberAt b at_) then (t, at_) else
  match String.fromUTF8? (b.extract (at_ + 12) (at_ + 12 + name)), String.fromUTF8? (b.extract (at_ + 12 + name) end_) with
  | some x, some s => readRecords b end_ (t.change x (if body == 0 then none else some s))
  | _, _ => (t, at_)
def fresh (t : Table) : ByteArray := t.fold (fun b x s => b ++ record x (some s)) .empty

/-! ## What all tasks share -/

tsu cell table : Table := {}
/-- Changes that are not in the file yet. -/
tsu cell queue : ByteArray := .empty
/-- How many changes there were, and how many of them the disk has. -/
tsu cell asked : nat := 0
tsu cell kept : nat := 0
/-- How many bytes of the file are records that still count. -/
tsu cell live : nat := 0

tsu function begin (data : bytes) -> ok (place : nat) writes table, live :=
  let (t, place) := readRecords data; ok place t (fresh t).size
/-- All that waits, and the number of the last change in it. If nothing does, it sleeps until there is something. -/
tsu updateWhen gathered -> ok (bytes : bytes, last : nat) of queue reads asked :=
  if queue.isEmpty then wait else ok queue asked .empty
tsu function isOnDisk (last : nat) -> ok writes kept := ok last
tsu updateWhen hasDisk (ticket : nat) -> ok reads kept := if ticket ≤ kept then ok else wait
tsu function ends (place : nat, bytes : bytes) -> ok (place : nat) := ok (place + bytes.size)
/-- Whether most of the file is old. Then `data` is what counts. -/
tsu function tooOld (place : nat) -> yes (data : bytes) | no reads table writes live :=
  if place > 1000000 && place > 4 * live then let data := fresh table; yes data data.size else no live

structure Now where
  table : Table
  queue : ByteArray
  asked : Nat
  live : Nat
def Now.set (s : Now) (name : String) (text : Option String) : Now :=
  let new := record name text
  let size (t : Option String) := match t with | some t => (record name (some t)).size | none => 0
  -- The old text is looked up before the table changes. If somebody still needs the old table afterwards, Lean copies all of it, for each line.
  let live := s.live + size text - size s.table[name]?
  { table := s.table.change name text, queue := s.queue ++ new, asked := s.asked + 1, live }
def Now.one (s : Now) (line : String) : Now × String :=
  match line.splitOn " " with
  | ["get", x] => (s, match s.table[x]? with | some t => s!"is {t}\n" | none => "none\n")
  | "set" :: x :: rest@(_ :: _) => (s.set x (some (" ".intercalate rest)), "ok\n")
  | ["del", x] => if s.table.contains x then (s.set x none, "ok\n") else (s, "none\n")
  | ["count"] => (s, s!"is {s.table.size}\n")
  | _ => (s, "bad\n")
/-- Does all whole lines. The answer may go when the disk has change number `ticket`. -/
tsu function doLines (rest : bytes, data : bytes) -> ok (rest : bytes, answer : bytes, ticket : nat) | bad writes table, queue, asked, live :=
  let all := rest ++ data
  let whole := (List.range all.size).reverse.find? (all[·]! == 10)
  match whole with
  | none => if all.size > 1000000 then bad table queue asked live else ok all .empty 0 table queue asked live
  | some i => match String.fromUTF8? (all.extract 0 i) with
    | none => bad table queue asked live
    | some lines =>
      let (s, answer) := (lines.splitOn "\n").foldl (init := ((⟨table, queue, asked, live⟩ : Now), "")) fun (s, a) l =>
        let (s, b) := s.one l; (s, a ++ b)
      ok (all.extract (i + 1) all.size) answer.toUTF8 (if s.asked > asked then s.asked else 0) s.table s.queue s.asked s.live

tsu function nothing -> ok (rest : bytes) := ok .empty

/-! ## The tasks -/

/-- The only task that writes. -/
tsu part keep (place : nat) -> failed (why : reason)
  openData name=".store.lock"
    | err => return failed
  -- It stays open and locked as long as the program runs.
  lock data=data
    | taken => net.tooSlow; close it=data; return failed
    | err => close it=data; return failed
  openData name=".store" data=file
    | err => close it=data; return failed
  -- What a power cut has left of the last record.
  resize data=file size=place
    | err => close it=data; close it=file; return failed
  repeat
    gathered
    writeAt data=file place=place
      | err => close it=data; close it=file; return failed
    dataToDisk data=file
      | err => close it=data; close it=file; return failed
    ends
    isOnDisk
    tooOld data=bytes
      | no => continue
    close it=file
    saveToDisk name=".store" data=bytes
      | err => close it=data; return failed
    openData name=".store" data=file
      | err => close it=data; return failed
    dataSize data=file size=place
      | err => close it=data; close it=file; return failed

tsu part talk (conn : connection) -> over (conn : handle)
  nothing
  repeat
    net.receiveSome seconds=3600
      | eof | failed => return over
    doLines
      | bad => return over
    hasDisk
    net.sendAll data=answer seconds=10
      | failed => return over

tsu part untilStopped -> never
  openSignals
    | err => exit status=1
  repeat
    after seconds=3600
    waitRead conn=signals
      | timeout => continue
      | err => close it=signals; exit status=1
    nextSignal
      | again | reload => continue
      | err => close it=signals; exit status=1
      -- Whoever has got an `ok` has it on the disk. So there is nothing to do.
      | stop => close it=signals; print text="bye\n"; exit status=0
/-- It comes back only if it cannot go on. -/
tsu part keeper (place : nat) -> never
  keep
  reasonText
  print
  print text=": cannot write .store, or another program has it\n"
  exit status=1

tsu part visit (conn : connection) -> done
  talk
  close it=conn
  return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu main
  loadFile name=".store"
    | missing => nothing rest=data
    | err => print text="cannot read .store\n"; exit status=1
  begin
  untilStopped.spawn
  keeper.spawn
  net.listenOn port=18086
    | failed => print text="the port is in use\n"; exit status=1
  repeat
    door.next most=1000
      | over | failed => exit status=1
    guest.spawn
