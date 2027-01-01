module
public import Memo.Pages
/-! Memos in memory, and all of them in the file `.memos` after each change. -/

@[expose] public section
open Tsunagi http.Html

/-- A memo with what is needed often. -/
structure Kept where
  memo : Memo
  /-- The text for the search. -/
  key : ByteArray
  /-- How it is in the file. -/
  line : ByteArray
def Kept.of (x : Memo) : Kept :=
  { memo := x, key := (keyOf x.text).toUTF8
    line := s!"{x.id}\t{x.made}\t{x.changed}\t{x.rev}\t{if x.trash then "trash" else "-"}\t{packed x.text}\n".toUTF8 }
structure Memos where
  /-- The number of the next one. A number is never used again. -/
  next : Nat := 1
  all : Array Kept := #[]
def Memos.file (m : Memos) : ByteArray :=
  m.all.foldl (fun out x => out ++ x.line) s!"memos 1 {m.next}\n".toUTF8
def readMemo (line : String) : Option Kept := do
  let [id, made, changed, rev, trash, text] := line.splitOn "\t" | none
  guard (trash == "-" || trash == "trash")
  return .of ⟨← id.toNat?, ← made.toNat?, ← changed.toNat?, ← rev.toNat?, trash == "trash", ← unpacked text.toList []⟩
def readFile (data : ByteArray) : Option Memos := do
  let head :: lines := (← String.fromUTF8? data).splitOn "\n" | none
  let ["memos", "1", next] := head.splitOn " " | none
  -- Each line ends with a newline. So a file that was cut off has no empty line at the end.
  guard (lines.getLast? == some "")
  return ⟨← next.toNat?, (← lines.dropLast.mapM readMemo).toArray⟩

def Memos.find (m : Memos) (id : Nat) : Option Memo := (m.all.find? (·.memo.id == id)).map (·.memo)

def hasAt (key q : ByteArray) (i : Nat) : Bool := Nat.all q.size fun j _ => key[i + j]! == q[j]!
def has (key q : ByteArray) : Bool :=
  q.size == 0 || (q.size ≤ key.size && Nat.any (key.size + 1 - q.size) fun i _ => key[i]! == q[0]! && hasAt key q i)
/-- Those with all words of the search. What was changed last comes first. -/
def Memos.search (m : Memos) (q : String) (trash : Bool) (skip : Nat) : Found :=
  let words := (wordsOf q).map (·.toUTF8)
  let l := (m.all.filter fun x => x.memo.trash == trash && words.all (has x.key)).qsort fun a b =>
    a.memo.changed > b.memo.changed || (a.memo.changed == b.memo.changed && a.memo.id > b.memo.id)
  ⟨l.size, (l.extract skip (skip + perPage)).toList.map (·.memo)⟩
def Memos.page (m : Memos) : View → Option http.Answer
  | .home q skip gone => some (homePage q skip (gone.bind m.find) (m.search q false skip))
  | .edit id => (m.find id).bind editPage
  | .trash skip => some (trashPage skip (m.search "" true skip))

/-- All memos after a change. -/
def Memos.add (m : Memos) (text : String) (now : Nat) : Memos := { next := m.next + 1, all := m.all.push (.of ⟨m.next, now, now, 1, false, text⟩) }
def Memos.put (m : Memos) (x : Memo) : Memos := { m with all := m.all.map fun y => if y.memo.id == x.id then .of x else y }
def Memos.purge (m : Memos) (id : Nat) : Memos := { m with all := m.all.filter (·.memo.id != id) }

namespace memoFile

tsu cell memos : Memos := {}

/-- `bad`: no file of this program, so it must not be written over -/
tsu function restore (data : bytes) -> ok | bad writes memos :=
  match readFile data with | some m => ok m | none => bad memos
tsu function cannotRead (why : reason) -> ok (why : text) := ok why.text
tsu function unreadable -> ok (why : text) := ok ".memos is not a file of this program. It stops, so as not to write over it"
tsu function all -> ok (memos : Memos) reads memos := ok memos
tsu function find (view : View, memos : Memos) -> ok (answer : http.Answer) | missing :=
  match memos.page view with | some p => ok p | none => missing
/-- a page with memos; `failed` never happens here -/
tsu part render (view : View) -> ok (answer : http.Answer) | missing | failed (answer : http.Answer)
  all
  find
    | missing => return missing
  return ok

/-! One task alone changes the memos, one change after the other. It looks at them, writes the file, and only then they are changed: if two did that at the same time, the change of one would be lost. -/

/-- what is to be saved; nothing changes before that has worked -/
tsu function decide (act : Action, seconds : nat, memos : Memos) -> save (new : Memos, to : text) | nothing (to : text) | missing | conflict (answer : http.Answer) :=
  let new (m : Memos) (to : String) := save m to
  match act.on (act.id.bind memos.find) seconds with
  | .add text => new (memos.add text seconds) "/"
  | .put x to => new (memos.put x) to
  | .purge id => new (memos.purge id) "/trash"
  | .nothing to => nothing to | .missing => missing | .conflict p => conflict p
tsu function keep (new : Memos) -> ok writes memos := ok new
tsu function fileOf (new : Memos) -> ok (data : bytes) := ok new.file

/-- What became of a wish. -/
inductive Outcome | done (to : String) | missing | conflict (answer : http.Answer) | failed (answer : http.Answer)
tsu queue outcomes of Outcome most 1
/-- What somebody wants, when that was, and where to say what became of it. -/
abbrev Wish := Action × Nat × To
tsu queue wishes of Wish most 1000
tsu function wish (act : Action, seconds : nat, to : outcomes.to) -> ok (data : Wish) := ok (act, seconds, to)
tsu function wished (data : Wish) -> ok (act : Action, seconds : nat, reply : outcomes.to) := ok data.1 data.2.1 data.2.2
tsu function isDone (to : text) -> ok (data : Outcome) := ok (.done to)
tsu function isMissing -> ok (data : Outcome) := ok .missing
tsu function inConflict (answer : http.Answer) -> ok (data : Outcome) := ok (.conflict answer)
tsu function notSaved (act : Action, why : reason) -> ok (data : Outcome) := ok (.failed (act.again (esc why.text)))
tsu function outcomeOf (data : Outcome) -> done (to : text) | missing | conflict (answer : http.Answer) | failed (answer : http.Answer) :=
  match data with | .done to => done to | .missing => missing | .conflict a => conflict a | .failed a => failed a
tsu function tooMany (act : Action) -> ok (answer : http.Answer) := ok (act.again (esc "Too many want to change something now."))

tsu part settle (act : Action, seconds : nat) -> ok (data : Outcome)
  all
  decide
    | nothing => isDone; return ok
    | missing => isMissing; return ok
    | conflict => inConflict; return ok
    | save =>
  fileOf
  saveToDisk name=".memos"
    | err => notSaved; return ok
  keep
  isDone
  return ok
tsu part keeper (inbox : wishes.inbox) -> never
  repeat
    wishes.receive
    wished
    settle
    outcomes.send to=reply
      | ok | full | gone => continue
/-- Where the one is reached who changes them. -/
tsu cell theKeeper : To := default
tsu function isThere (to : wishes.to) -> ok writes theKeeper := ok to
tsu function whoKeeps -> ok (keeper : wishes.to) reads theKeeper := ok theKeeper

tsu part begin_ -> ok
  wishes.open
  isThere
  keeper.spawn
  return ok
/-- what was saved before. Only after this the memos can be changed -/
tsu part remember -> ok | failed (why : text)
  loadFile name=".memos"
    | missing => begin_; return ok
    | err => cannotRead; return failed
  restore
    | bad => unreadable; return failed
  begin_
  return ok

/-- does it, and says where the browser goes then -/
tsu part change (act : Action, seconds : nat) -> done (to : text) | missing | conflict (answer : http.Answer) | failed (answer : http.Answer)
  outcomes.open inbox=mine
  wish
  whoKeeps
  wishes.send to=keeper
    | full | gone => outcomes.close inbox=mine; tooMany; return failed
  outcomes.receive inbox=mine
  outcomes.close inbox=mine
  outcomeOf
    | missing => return missing
    | conflict => return conflict
    | failed => return failed
  return done

end memoFile
