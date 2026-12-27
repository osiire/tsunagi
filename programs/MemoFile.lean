module
public import MemoPages
/-! Memos in memory, and all of them in the file `.memos` after each change. -/

@[expose] public section
open Tsunagi

def packChar : Char → List Char
  | '\\' => ['\\', '\\'] | '\n' => ['\\', 'n'] | '\t' => ['\\', 't'] | c => [c]
/-- A text as one line without tabs. -/
def packed (s : String) : String := String.ofList (s.toList.flatMap packChar)
def unpacked : List Char → List Char → Option String
  | '\\' :: '\\' :: rest, out => unpacked rest ('\\' :: out)
  | '\\' :: 'n' :: rest, out => unpacked rest ('\n' :: out)
  | '\\' :: 't' :: rest, out => unpacked rest ('\t' :: out)
  | '\\' :: _, _ => none
  | c :: rest, out => unpacked rest (c :: out)
  | [], out => some (String.ofList out.reverse)

theorem unpacked_char (c : Char) (rest out : List Char) :
    unpacked (packChar c ++ rest) out = unpacked rest (c :: out) := by
  unfold packChar
  split
  · simp [unpacked]
  · simp [unpacked]
  · simp [unpacked]
  · rw [List.singleton_append, unpacked] <;> simp_all
theorem unpacked_list (l out : List Char) :
    unpacked (l.flatMap packChar) out = some (String.ofList (out.reverse ++ l)) := by
  induction l generalizing out with
  | nil => simp [unpacked]
  | cons c rest ih => rw [List.flatMap_cons, unpacked_char, ih]; simp
/-- **Whatever text one writes comes back from the file as it was.** -/
theorem unpacked_packed (s : String) : unpacked (packed s).toList [] = some s := by
  simp only [packed, String.toList_ofList]; rw [unpacked_list]; simp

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
tsu function cannotRead (why : reason) -> ok (text : text) := ok s!"memo cannot start: {why.text}\n"
tsu function unreadable -> ok (text : text) := ok "memo cannot start: .memos is not a file of this program. It stops, so as not to write over it.\n"
/-- what was saved before -/
tsu part remember -> ok | failed (text : text)
  loadFile name=".memos"
    | missing => return ok
    | err => cannotRead; return failed
  restore
    | bad => unreadable; return failed
  return ok

tsu function find (view : View) -> ok (answer : http.Answer) | missing reads memos :=
  match memos.page view with | some p => ok p | none => missing
/-- a page with memos; `failed` never happens here -/
tsu part render (view : View) -> ok (answer : http.Answer) | missing | failed (answer : http.Answer)
  find
    | missing => return missing
  return ok

/-- what is to be saved; nothing changes before that has worked -/
tsu function decide (act : Action, seconds : nat) -> save (new : Memos, file : bytes, to : text) | nothing (to : text) | missing | conflict (answer : http.Answer) reads memos :=
  let new (m : Memos) (to : String) := save m m.file to
  match act.on (act.id.bind memos.find) seconds with
  | .add text => new (memos.add text seconds) "/"
  | .put x to => new (memos.put x) to
  | .purge id => new (memos.purge id) "/trash"
  | .nothing to => nothing to | .missing => missing | .conflict p => conflict p
tsu function keep (new : Memos) -> ok writes memos := ok new
tsu function notSaved (act : Action, why : reason) -> ok (answer : http.Answer) := ok (act.again (esc why.text))
/-- does it, and says where the browser goes then. No other task runs between `decide` and `keep`, so no change gets lost -/
tsu part change (act : Action, seconds : nat) -> done (to : text) | missing | conflict (answer : http.Answer) | failed (answer : http.Answer)
  decide
    | nothing => return done
    | missing => return missing
    | conflict => return conflict
    | save => saveToDisk name=".memos" data=file
        | err => notSaved; return failed
  keep
  return done

end memoFile
