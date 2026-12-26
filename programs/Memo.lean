module
public import TsunagiHttp.Https
/-! Memos in the browser: write, change, search and throw away. For one person on this computer: nobody else can connect. All of it is in memory, and each change goes to the file .memos in the directory where the program runs. `mkdir ~/memo && cd ~/memo && /path/to/memo`, then open http://127.0.0.1:18088/ -/

public section
open Tsunagi

def port : Nat := 18088
/-- Hours to add to UTC, such as 9 for Japan. There is no summer time. -/
def zone : Nat := 0

/-! ## Pages -/
/-- A piece of a page. What people wrote gets in only by `esc`. -/
structure Html where raw : String
instance : Append Html := ⟨fun a b => ⟨a.raw ++ b.raw⟩⟩
/-- For what stands in this program. -/
def fixed (s : String) : Html := ⟨s⟩
def all (l : List Html) : Html := ⟨String.join (l.map (·.raw))⟩

def escChar : Char → List Char
  | '<' => ['&', 'l', 't', ';'] | '>' => ['&', 'g', 't', ';'] | '&' => ['&', 'a', 'm', 'p', ';']
  | '"' => ['&', '#', '3', '4', ';'] | '\'' => ['&', '#', '3', '9', ';'] | c => [c]
def esc (s : String) : Html := ⟨String.ofList (s.toList.flatMap escChar)⟩

/-- **Whatever people write, it can neither begin a tag nor end a quoted value.** -/
theorem esc_safe (s : String) : ∀ c ∈ (esc s).raw.toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  intro c h
  simp only [esc, String.toList_ofList, List.mem_flatMap] at h
  obtain ⟨a, _, h⟩ := h
  unfold escChar at h
  split at h <;> simp at h <;> first
    | (rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
    | (rcases h with rfl | rfl | rfl | rfl <;> decide)
    | (subst h; exact ⟨by assumption, by assumption, by assumption, by assumption⟩)

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)
/-- For a link: all but letters and digits as %XX. -/
def urlOf (s : String) : String := String.ofList (s.toUTF8.toList.flatMap fun b =>
  let c := Char.ofNat b.toNat
  if b < 128 && c.isAlphanum then [c] else ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

def two (n : Nat) : String := if n < 10 then s!"0{n}" else toString n
/-- A moment, for people. The days are counted from the first of March of the year 0. -/
def dateOf (seconds : Nat) : String :=
  let t := seconds + zone * 3600
  let z := t / 86400 + 719468
  let day := z % 146097
  let year := (day - day / 1460 + day / 36524 - day / 146096) / 365
  let d := day - (365 * year + year / 4 - year / 100)
  let m := (5 * d + 2) / 153
  let month := if m < 10 then m + 3 else m - 9
  let y := year + z / 146097 * 400 + if month ≤ 2 then 1 else 0
  s!"{y}-{two month}-{two (d - (153 * m + 2) / 5 + 1)} {two (t / 3600 % 24)}:{two (t / 60 % 60)}"

/-- The address at the begin of `cs`. A stop after an address belongs to the sentence. -/
def urlAt (cs : List Char) : List Char :=
  let isUrl (c : Char) := c.val > 32 && c.val < 127 && !['"', '<', '>', '\\', '^', '`', '{', '|', '}'].contains c
  ((cs.takeWhile isUrl).reverse.dropWhile (['.', ',', ')', '!', '?', ';', ':'].contains ·)).reverse
def tagAt (cs : List Char) : List Char := cs.takeWhile fun c =>
  c.isAlphanum || c == '_' || c == '-' || (c.val > 127 && !['　', '、', '。', '「', '」'].contains c)
/-- Makes links of addresses and of tags. `fuel` is the number of characters. Looks ahead only where a link can
begin, and goes on behind it: so the time grows with the length, not with its square. -/
def linked (fuel : Nat) (start : Bool) (plain : List Char) (cs : List Char) (out : List Html) : Html :=
  let flush (_ : Unit) := esc (String.ofList plain.reverse) :: out
  match fuel, cs with
  | 0, _ | _, [] => all (flush ()).reverse
  | fuel + 1, c :: rest =>
    if c == 'h' && ("http://".toList.isPrefixOf cs || "https://".toList.isPrefixOf cs) then
      let url := urlAt cs
      let u := esc (String.ofList url)
      linked fuel false [] (cs.drop url.length)
        ((fixed "<a rel=\"noreferrer\" target=\"_blank\" href=\"" ++ u ++ fixed "\">" ++ u ++ fixed "</a>") :: flush ())
    else if c == '#' && start && !(tagAt (rest.take 1)).isEmpty then
      let tag := tagAt rest
      let t := String.ofList (c :: tag)
      linked fuel false [] (rest.drop tag.length)
        ((fixed "<a class=\"tag\" href=\"/?q=" ++ esc (urlOf t) ++ fixed "\">" ++ esc t ++ fixed "</a>") :: flush ())
    else linked fuel (c.isWhitespace || c == '　') (c :: plain) rest out

/-! ## Memos -/
/-- For the search: small letters, and wide ones like narrow ones. -/
def foldChar (c : Char) : Char :=
  let c := if c.val ≥ 0xFF01 && c.val ≤ 0xFF5E then Char.ofNat (c.toNat - 0xFEE0) else if c == '　' then ' ' else c
  c.toLower
def keyOf (s : String) : ByteArray := (s.map foldChar).toUTF8

structure Memo where
  id : Nat
  /-- Seconds since 1970. -/
  made : Nat
  changed : Nat
  /-- Counts the changes, so that nobody overwrites what they have not seen. -/
  rev : Nat
  trash : Bool
  text : String
  /-- The text for the search. -/
  key : ByteArray
  /-- How it is in the file. -/
  line : ByteArray
structure Memos where
  /-- The number of the next one. A number is never used again. -/
  next : Nat := 1
  all : Array Memo := #[]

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

def Memo.make (id made changed rev : Nat) (trash : Bool) (text : String) : Memo :=
  { id, made, changed, rev, trash, text, key := keyOf text
    line := s!"{id}\t{made}\t{changed}\t{rev}\t{if trash then "trash" else "-"}\t{packed text}\n".toUTF8 }
def Memos.file (m : Memos) : ByteArray :=
  m.all.foldl (fun out x => out ++ x.line) s!"memos 1 {m.next}\n".toUTF8
def readMemo (line : String) : Option Memo := do
  let [id, made, changed, rev, trash, text] := line.splitOn "\t" | none
  guard (trash == "-" || trash == "trash")
  return .make (← id.toNat?) (← made.toNat?) (← changed.toNat?) (← rev.toNat?) (trash == "trash") (← unpacked text.toList [])
def readFile (data : ByteArray) : Option Memos := do
  let head :: lines := (← String.fromUTF8? data).splitOn "\n" | none
  let ["memos", "1", next] := head.splitOn " " | none
  -- Each line ends with a newline. So a file that was cut off has no empty line at the end.
  guard (lines.getLast? == some "")
  return ⟨← next.toNat?, (← lines.dropLast.mapM readMemo).toArray⟩

def Memos.find (m : Memos) (id : Nat) : Option Memo := m.all.find? (·.id == id)

def hasAt (key q : ByteArray) (i : Nat) : Bool := Nat.all q.size fun j _ => key[i + j]! == q[j]!
def has (key q : ByteArray) : Bool :=
  q.size == 0 || (q.size ≤ key.size && Nat.any (key.size + 1 - q.size) fun i _ => key[i]! == q[0]! && hasAt key q i)
/-- Those with all words of the search. What was changed last comes first. -/
def Memos.search (m : Memos) (q : String) (trash : Bool) : Array Memo :=
  let words := ((q.map foldChar).splitOn " ").filter (!·.isEmpty) |>.map (·.toUTF8)
  (m.all.filter fun x => x.trash == trash && words.all (has x.key)).qsort fun a b =>
    a.changed > b.changed || (a.changed == b.changed && a.id > b.id)

/-! ## What the browser says -/
inductive View
  /-- What to search, how many to skip, and the memo that has just been thrown away. -/
  | home (q : String) (skip : Nat) (gone : Option Nat)
  | edit (id : Nat)
  | trash
inductive Action
  | add (text : String)
  | save (id rev : Nat) (text : String)
  | trash (id : Nat)
  | restore (id : Nat)
  /-- Out of the trash, for ever. -/
  | purge (id : Nat)

def headers (head : String) (name : String) : List String :=
  ((head.splitOn "\r\n").drop 1).filterMap fun l =>
    if l.toLower.startsWith (name ++ ":") then some (l.drop (name.length + 1)).trimAscii.toString else none
/-- Our own pages. Other sites can make a browser send requests here, also under a name of their own that
leads to this computer. -/
def ours : List String := [s!"127.0.0.1:{port}", s!"localhost:{port}"]

/-- The fields of a form or of an address. -/
def fields (s : String) : Option (List (String × String)) :=
  (s.splitOn "&").mapM fun f => do
    let value (s : String) := (http.decode (s.toUTF8.toList.map fun b => if b == 0x2b then 0x20 else b)).bind fun l =>
      String.fromUTF8? ⟨l.toArray⟩
    match f.splitOn "=" with
    | [k, v] => return (← value k, ← value v)
    | _ => return (← value f, "")
/-- Without control characters, and with \n at the end of lines. -/
def cleaned (s : String) : String :=
  ((s.replace "\r\n" "\n").toList.filter fun c => c == '\n' || c == '\t' || (c.val ≥ 32 && c.val != 127)) |> String.ofList |>.trimAsciiEnd.toString

def style : String := ":root{color-scheme:light dark;--line:#8884;--soft:#8881;--main:#2563eb}
*{box-sizing:border-box}body{font:16px/1.65 system-ui,sans-serif;max-width:44rem;margin:0 auto;padding:1rem}
header{display:flex;gap:1rem;align-items:center;flex-wrap:wrap}h1{font-size:1.3rem;margin:0}h1 a{color:inherit;text-decoration:none}
header form{flex:1;display:flex;gap:.5rem}input[type=search]{flex:1;min-width:8rem}
input,textarea,button{font:inherit;padding:.45rem .7rem;border:1px solid var(--line);border-radius:.5rem;background:transparent;color:inherit}
textarea{width:100%;resize:vertical;display:block}button{cursor:pointer}button.main{background:var(--main);color:white;border-color:var(--main)}
.new{margin:1rem 0}.new button{margin-top:.5rem}article{border:1px solid var(--line);border-radius:.7rem;padding:.8rem 1rem;margin:.8rem 0;background:var(--soft)}
.text{white-space:pre-wrap;overflow-wrap:anywhere}article footer{display:flex;gap:.8rem;align-items:center;margin-top:.5rem;font-size:.85rem}
time{opacity:.7;margin-right:auto}footer form{margin:0}footer button{padding:.1rem .6rem}a{color:var(--main)}.tag{text-decoration:none}
.notice{border-left:4px solid var(--main);padding:.4rem .8rem;margin:1rem 0}nav{margin:1rem 0;display:flex;gap:1rem}.none{opacity:.7}\n"

def reply (status type : String) (more : String) (body : String) : ByteArray :=
  let body := body.toUTF8
  (s!"HTTP/1.1 {status}\r\nContent-Type: {type}; charset=utf-8\r\nContent-Length: {body.size}\r\nConnection: close\r\n{more}" ++
   "X-Content-Type-Options: nosniff\r\nReferrer-Policy: same-origin\r\nContent-Security-Policy: default-src 'none'; style-src 'self'; form-action 'self'; base-uri 'none'; frame-ancestors 'none'\r\n\r\n").toUTF8 ++ body

/-- A page, with the search on top. -/
def pageOf (status title q : String) (body : Html) : ByteArray := reply status "text/html" "Cache-Control: no-cache\r\n" (
  fixed "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width\"><title>" ++ esc title ++
  fixed "</title><link rel=\"stylesheet\" href=\"/style.css\"></head><body><header><h1><a href=\"/\">Memos</a></h1><form action=\"/\"><input type=\"search\" name=\"q\" aria-label=\"Search\" placeholder=\"Search\" value=\"" ++ esc q ++
  fixed "\"><button>Search</button></form><a href=\"/trash\">Trash</a></header><main>" ++ body ++ fixed "</main></body></html>\n").raw

def button (action label : String) (id : Nat) : Html :=
  fixed s!"<form method=\"post\" action=\"/{action}\"><input type=\"hidden\" name=\"id\" value=\"{id}\"><button>{label}</button></form>"
def Memo.html (m : Memo) : Html :=
  let cs := m.text.toList
  fixed "<article><div class=\"text\">" ++ linked cs.length true [] cs [] ++ fixed s!"</div><footer><time>{dateOf m.changed}</time>" ++
  (if m.trash then button "restore" "Restore" m.id ++ button "purge" "Delete for good" m.id
   else fixed s!"<a href=\"/edit?id={m.id}\">Edit</a>" ++ button "trash" "Delete" m.id) ++ fixed "</footer></article>"

def writeForm (text : String) : Html :=
  fixed "<form class=\"new\" method=\"post\" action=\"/add\"><textarea name=\"text\" rows=\"4\" aria-label=\"New memo\" placeholder=\"New memo (you can use #tags)\" required autofocus>\n" ++ esc text ++ fixed "</textarea><button class=\"main\">Save</button></form>"
def editForm (id rev : Nat) (text : String) : Html :=
  fixed s!"<form class=\"new\" method=\"post\" action=\"/save\"><input type=\"hidden\" name=\"id\" value=\"{id}\"><input type=\"hidden\" name=\"rev\" value=\"{rev}\"><textarea name=\"text\" rows=\"14\" aria-label=\"Memo\" autofocus>\n" ++ esc text ++
  fixed "</textarea><button class=\"main\">Save</button> <a href=\"/\">Cancel</a></form>"
def notice (h : Html) : Html := fixed "<div class=\"notice\">" ++ h ++ fixed "</div>"

def perPage : Nat := 50
def View.page (v : View) (m : Memos) : Option ByteArray := match v with
  | .home q skip gone =>
    let found := m.search q false
    let shown := (found.extract skip (skip + perPage)).toList
    let link (skip : Nat) (label : String) : Html := fixed "<a href=\"/?q=" ++ esc (urlOf q) ++ fixed s!"&amp;skip={skip}\">{label}</a>"
    some (pageOf "200 OK" "Memos" q (
      (match gone.bind m.find with
        | some x => if x.trash then notice (fixed "Moved to the trash. " ++ button "restore" "Restore" x.id) else fixed ""
        | none => fixed "")
      ++ (if q.isEmpty && skip == 0 then writeForm "" else fixed s!"<p class=\"none\">{found.size} found</p>")
      ++ (if shown.isEmpty then fixed "<p class=\"none\">There are no memos.</p>" else all (shown.map Memo.html))
      ++ fixed "<nav>" ++ (if skip > 0 then link (skip - perPage) "Newer" else fixed "")
      ++ (if skip + perPage < found.size then link (skip + perPage) "Older" else fixed "") ++ fixed "</nav>"))
  | .edit id => (m.find id).bind fun x => if x.trash then none else some (pageOf "200 OK" "Edit" "" (editForm x.id x.rev x.text))
  | .trash =>
    let found := (m.search "" true).toList
    some (pageOf "200 OK" "Trash" "" (fixed "<h2>Trash</h2>" ++ if found.isEmpty then fixed "<p class=\"none\">It is empty.</p>" else all (found.map Memo.html)))

/-- What an action makes of all memos, and where the browser goes then. -/
inductive Outcome
  | new (m : Memos) (to : String)
  | nothing (to : String)
  | missing
  | conflict (page : ByteArray)
def Memos.put (m : Memos) (x : Memo) : Memos := { m with all := m.all.map fun y => if y.id == x.id then x else y }
def Action.on (a : Action) (m : Memos) (now : Nat) : Outcome :=
  let toTrash (x : Memo) := Outcome.new (m.put (.make x.id x.made x.changed (x.rev + 1) true x.text)) s!"/?gone={x.id}"
  match a with
  | .add text => if text.isEmpty then .nothing "/" else
    .new { next := m.next + 1, all := m.all.push (.make m.next now now 1 false text) } "/"
  | .save id rev text => match m.find id with
    | none => .missing
    | some x =>
      if x.rev != rev || x.trash then .conflict (pageOf "409 Conflict" "Edit" "" (
        notice (fixed "This memo was changed in another window. Below is what is saved now. If you save again, yours takes its place.") ++ x.html ++ editForm id x.rev text))
      else if text.isEmpty then toTrash x
      else if text == x.text then .nothing "/"
      else .new (m.put (.make id x.made now (rev + 1) false text)) "/"
  | .trash id => match m.find id with
    | some x => if x.trash then .nothing "/" else toTrash x
    | none => .missing
  | .restore id => match m.find id with
    | some x => if x.trash then .new (m.put (.make id x.made x.changed (x.rev + 1) false x.text)) "/" else .nothing "/"
    | none => .missing
  | .purge id => match m.find id with
    | some x => if x.trash then .new { m with all := m.all.filter (·.id != id) } "/trash" else .nothing "/trash"
    | none => .missing

/-- The words that somebody wrote must not get lost if they cannot be saved. -/
def Action.again (a : Action) (why : Html) : ByteArray :=
  let says := notice (fixed "<strong>This could not be saved.</strong> " ++ why)
  pageOf "500 Internal Server Error" "Not saved" "" (match a with
    | .add text => says ++ writeForm text
    | .save id rev text => says ++ editForm id rev text
    | _ => says ++ fixed "<p><a href=\"/\">Back</a></p>")

tsu cell memos : Memos := {}

/-- over TLS or not; `scheme` is how addresses begin then -/
tsu function plain -> ok (scheme : text) := ok "http://"
tsu function overTls -> ok (scheme : text) := ok "https://"
tsu function thePort (scheme : text) -> ok (port : nat, text : text) := ok port s!"memos: {scheme}127.0.0.1:{port}/\n"

/-- `bad`: no file of this program, so it must not be written over -/
tsu function restore (data : bytes) -> ok | bad writes memos :=
  match readFile data with | some m => ok m | none => bad memos

tsu function cannotStart (why : reason) -> ok (text : text) := ok s!"memo cannot start: {why.text}\n"

tsu function unreadable -> ok (text : text) := ok "memo cannot start: .memos is not a file of this program. It stops, so as not to write over it.\n"

/-- `foreign`: another site made the browser send this -/
tsu function route (request : bytes, scheme : text) -> look (view : View) | post (action : text) | style | nowhere | foreign | bad :=
  match String.fromUTF8? request with
  | none => bad
  | some s =>
    let head := (s.splitOn "\r\n\r\n").headD ""
    match ((head.splitOn "\r\n").headD "").splitOn " " with
    | [method, target, _] =>
      let hosts := headers head "host"
      if hosts.length != 1 || !hosts.all ours.contains then foreign
      else if method == "POST" then
        if !(headers head "origin").all fun o => ours.any fun h => o == scheme ++ h then foreign
        else if ["/add", "/save", "/trash", "/restore", "/purge"].contains target then post target else nowhere
      else if method != "GET" then bad
      else
        let path := (target.splitOn "?").headD ""
        match fields (target.drop (path.length + 1)).toString with
        | none => bad
        | some f =>
          let number (x : String) := (f.lookup x).bind (·.toNat?)
          match path with
          | "/" => look (.home (cleaned ((f.lookup "q").getD "")) ((number "skip").getD 0) (number "gone"))
          | "/edit" => match number "id" with | some id => look (.edit id) | none => nowhere
          | "/trash" => look .trash
          | "/style.css" => style
          | _ => nowhere
    | _ => bad

tsu function render (view : View) -> ok (data : bytes) | missing reads memos :=
  match view.page memos with | some p => ok p | none => missing

tsu function styleSheet -> ok (data : bytes) := ok (reply "200 OK" "text/css" "Cache-Control: max-age=3600\r\n" style)

tsu function actionOf (action : text, body : bytes) -> ok (act : Action) | bad :=
  match (String.fromUTF8? body).bind fields with
  | none => bad
  | some f =>
    let number (x : String) := (f.lookup x).bind (·.toNat?)
    match action, number "id", (f.lookup "text").map cleaned with
    | "/add", _, some text => ok (.add text)
    | "/save", some id, some text => match number "rev" with | some rev => ok (.save id rev text) | none => bad
    | "/trash", some id, _ => ok (.trash id)
    | "/restore", some id, _ => ok (.restore id)
    | "/purge", some id, _ => ok (.purge id)
    | _, _, _ => bad

/-- what is to be saved; nothing changes before that has worked -/
tsu function decide (act : Action, seconds : nat) -> save (new : Memos, file : bytes, to : text) | nothing (to : text) | missing | conflict (data : bytes) reads memos :=
  match act.on memos seconds with
  | .new m to => save m m.file to | .nothing to => nothing to | .missing => missing | .conflict p => conflict p
tsu function keep (new : Memos) -> ok writes memos := ok new
tsu function notSaved (act : Action, why : reason) -> ok (data : bytes) := ok (act.again (esc why.text))

/-- 303: the browser asks for the page now, and to load it again sends nothing twice -/
tsu function goTo (to : text) -> ok (data : bytes) :=
  ok s!"HTTP/1.1 303 See Other\r\nLocation: {http.plainHeader to}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n".toUTF8

/-! What a browser may ask for. All of it is there once more for TLS, see `tsu use` below. -/
namespace app

tsu part give (conn : http.owing, data : bytes) -> done
  http.answerWith seconds=20
    | failed => return done
  return done

tsu part nothingHere (conn : http.owing) -> done
  http.answer status=404 body="There is nothing here.\n"
  return done

/-- does what a form says. No other task runs between `decide` and `keep`, so no change gets lost -/
tsu part onForm (conn : http.owing, request : bytes, action : text) -> done
  http.readBody most=1000000 seconds=30
    | tooLong => http.refuse status=413 body="The memo is too long.\n"; return done
    | bad => http.refuse status=400 body="This request makes no sense.\n"; return done
    | late => http.refuse status=408 body="This took too long.\n"; return done
    | gone => close it=conn; return done
  actionOf
    | bad => http.answer status=400 body="This request makes no sense.\n"; return done
  clock
  decide
    | nothing => goTo; give; return done
    | missing => nothingHere; return done
    | conflict => give; return done
    | save => saveToDisk name=".memos" data=file
        | err => notSaved; give; return done
  keep
  goTo
  give
  return done

/-- answers one request -/
tsu part answer (conn : http.owing, request : bytes, scheme : text) -> done
  route
    | post => onForm; return done
    | style => styleSheet; give; return done
    | nowhere => nothingHere; return done
    | foreign => http.refuse status=403 body="This cannot be used from another site.\n"; return done
    | bad => http.refuse status=400 body="This request makes no sense.\n"; return done
  render
    | missing => nothingHere; return done
  give
  return done

/-- one client, from its first word to the end -/
tsu part client (conn : connection, scheme : text) -> done
  http.readHead seconds=10
    | tooLong => http.refuse status=431 body="The request is too long.\n"; return done
    | late => http.answer status=408 body="This took too long.\n"; return done
    | gone => close it=conn; return done
  answer
  return done

end app

tsu use app as safeApp with http as https, connection as served

tsu function wrongPair -> ok (text : text) := ok "memo cannot start: .certificate.pem and .key.pem do not belong together.\n"
tsu function noOpenssl -> ok (text : text) := ok "memo cannot start: there is no OpenSSL for HTTPS (libssl.so.4 or libssl.so.3).\n"
tsu function securedBy (version : text) -> ok (text : text) := ok s!"secrets by {version}\n"

/-- The two files as they were when we last looked. -/
structure Files where
  certificate : ByteArray := .empty
  key : ByteArray := .empty
tsu cell seen : Files := {}
tsu function note (certificate : bytes, key : bytes) -> ok writes seen := ok ⟨certificate, key⟩
tsu function another (certificate : bytes, key : bytes) -> yes | no writes seen :=
  if seen.certificate == certificate && seen.key == key then no seen else yes ⟨certificate, key⟩
tsu function renewed -> ok (text : text) := ok "There is a new certificate, and it is used from now on.\n"
tsu function notRenewed -> ok (text : text) := ok "The files of the certificate have changed, but do not belong together. The one from before stays.\n"

/-- looks every ten seconds whether there is a new certificate. If its files do not fit together, perhaps since only one of them has been written yet, all stays as it is -/
tsu part renew -> never
  repeat
    after seconds=10
    sleepUntil
    loadFile name=".certificate.pem" data=certificate
      | missing | err => continue
    loadFile name=".key.pem" data=key
      | missing | err => continue
    another
      | no => continue
    identityIn
      | bad => notRenewed; print; continue
    tlsServer.setIdentity
    renewed
    print

/-- the files for TLS, if there are any; without them it is as before -/
tsu part certificate -> tls (version : text) | none | bad (text : text)
  loadFile name=".certificate.pem" data=certificate
    | missing => return none
    | err => wrongPair; return bad
  loadFile name=".key.pem" data=key
    | missing | err => wrongPair; return bad
  tls.library
    | missing => noOpenssl; return bad
  identityIn
    | bad => wrongPair; return bad
  tlsServer.setIdentity
  note
  return tls

/-- what was saved before -/
tsu part remember -> ok | failed (text : text)
  loadFile name=".memos"
    | missing => return ok
    | err => cannotStart; return failed
  restore
    | bad => unreadable; return failed
  return ok

tsu part startOn (scheme : text) -> ok (socket : listener) | failed (text : text)
  thePort
  net.listenOn
    | failed => cannotStart; return failed
  print
  return ok

tsu main
  remember
    | failed => print; exit status=1
  certificate
    | bad => print; exit status=1
    | none =>
      plain
      startOn
        | failed => print; exit status=1
      serve most=200
        | err => cannotStart; print; close it=socket; exit status=1
      app.client
      finish
    | tls =>
      split
        | new =>
          renew
          finish
      overTls
      startOn
        | failed => print; exit status=1
      securedBy
      print
      serve most=200
        | err => cannotStart; print; close it=socket; exit status=1
      tlsServer.currentIdentity
        | missing => close it=conn; finish
      tlsServer.agree seconds=10
        | failed => finish
      safeApp.client
      finish
