module
public import TsunagiHttp
/-! The pages of the memo programs, what a browser may ask for, and the rules by which a memo changes. Nothing here says how memos are kept: that is in `MemoFile.lean` and `MemoPostgres.lean`. -/

@[expose] public section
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
def keyOf (s : String) : String := s.map foldChar

structure Memo where
  id : Nat
  /-- Seconds since 1970. -/
  made : Nat
  changed : Nat
  /-- Counts the changes, so that nobody overwrites what they have not seen. -/
  rev : Nat
  trash : Bool
  text : String
/-- What a page shows of all that was found. -/
structure Found where
  total : Nat
  memos : List Memo
/-- The words of a search, as they are in `keyOf`. -/
def wordsOf (q : String) : List String := ((q.map foldChar).splitOn " ").filter (!·.isEmpty)

/-! ## What the browser says -/
inductive View
  /-- What to search, how many to skip, and the memo that has just been thrown away. -/
  | home (q : String) (skip : Nat) (gone : Option Nat)
  | edit (id : Nat)
  | trash (skip : Nat)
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
/-- The links to what comes before and after. -/
def nav (start : Html) (skip total : Nat) : Html :=
  let link (skip : Nat) (label : String) : Html := fixed "<a href=\"" ++ start ++ fixed s!"skip={skip}\">{label}</a>"
  fixed "<nav>" ++ (if skip > 0 then link (skip - perPage) "Newer" else fixed "") ++ (if skip + perPage < total then link (skip + perPage) "Older" else fixed "") ++ fixed "</nav>"
/-- `gone`: the memo that has just been thrown away. -/
def homePage (q : String) (skip : Nat) (gone : Option Memo) (found : Found) : ByteArray := pageOf "200 OK" "Memos" q (
  (match gone with
    | some x => if x.trash then notice (fixed "Moved to the trash. " ++ button "restore" "Restore" x.id) else fixed ""
    | none => fixed "")
  ++ (if q.isEmpty && skip == 0 then writeForm "" else fixed s!"<p class=\"none\">{found.total} found</p>")
  ++ (if found.memos.isEmpty then fixed "<p class=\"none\">There are no memos.</p>" else all (found.memos.map Memo.html))
  ++ nav (fixed "/?q=" ++ esc (urlOf q) ++ fixed "&amp;") skip found.total)
def editPage (x : Memo) : Option ByteArray := if x.trash then none else some (pageOf "200 OK" "Edit" "" (editForm x.id x.rev x.text))
def trashPage (skip : Nat) (found : Found) : ByteArray := pageOf "200 OK" "Trash" "" (fixed "<h2>Trash</h2>" ++
  (if found.memos.isEmpty then fixed "<p class=\"none\">It is empty.</p>" else all (found.memos.map Memo.html)) ++ nav (fixed "/trash?") skip found.total)

/-- What an action makes of the memo that it is about, and where the browser goes then. How it is kept is not said here. -/
inductive Change
  | add (text : String)
  | put (x : Memo) (to : String)
  | purge (id : Nat)
  | nothing (to : String)
  | missing
  | conflict (page : ByteArray)
/-- The memo that it is about, if there is one already. -/
def Action.id : Action → Option Nat
  | .add _ => none
  | .save id .. | .trash id | .restore id | .purge id => some id
def Action.on (a : Action) (x : Option Memo) (now : Nat) : Change :=
  let toTrash (x : Memo) := Change.put { x with rev := x.rev + 1, trash := true } s!"/?gone={x.id}"
  match a, x with
  | .add text, _ => if text.isEmpty then .nothing "/" else .add text
  | _, none => .missing
  | .save id rev text, some x =>
    if x.rev != rev || x.trash then .conflict (pageOf "409 Conflict" "Edit" "" (
      notice (fixed "This memo was changed in another window. Below is what is saved now. If you save again, yours takes its place.") ++ x.html ++ editForm id x.rev text))
    else if text.isEmpty then toTrash x
    else if text == x.text then .nothing "/"
    else .put { x with changed := now, rev := rev + 1, text } "/"
  | .trash _, some x => if x.trash then .nothing "/" else toTrash x
  | .restore _, some x => if x.trash then .put { x with rev := x.rev + 1, trash := false } "/" else .nothing "/"
  | .purge id, some x => if x.trash then .purge id else .nothing "/trash"

/-- The words that somebody wrote must not get lost if they cannot be saved. `sure`: it is known that they are not. -/
def Action.again (a : Action) (why : Html) (sure : Bool := true) : ByteArray :=
  let says := notice (fixed (if sure then "<strong>This could not be saved.</strong> " else "<strong>Nobody knows whether this was saved.</strong> Look at <a href=\"/\">your memos</a> before you save it again. ") ++ why)
  pageOf "500 Internal Server Error" "Not saved" "" (match a with
    | .add text => says ++ writeForm text
    | .save id rev text => says ++ editForm id rev text
    | _ => says ++ fixed "<p><a href=\"/\">Back</a></p>")
