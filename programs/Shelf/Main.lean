module
public import Tsunagi
public import TsunagiHttp
public import Tsunagi.Log
/-! `shelf DIRECTORY`: a page where files can be put, looked at, fetched and thrown away. For one person on this computer: nobody else can connect, and nobody is asked who they are.

The files are in DIRECTORY, under names that say nothing. What they are called is in the file `.shelf`, in the directory where the program runs. -/

public section
open Tsunagi

/-- What is known of a file: all but `id` is what the browser said. -/
structure Thing where
  id : String
  name : String
  type : String
  size : Nat
abbrev Things := List Thing
def Thing.value (t : Thing) : json.Value := .object [("id", t.id), ("name", t.name), ("type", t.type), ("size", t.size)]
def Thing.of (j : json.Value) : Option Thing := do
  return { id := ← (← j.field "id").asText, name := ← (← j.field "name").asText, type := ← (← j.field "type").asText, size := (← (← j.field "size").asInt).toNat }
def written (l : Things) : ByteArray := (json.Value.list (l.map Thing.value)).line.toUTF8

/-- The newest first. -/
tsu cell things : Things := []
abbrev Where := Option Place
tsu cell shelf : Where := none
tsu function remember (path : place) -> ok writes shelf := ok (some path)
tsu function theShelf -> ok (directory : place) | none_ reads shelf := match shelf with | some p => ok p | none => none_
tsu function read (data : bytes) -> ok | bad writes things := match (json.readBytes data).bind (·.asList) |>.bind (·.mapM Thing.of) with | some l => ok l | none => bad things

tsu log started info "started" (port : nat)
tsu log cannotStart error "cannot start" (why : text)
tsu log cannotKeep error "a file cannot be kept" (why : reason)

def page (l : Things) : http.Answer :=
  let one (t : Thing) := .fixed "<li><a href=\"/see/" ++ http.Html.esc t.id ++ .fixed "\">" ++ .esc t.name ++ .fixed "</a> " ++ .esc s!"{(t.size + 999) / 1000} kB" ++ .fixed " <a href=\"/get/" ++ .esc t.id ++ .fixed "\">save</a> <form method=\"post\" action=\"/drop/"
    ++ .esc t.id ++ .fixed "\"><button>throw away</button></form></li>"
  http.Answer.html (http.Html.fixed "<!doctype html><meta charset=\"utf-8\"><title>Shelf</title><style>body{font:16px sans-serif;margin:2em}form{display:inline}</style><h1>Shelf</h1><form method=\"post\" action=\"/put\" enctype=\"multipart/form-data\"><input type=\"file\" name=\"file\" multiple required> <button>Put here</button></form><ul>"
    ++ .all (l.map one) ++ .fixed "</ul>").raw

tsu function route (request : http.Request) -> start | put | see (id : text) | get (id : text) | drop (id : text) | foreign | nowhere :=
  if request.foreign then foreign else match request.reads, request.method, (request.path.splitOn "/").drop 1 with
  | true, _, [""] => start
  | true, _, ["see", id] => see id
  | true, _, ["get", id] => get id
  | _, "POST", ["put"] => put
  | _, "POST", ["drop", id] => drop id
  | _, _, _ => nowhere
tsu function start -> ok (answer : http.Answer) reads things := ok (page things)
/-- only names that we have given: what the browser asks for never becomes the name of a file by itself -/
tsu function find (id : text) -> ok (name : text, saved : http.Answer, shown : http.Answer) | no reads things :=
  match things.find? (·.id == id) with | some t => ok t.id (.download t.name t.type) (.shown t.name t.type) | none => no
tsu update add (form : http.Form) -> ok of things := ok (form.files.map (fun f => { id := f.stored, name := f.name, type := f.type, size := f.size }) ++ things)
tsu update without (id : text) -> ok of things := ok (things.filter (·.id != id))

/-! One task alone writes the list, and always the newest one. If everybody wrote their own, an older list could be the last. -/

tsu queue answers of Bool most 1
tsu queue wishes of answers.to most 1000
tsu cell theKeeper : To := default
tsu function isThere (to : wishes.to) -> ok writes theKeeper := ok to
tsu function whoKeeps -> ok (keeper : wishes.to) reads theKeeper := ok theKeeper
tsu function all -> ok (things : Things) reads things := ok things
tsu function fileOf (things : Things) -> ok (data : bytes) := ok (written things)
tsu function good -> ok (data : Bool) := ok true
tsu function bad_ -> ok (data : Bool) := ok false
tsu function isGood (data : Bool) -> yes | no := if data then yes else no
tsu part keep -> ok (data : Bool)
  all
  fileOf
  saveToDisk name=".shelf"
    | err => cannotKeep; bad_; return ok
  good
  return ok
tsu part keeper (inbox : wishes.inbox) -> never
  repeat
    wishes.receive data=reply
    keep
    answers.send to=reply
      | ok | full | gone => continue
/-- when this is `ok`, the list is in the file as it is now, or newer -/
tsu part save -> ok | failed
  answers.open inbox=mine
  whoKeeps
  wishes.send to=keeper data=to
    | full | gone => answers.close inbox=mine; return failed
  answers.receive inbox=mine
  answers.close inbox=mine
  isGood
    | no => return failed
  return ok
tsu function said (status : nat, text : text) -> ok (answer : http.Answer) := ok (.text (text ++ "\n") status)
tsu function home -> ok (answer : http.Answer) := ok (.goTo "/")

/-- what is not a file is answered here -/
tsu part other (conn : http.owing, request : http.Request) -> done (conn : http.owing, answer : http.Answer) | file (conn : http.owing, path : place, answer : http.Answer) | over
  theShelf
    | none_ => said status=500 text="no shelf"; return done
  route
    | start => start; return done
    | foreign => said status=403 text="This cannot be used from another site."; return done
    | nowhere => said status=404 text="There is nothing here."; return done
    | put =>
      http.storeForm most=2000000000 seconds=3600
        | over => return over
        | failed => cannotKeep; said status=507 text="There is no room for this."; return done
      add
      save
        | failed => said status=507 text="There is no room for this."; return done
      home
      return done
    | drop =>
      find
        | no => said status=404 text="There is nothing here."; return done
      http.stored
        | bad => said status=404 text="There is nothing here."; return done
      without
      save
        | failed => said status=507 text="There is no room for this."; return done
      removeFile
        | ok | missing => home; return done
        | err => cannotKeep; home; return done
    | see =>
      find shown=answer
        | no => said status=404 text="There is nothing here."; return done
      http.stored
        | bad => said status=404 text="There is nothing here."; return done
      return file
    | get =>
      find saved=answer
        | no => said status=404 text="There is nothing here."; return done
      http.stored
        | bad => said status=404 text="There is nothing here."; return done
      return file

tsu function placeGiven (arguments : texts) -> yes (text : text) | no := match arguments with | [d] => yes d | _ => no
tsu part giveUp (why : text) -> never
  cannotStart
  log.exit status=1

tsu part visit (conn : connection) -> done
  http.welcome
  repeat
    http.nextRequest idle=60 seconds=10
      | over => return done
    other
      | over => return done
      | file =>
        http.replyPlace seconds=60
          | next => continue
          | over => return done
          | missing => said status=404 text="The file is gone."
    http.reply seconds=20
      | over => return done
tsu part guest (conn : connection, seat : door.seat) -> done
  visit
  door.leave
  return done

tsu logged main (outside : outside)
  arguments
    | err => giveUp why="there are no arguments"
  placeGiven
    | no => giveUp why="shelf DIRECTORY"
  placeOf
    | bad => giveUp why="this is no directory"
  makeDirectory
    | ok | taken => remember
    | missing | err => giveUp why="the directory cannot be made"
  loadFile name=".shelf"
    | missing => said status=0 text=""
    | err => giveUp why=".shelf cannot be read"
    | ok =>
      read
        | bad => giveUp why=".shelf makes no sense"
  wishes.open
  isThere
  keeper.spawn
  net.listenOn port=18093
    | failed => giveUp why="the port is in use"
  started port=18093
  repeat
    door.next most=50
      | over | failed => giveUp why="nobody can connect any more"
    guest.spawn
