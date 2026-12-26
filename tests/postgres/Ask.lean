/-- What to do, one after the other: `q SQL VALUE...`, `begin`, `commit`, `rollback`, `undo`, with a tab between the parts. -/
abbrev Steps := List String
tsu cell steps : Steps := []
tsu function start (arguments : texts) -> ok writes steps := ok arguments
def valueIn (s : String) : postgres.Value :=
  let rest := (s.drop 1).toString
  if s.startsWith "s" then .text rest else if s.startsWith "n" then .nat rest.toNat! else if s.startsWith "i" then .int rest.toInt!
  else if s.startsWith "b" then .bool (rest == "t") else if s.startsWith "x" then .bytes ((postgres.bytesIn ("\\x" ++ rest).toUTF8).getD .empty) else .null
tsu function next -> limit (most : nat) | ask (sql : text, values : postgres.Values) | begin | commit | rollback | undo | done writes steps :=
  match steps with
  | [] => done []
  | s :: rest => match s.splitOn "\t" with
    | "q" :: sql :: values => ask sql (values.map valueIn) rest
    | ["limit", n] => limit n.toNat! rest
    | ["begin"] => begin rest | ["commit"] => commit rest | ["rollback"] => rollback rest | _ => undo rest
def shown (r : postgres.Rows) : String :=
  let row (r : postgres.Row) := "|".intercalate (r.toList.map fun | none => "NULL" | some b => if b.size > 2000 then s!"{b.size} bytes" else String.fromUTF8Lossy b)
  if r.rows.size > 1000 then s!"{r.rows.size} rows [{r.tag}]" else ";".intercalate (r.rows.toList.map row) ++ s!" [{r.tag}]"
tsu function rowText (rows : postgres.Rows) -> ok (text : text) := ok ("rows " ++ shown rows ++ "\n")
tsu function no (problem : postgres.Problem) -> ok (text : text) := ok s!"refused {problem.code} {problem.message} [{problem.constraint}]\n"
tsu function end_ (why : text) -> ok (text : text) := ok s!"lost {why}\n"
tsu function unsure (why : text) -> ok (text : text) := ok s!"unknown {why}\n"

/-- in a transaction, up to its end -/
tsu part inside (conn : postgres.begun, seconds : nat) -> ok (conn : postgres.ready) | lost
  repeat
    next
      | done | rollback =>
        postgres.rollback
          | lost => end_; print; return lost
        print text="rolled back\n"
        return ok
      | begin | undo | limit => print text="not here\n"; continue
      | commit =>
        postgres.commit
          | ok => print text="kept\n"; return ok
          | refused => no; print; return ok
          | unknown => unsure; print; return lost
      | ask => postgres.queryIn
          | rows => rowText; print; continue
          | lost => end_; print; return lost
          | refused =>
            no
            print
            postgres.undo
              | lost => end_; print; return lost
            print text="undone\n"
            return ok

tsu function secondsIn (text : text) -> ok (seconds : nat) := ok (text.toNat?.getD 5)
tsu function badPlace -> ok (why : text) := ok "no such place"
tsu function hereOrThere (text : text) -> address (text : text) | file (text : text) := if text.startsWith "/" then file text else address text
tsu part open_ (outside : outside, text : text, password : text, seconds : nat) -> ok (conn : postgres.ready) | refused (problem : postgres.Problem) | failed (why : text)
  hereOrThere
    | file =>
      placeOf
        | bad => badPlace; return failed
      postgres.connectLocal user="postgres" database="postgres"
        | refused => return refused
        | failed => return failed
      return ok
    | address =>
      address
        | bad => badPlace; return failed
      postgres.connect user="postgres" database="postgres"
        | refused => return refused
        | failed => return failed
      return ok

tsu main (outside : outside)
  arguments
    | err => exit status=9
  start
  environment name="SECONDS"
    | missing => exit status=9
  secondsIn
  environment name="PASSWORD" text=password
    | missing => exit status=9
  environment name="DATABASE"
    | missing => exit status=9
  open_
    | refused => no; print; exit status=3
    | failed => end_; print; exit status=4
  repeat
    next
      | done => postgres.close; exit status=0
      | limit => postgres.limitAnswers; continue
      | commit | rollback | undo => print text="not here\n"; continue
      | begin =>
        postgres.begin
          | lost => end_; print; exit status=5
        print text="begun\n"
        inside
          | lost => exit status=5
        continue
      | ask =>
        postgres.query
          | rows => rowText; print; continue
          | refused => no; print; continue
          | lost => end_; print; exit status=5
