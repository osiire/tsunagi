/-- What to do, one after the other: `q SQL VALUE...`, `begin`, `commit`, `rollback`, `undo`, with a tab between the parts. -/
abbrev Steps := List String
tsu cell steps : Steps := []
tsu function start (arguments : texts) -> ok writes steps := ok arguments
/-- From nanoseconds since the begin of 1970, so that what is tried does not come from our own reading. -/
def plainOf (n : Int) : Std.Time.PlainDateTime := (Std.Time.DateTime.ofTimestampWithZone (.ofNanosecondsSinceUnixEpoch (.ofInt n)) .UTC).toPlainDateTime
def timeValue (kind : String) (n : Int) : postgres.Value :=
  if kind == "D" then .date (plainOf n).date else if kind == "T" then .time (plainOf n).time else if kind == "P" then .plain (plainOf n)
  else if kind == "M" then .moment (.ofNanosecondsSinceUnixEpoch (.ofInt n))
  else .zoned (.ofPlainDateTimeWithZone (plainOf n) { offset := .ofSeconds (.ofInt 32400), name := "Asia/Tokyo", abbreviation := "JST", isDST := false })
/-- Four columns with times, and the same as numbers, which the server has worked out. -/
def agrees (r : postgres.Row) : Option Bool := do
  let date : Std.Time.PlainDate ← r.get 0; let time : Std.Time.PlainTime ← r.get 1; let plain : Std.Time.PlainDateTime ← r.get 2; let moment : Std.Time.Timestamp ← r.get 3
  let l ← [4, 5, 6, 7].mapM fun i => (r.get i : Option Int)
  let nanos (p : Std.Time.PlainDateTime) : Int := (Std.Time.DateTime.ofPlainDateTimeWithZone p .UTC).toTimestamp.toNanosecondsSinceUnixEpoch.val
  return l.map (· * 1000) == [nanos ⟨date, ⟨0, 0, 0, 0, by decide⟩⟩, nanos ⟨(plainOf 0).date, time⟩, nanos plain, moment.toNanosecondsSinceUnixEpoch.val]
/-- JSON as an array of PostgreSQL. -/
partial def listIn : json.Value → postgres.Value
  | .null => .null | .bool b => .bool b | .int n => .int n | .text s => if s.startsWith "\\x" then .bytes ((postgres.bytesIn s.toUTF8).getD .empty) else .text s
  | .list l => .list (l.map listIn) | j => .json j
/-- `a b`, and then what the server makes of them: `a + b`, `a - b`, `a * b`, `round(a, 2)`, `a < b`, `a <= b`, `a = b`. -/
def right (r : postgres.Row) : Option Bool := do
  let a : Decimal ← r.get 0; let b : Decimal ← r.get 1
  let texts ← [2, 3, 4, 5].mapM fun i => (r.get i : Option String); let bools ← [6, 7, 8].mapM fun i => (r.get i : Option Bool)
  return texts == [(a + b).text, (a - b).text, (a * b).text, (a.round 2).text] && bools == [decide (a < b), decide (a ≤ b), a == b]
/-- Read as the type that the name of the last column says, and then written as JSON. -/
def readAs (kind : String) (r : postgres.Row) : Option String :=
  let texts (l : List (Option String)) : json.Value := .list (l.map fun s => .option (s.map .text))
  match kind with
  | "json" => (r.get 0 : Option json.Value).map (·.line)
  | "maybe" => (r.get 0 : Option (Option json.Value)).map fun j => match j with | some j => "some " ++ j.line | none => "none"
  | "texts" => (r.get 0 : Option (List (Option String))).map fun l => (texts l).line
  | "ints" => (r.get 0 : Option (Array Int)).map fun l => (json.Value.list (l.toList.map .int)).line
  | "grid" => (r.get 0 : Option (List (List (Option String)))).map fun l => (json.Value.list (l.map texts)).line
  | "bytes" => (r.get 0 : Option (List ByteArray)).map fun l => (json.Value.list (l.map fun b => .text (hex.text b))).line
  | "jsons" => (r.get 0 : Option (List json.Value)).map fun l => (json.Value.list l).line
  | "days" => (r.get 0 : Option (List Std.Time.PlainDate)).map fun l => (json.Value.list (l.map fun d => .text (postgres.dateText d))).line
  | "floats" => (r.get 0 : Option (List Float)).map fun l => (json.Value.list (l.map fun f => .int f.toBits.toNat)).line
  | "decimals" => (r.get 0 : Option (List Decimal)).map fun l => (json.Value.list (l.map fun d => .text d.text)).line
  | _ => none
def valueIn (s : String) : postgres.Value :=
  if ["D", "T", "P", "M", "Z"].contains (s.take 1).toString then timeValue (s.take 1).toString (s.drop 1).toString.toInt! else
  let rest := (s.drop 1).toString
  if s.startsWith "j" then .json ((json.read rest).getD .null) else if s.startsWith "a" then listIn ((json.read rest).getD .null) else
  if s.startsWith "f" then .float (.ofBits (.ofNat rest.toNat!)) else if s.startsWith "d" then .decimal ((Decimal.read rest).getD 0) else
  if s.startsWith "s" then .text rest else if s.startsWith "n" then .nat rest.toNat! else if s.startsWith "i" then .int rest.toInt!
  else if s.startsWith "b" then .bool (rest == "t") else if s.startsWith "x" then .bytes ((postgres.bytesIn ("\\x" ++ rest).toUTF8).getD .empty) else .null
/-- `$1` and so on in a text from outside, as the values that belong there. -/
def sqlOf (text : String) (values : postgres.Values) : postgres.Sql := match text.splitOn "$" with
  | [] => .unchecked ""
  | first :: rest => rest.foldl (init := .unchecked first) fun out piece =>
    let n := (piece.takeWhile Char.isDigit).toString
    if n.isEmpty then out ++ .unchecked ("$" ++ piece) else sql!"{out}{values[n.toNat! - 1]?.getD .null}{postgres.Sql.unchecked (piece.drop n.length).toString}"
tsu function next -> limit (most : nat) | ask (sql : postgres.Sql) | begin | commit | rollback | undo | done writes steps :=
  match steps with
  | [] => done []
  | s :: rest => match s.splitOn "\t" with
    | "q" :: sql :: values => ask (sqlOf sql (values.map valueIn)) rest
    | ["limit", n] => limit n.toNat! rest
    | ["begin"] => begin rest | ["commit"] => commit rest | ["rollback"] => rollback rest | _ => undo rest
def shown (r : postgres.Rows) : String :=
  let row (r : postgres.Row) := "|".intercalate (r.toList.map fun | none => "NULL" | some b => if b.size > 2000 then s!"{b.size} bytes" else String.fromUTF8Lossy b)
  if r.rows.size > 1000 then s!"{r.rows.size} rows [{r.tag}]" else ";".intercalate (r.rows.toList.map row) ++ s!" [{r.tag}]"
tsu function rowText (rows : postgres.Rows) -> ok (text : text) :=
  if ["json", "maybe", "texts", "ints", "grid", "bytes", "jsons", "days", "floats", "decimals"].contains (rows.names.back?.getD "") then ok ((rows.one (readAs (rows.names.back?.getD ""))).getD "not that" ++ "\n") else
  if rows.names.back? == some "right" then ok s!"{(rows.rows.filter (right · == some true)).size} of {rows.rows.size} right\n" else
  if rows.names.back? == some "agrees" then ok s!"{(rows.rows.filter (agrees · == some true)).size} of {rows.rows.size} agree\n" else ok ("rows " ++ shown rows ++ "\n")
tsu function no (problem : postgres.Problem) -> ok (text : text) := ok s!"refused {problem.code} {problem.message} [{problem.constraint}]{match problem.position with | some n => s!" at {n}" | none => ""}{if problem.hint.isEmpty then "" else s!" hint {problem.hint}"}{if problem.table.isEmpty then "" else s!" in {problem.table}.{problem.column}"}\n"
tsu function end_ (why : text) -> ok (text : text) := ok s!"lost {why}\n"
tsu function unsure (why : text) -> ok (text : text) := ok s!"unknown {why}\n"

namespace asker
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

/-- all steps -/
tsu part all (conn : postgres.ready, seconds : nat) -> done | lost
  repeat
    next
      | done => postgres.close; return done
      | limit => postgres.limitAnswers; continue
      | commit | rollback | undo => print text="not here\n"; continue
      | begin =>
        postgres.begin
          | lost => end_; print; return lost
        print text="begun\n"
        inside
          | lost => return lost
        continue
      | ask =>
        postgres.query
          | rows => rowText; print; continue
          | refused => no; print; continue
          | lost => end_; print; return lost
end asker
tsu use asker as safeAsker with postgres as postgresTls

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

tsu function trusting (pem : text) -> ok (data : bytes) := ok pem.toUTF8
/-- NAME:PORT -/
tsu function target (text : text) -> ok (host : text, port : nat) := let port := ((text.splitOn ":").getLast?).getD ""; ok (text.dropEnd (port.length + 1)).toString (port.toNat?.getD 0)
tsu main (outside : outside)
  arguments
    | err => exit status=9
  start
  environment name="SECONDS"
    | missing => exit status=9
  secondsIn
  environment name="PASSWORD" text=password
    | missing => exit status=9
  environment name="DATABASE" text=there
    | missing => exit status=9
  environment name="TRUST" text=pem
    | missing =>
      open_ text=there
        | refused => no; print; exit status=3
        | failed => end_; print; exit status=4
      asker.all
        | done => exit status=0
        | lost => exit status=5
  trusting
  trustIn
    | bad => print text="no trust\n"; exit status=9
  target text=there
  dns.server
    | bad => exit status=9
  postgresTls.connect user="postgres" database="postgres"
    | refused => no; print; exit status=3
    | failed => end_; print; exit status=4
  safeAsker.all
    | done => exit status=0
    | lost => exit status=5
