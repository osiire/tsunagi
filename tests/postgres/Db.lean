
/-- What a plan ends with: not a text, to see that any type will do. -/
structure Told where
  words : List String
  number : Nat
tsu plans told of Told

def cents (name : String) : postgres.Db Nat := do
  match ← postgres.Db.one? sql!"select cents from purse where name = {name}" (·.get 0) with
  | some n => return n
  | none => .failed s!"there is no {name}"
/-- The first name that is free. -/
def add (name : String) (cents : Nat) : postgres.Db String := do
  for i in List.range 4 do
    let name := if i == 0 then name else s!"{name}{i + 1}"
    match ← postgres.Db.tryQuery sql!"insert into purse values ({name}, {cents})" with
    | .ok _ => return name
    | .error p => if p.code != "23505" then .failed p.text
  .failed "all names are taken"
/-- The arguments, with a blank between the words. -/
def planOf (s : String) : told.Plan := match s.splitOn " " with
  | ["add", name, n] => return ⟨[← add name n.toNat!], 0⟩
  | ["move", a, b, n] => do
    let n := n.toNat!
    let changed ← postgres.Db.change sql!"update purse set cents = cents + {n}::bigint where name = {b}"
    if (← cents a) < n then .failed s!"{a} has not so much"
    let more ← postgres.Db.change sql!"update purse set cents = cents - {n}::bigint where name = {a}"
    return ⟨[a, b], changed + more⟩
  | ["all"] => do
    let l ← postgres.Db.all sql!"select name, cents from purse order by name" fun r => return (← r.get 0, ← r.get 1)
    return ⟨l.map (·.1), (l.map fun (p : String × Nat) => p.2).sum⟩
  | ["setting", name] => do
    let some s ← postgres.Db.one? sql!"select current_setting({name})" (·.get 0) | .failed "no setting"
    return ⟨[s], 0⟩
  | ["many"] => do
    let _ ← postgres.Db.one? sql!"select generate_series(1, 2)" (·.get 0 : postgres.Row → Option Nat)
    return ⟨[], 0⟩
  | ["peek", name] => do
    let n ← postgres.Db.change sql!"delete from purse where name = {name}"
    .undone ⟨[], n⟩
  -- As `postgres/README.md` says it for another isolation level: only as the first question.
  | ["level", how] => do
    if how == "late" then let _ ← postgres.Db.query sql!"select 1"
    if how == "tried" then let _ ← postgres.Db.tryQuery sql!"set transaction isolation level serializable"
    else let _ ← postgres.Db.change sql!"set transaction isolation level serializable"
    let s ← postgres.Db.one? sql!"show transaction_isolation" (·.get 0)
    return ⟨s.toList, 0⟩
  -- One word for each question: `in...` works with the server of the tests, and `bad` does not. `?` tries it, `!` gives up, and with `~` nothing is kept.
  | "ask" :: l => do
    let mut n := 0
    let mut words := []
    for w in l do
      if w == "!" then .failed "given up"
      else if w == "~" then .undone ()
      else if w == "zero" then let _ ← postgres.Db.query (.unchecked "in\x00")
      else if w.startsWith "?" then match ← postgres.Db.tryQuery (.unchecked (w.drop 1).toString) with
        | .ok _ => n := n + 1
        | .error p => words := words ++ [p.code]
      else let _ ← postgres.Db.query (.unchecked w); n := n + 1
    return ⟨words, n⟩
  | _ => .failed "what?"

tsu cell steps : texts := []
tsu function start (arguments : texts) -> ok writes steps := ok arguments
tsu function next -> plan (plan : told.Plan) | done writes steps := match steps with | [] => done [] | s :: l => plan (planOf s) l
tsu function good (result : Told) -> ok (text : text) := ok s!"done {result.words} {result.number}\n"
tsu function bad (word : text, why : text) -> ok (text : text) := ok s!"{word} {why}\n"
tsu function no (problem : postgres.Problem) -> ok (text : text) := ok s!"refused {problem.code}\n"

namespace runner
tsu part all (conn : postgres.ready) -> done | lost
  repeat
    next
      | done => postgres.close; return done
    told.run seconds=5
      | done => good; write | ok | err => continue
      | failed => bad word="failed"; write | ok | err => continue
      | refused => no; write | ok | err => continue
      | lost => bad word="lost"; write | ok | err => return lost
      | unknown => bad word="unknown"; write | ok | err => return lost
tsu part pooled -> done
  repeat
    next
      | done => return done
    told.poolRun seconds=2
      | done => good; write | ok | err => continue
      | failed => bad word="failed"; write | ok | err => continue
      | refused => no; write | ok | err => continue
      | none => bad word="none"; write | ok | err => continue
      | lost => bad word="lost"; write | ok | err => continue
      | unknown => bad word="unknown"; write | ok | err => continue
end runner
tsu use told as safeTold with postgres as postgresTls
tsu use runner as safeRunner with postgres as postgresTls, told as safeTold

/-- One connection in the pool: so if one is not given back, the next plan gets none. -/
tsu function serverIn (there : text, password : text) -> ok (server_ : postgres.Server, address : address) | bad :=
  match Address.read there with | some a => ok { place := .here a, user := "postgres", database := "postgres", password, most := 1, settings := [("statement_timeout", "50000"), ("application_name", "plans")] } a | none => bad
tsu function safely (there : text, password : text, trust : trust) -> ok (server_ : postgres.Server, host : text, port : nat, server : address) | bad :=
  match Address.read there with
  | some a => ok { place := .secure a.ip.text a.port.toNat a trust, user := "postgres", database := "postgres", password, most := 1, settings := [("statement_timeout", "50000"), ("application_name", "plans")] } a.ip.text a.port.toNat a
  | none => bad
tsu function pem (text : text) -> ok (data : bytes) := ok text.toUTF8

tsu main
  arguments
    | err => exit status=9
  start
  environment name="DATABASE" text=there
    | missing => exit status=9
  environment name="PASSWORD" text=password
    | missing => exit status=9
  environment name="TRUST"
    | missing =>
      serverIn
        | bad => exit status=9
      environment name="POOL"
        | ok => postgres.setUpPool; runner.pooled; exit status=0
        | missing =>
          postgres.connect user="postgres" database="postgres" seconds=5
            | refused | failed => exit status=8
          runner.all
            | done => exit status=0
            | lost => exit status=5
  pem
  trustIn
    | bad => exit status=9
  safely
    | bad => exit status=9
  environment name="POOL"
    | ok => postgresTls.setUpPool; safeRunner.pooled; exit status=0
    | missing =>
      postgresTls.connect user="postgres" database="postgres" seconds=5
        | refused | failed => exit status=8
      safeRunner.all
        | done => exit status=0
        | lost => exit status=5
