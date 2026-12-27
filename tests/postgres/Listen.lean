/-! Listens to the channels in its arguments and says what it hears: SECONDS for each wait, ROUNDS waits, and after each one that heard nothing, `there` or `lost`. -/
tsu function number (text : text) -> ok (n : nat) := ok (text.toNat?.getD 0)
tsu function secondsOf (n : nat) -> ok (seconds : nat) := ok n
tsu function lessOf (n : nat) -> ok (n : nat) | none := match n with | 0 => none | n + 1 => ok n
tsu function said (notices : postgres.Notices) -> ok (text : text) := ok (String.join (notices.map fun n => s!"{n.channel}|{if n.text.length > 100 then s!"{n.text.length}" else n.text}\n") ++ s!"= {notices.length}\n")
tsu function lostText (why : text) -> ok (text : text) := ok s!"lost {why}\n"
tsu function no (problem : postgres.Problem) -> ok (text : text) := ok s!"refused {problem.code} {problem.message}\n"
tsu function poolOf (address : address, password : text) -> ok (server_ : postgres.Server) := ok { place := .here address, user := "postgres", database := "postgres", password }
tsu function pem (text : text) -> ok (data : bytes) := ok text.toUTF8
tsu function portOf (address : address) -> ok (port : nat) := ok address.port.toNat
namespace hearer
/-- to the end -/
tsu part all (conn : postgres.listening, seconds : nat, n : nat) -> done
  repeat
    lessOf
      | none => postgres.closeListening; print text="done\n"; return done
    postgres.waitNotices
      | some => said; print; continue
      | lost => lostText; print; return done
      | none => print text="none\n"
    postgres.stillThere
      | ok => print text="there\n"
      | lost => lostText; print; return done
/-- after a refusal the connection is as before -/
tsu part begin_ (conn : postgres.ready, channels : texts, seconds : nat, values : postgres.Values) -> ok (conn : postgres.listening) | not
  postgres.listen
    | lost => lostText; print; return not
    | refused =>
      no
      print
      postgres.query sql="select 5"
        | lost => lostText; print; return not
        | refused => postgres.close; return not
        | rows => print text="still there\n"; postgres.close; return not
  print text="listening\n"
  return ok
end hearer
tsu use hearer as safeHearer with postgres as postgresTls
tsu function noValues -> ok (values : postgres.Values) := ok []

tsu main
  arguments
    | err => exit status=9
  noValues
  environment name="SECONDS" text=text
    | missing => exit status=9
  number
  secondsOf
  environment name="ROUNDS" text=text
    | missing => exit status=9
  number
  environment name="PASSWORD" text=password
    | missing => exit status=9
  environment name="DATABASE" text=text
    | missing => exit status=9
  address
    | bad => exit status=9
  environment name="POOL" text=text
    | ok =>
      poolOf
      postgres.setUpPool
      postgres.poolListen channels=arguments
        | none => lostText; print; exit status=0
      print text="listening\n"
      hearer.all
      exit status=0
    | missing => noValues
  environment name="TRUST" text=text
    | missing =>
      postgres.connect user="postgres" database="postgres"
        | refused | failed => exit status=8
      hearer.begin_ channels=arguments
        | not => exit status=0
      hearer.all
      exit status=0
  pem
  trustIn
    | bad => exit status=9
  portOf
  dns.server
    | bad => exit status=9
  postgresTls.connect host="127.0.0.1" user="postgres" database="postgres"
    | refused | failed => exit status=8
  safeHearer.begin_ channels=arguments
    | not => exit status=0
  safeHearer.all
  exit status=0
