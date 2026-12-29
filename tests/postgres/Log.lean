/-! Asks in every way that there is, with a log: the test compares what it says with what the server was asked. -/
tsu plans told of nat
def work : told.Plan := do
  let n ← postgres.Db.change sql!"in {"Ann"} \n1"
  let _ ← postgres.Db.tryQuery sql!"in2"
  let _ ← postgres.Db.tryQuery sql!"bad"
  let _ ← postgres.Db.query sql!"in3"
  return n
def undone : told.Plan := do let _ ← postgres.Db.query sql!"in4"; .undone 0
def wrong : told.Plan := do let _ ← postgres.Db.query sql!"in5"; let _ ← postgres.Db.query sql!"bad"; return 0
tsu function plans -> ok (work : told.Plan, undone : told.Plan, wrong : told.Plan, channels : texts) := ok _root_.work _root_.undone _root_.wrong ["a", "B\"c"]
tsu function one -> ok (sql : postgres.Sql) := ok sql!"select {"a \"b\"\n日本"}, {5}, {(-5 : Int)}, {true}, {(none : Option Nat)}, {(⟨#[0, 255]⟩ : ByteArray)}, {[some "x", none]}, {"".pushn 'y' 10000}, {"".pushn 'z' 10001}"
tsu function pem (text : text) -> ok (data : bytes) := ok text.toUTF8
tsu function portOf (address : address) -> ok (port : nat) := ok address.port.toNat

namespace asker
tsu part all (conn : postgres.ready) -> done | wrong
  one
  postgres.query seconds=5
    | refused => postgres.close; return wrong
    | lost => return wrong
  plans
  told.run plan=work seconds=5
    | failed | refused => postgres.close; return wrong
    | lost | unknown => return wrong
  told.run plan=undone seconds=5
    | failed | refused => postgres.close; return wrong
    | lost | unknown => return wrong
  told.run plan=wrong seconds=5
    | failed | done => postgres.close; return wrong
    | lost | unknown => return wrong
    | refused => postgres.listen seconds=5
        | refused => postgres.close; return wrong
        | lost => return wrong
  postgres.stillThere seconds=5
    | lost => return wrong
  postgres.closeListening
  return done
end asker
tsu use told as safeTold with postgres as postgresTls
tsu use asker as safeAsker with postgres as postgresTls, told as safeTold

tsu logged main
  environment name="PASSWORD" text=password
    | missing => exit status=9
  environment name="DATABASE" text=text
    | missing => exit status=9
  address
    | bad => exit status=9
  environment name="TRUST" text=text
    | missing =>
      postgres.connect user="postgres" database="postgres" seconds=5
        | refused | failed => exit status=8
      asker.all
        | done => log.exit status=0
        | wrong => log.exit status=5
  pem
  trustIn
    | bad => exit status=9
  portOf
  dns.server
  postgresTls.connect host="127.0.0.1" user="postgres" database="postgres" seconds=5
    | refused | failed => exit status=8
  safeAsker.all
    | done => log.exit status=0
    | wrong => log.exit status=5
