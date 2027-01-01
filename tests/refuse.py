#!/usr/bin/env python3
"""Lean files that must be refused, each with the line and words that the message must have, and some that must work."""
import concurrent.futures, os, re, subprocess, sys, tempfile
ROOT = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/.."); failed = 0
HEAD = "module\npublic import Tsunagi public import TsunagiHttp public import Shared.Counts\npublic section\nopen Tsunagi\n"  # so the text below begins at line 5
TLS = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import TsunagiHttp.Https\n")
GRPC = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import TsunagiGrpc\n")
REDIS = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import TsunagiRedis\n")
RABBIT = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import TsunagiRabbitmq public import TsunagiRabbitmqPostgres\n")
METRICS = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import Tsunagi.Metrics\n")
LOG = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import Tsunagi.Log\n")
CONFIG = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import Tsunagi.Log public import Tsunagi.Config\n")
SCHEDULE = LOG.replace("import Tsunagi.Log\n", "import Tsunagi.Log public import Tsunagi.Schedule\n")
JSON = HEAD.replace("import Shared.Counts\n", "import Shared.Counts public import Tsunagi.Json\n")
U = '\ntsu config settings of A file ".a.conf" environment "A"'
MAIN = "\ntsu main\n  f\n  exit status=0"
P = "tsu part f (conn : http.owing) -> done\n"
D = "namespace lib\ntsu state call of nothing with n : nat\ntsu part take (n : nat) -> ok (it : call)\n  call.make\n  return ok\ntsu part answer (it : call) -> done\n  call.open\n  return done\nend lib\n"
C = "tsu function empty -> ok (data : bytes) := ok .empty\ntsu function good -> ok (status : grpc.Status) := ok {}\ntsu part f (call : grpc.call) -> done\n"
BAD = [
 ("no type with a form in JSON", "abbrev A := Nat\ntsu json A", 6, "'A' is no `structure`"),
 ("a type that needs another one", "structure A (α : Type) where\n  a : α\ntsu json A", 7, "'A' needs something to be a type"),
 ("nothing says what is inside", "structure B where\n  b : Nat\nstructure A where\n  x : List B\ntsu json A", 9, "'x' is List B, and nothing says what that is in JSON. Say `tsu json`"),
 ("a type with itself inside", "structure A where\n  n : Nat\n  l : List A\ntsu json A", 8, "A type that has itself inside"),
 ("a proof inside", "structure A where\n  n : Nat\n  p : 0 < n\ntsu json A", 8, "'p' "),
 ("a word with values", "inductive A | a | b (n : Nat)\ntsu json A", 6, "'b' has values in it"),
 ("another name for nothing", 'structure A where\n  n : Nat\ntsu json A with m as "x"', 7, "there is no 'm' in 'A'. There are n"),
 ("two other names for one", 'structure A where\n  n : Nat\ntsu json A with n as "x", n as "y"', 7, "'n' is there twice"),
 ("two with one name", 'structure A where\n  n : Nat\n  m : Nat\ntsu json A with n as "m"', 8, 'would be \"m\" in JSON'.replace("\\", "")),
 ("no name for TypeScript", 'structure A where\n  n : Nat\ntsu json A as "a b"', 7, "cannot be a name in TypeScript"),
 ("a setting that nothing can read", "structure B where\n  f : Nat → Nat\nstructure A where\n  b : B" + U, 9, "'b.f' is Nat → Nat, and nothing says how to read it"),
 ("a setting with a few values and no word for them", "inductive M | a | b\nstructure A where\n  m : M" + U, 8, "`config.oneOf`"),
 ("settings that are no `structure`", "abbrev A := Nat" + U, 6, "'A' is no `structure`"),
 ("two settings with one name in the environment", "structure B where\n  c : Nat\nstructure A where\n  b : B\n  b_c : Nat" + U, 10, "'b.c' and 'b_c' would both be A_B_C"),
 ("a file with settings somewhere else", 'structure A where\n  n : Nat\ntsu config settings of A file "/etc/a.conf" environment "A"', 7, "`settings.loadFrom`"),
 ("a small name in the environment", 'structure A where\n  n : Nat\ntsu config settings of A file ".a.conf" environment "a"', 7, "take capital letters"),
 ("a `check` that is none", 'structure A where\n  n : Nat\ndef c (n : Nat) : List String := []\ntsu config settings of A file ".a.conf" environment "A" check c', 8, "mismatch"),
 ("a plan with an hour that is none", '\ntsu schedule nightly at "0 24 * * *"\n  now', 6, "24 is no hour"),
 ("a plan for a day that never comes", 'def p : schedule.Plan :=\n  plan! "0 0 30 2 *"', 6, "there is no such day"),
 ("a plan with seconds", '\ntsu schedule nightly at "0 0 3 * * *"\n  now', 6, "`every 10s`"),
 ("a mistake in a job", 'tsu log accepted info "accepted" (id : nat)\ntsu schedule nightly at "0 3 * * *"\n  accepted', 7, "needs id: nat"),
 ("something open after a job", '\ntsu schedule nightly at "0 3 * * *"\n  net.listenOn port=1\n    | failed => return ok', 7, "open"),
 ("a cell with a type of two words", 'tsu cell marks : List String := []\ntsu main\n  exit status=0', 5, "`abbrev Name := List String`"),
 ("a value with a type of two words", 'tsu function more (l : List String) -> ok (l : nat) := ok 1\ntsu main\n  exit status=0', 5, "`abbrev Name := List String`"),
 ("a type with an arrow", 'tsu cell f : Nat → Nat := id', 5, "`abbrev Name := Nat → Nat`"),
 ("half a type", 'tsu cell marks : List := []', 5, "'List' needs more to be a type"),
 ("a port that is none", "def p : Port := 65536", 5, "OfNat Port 65536"),
 ("a secret in the log", 'tsu log accepted info "accepted" (key : Secret)', 5, "Shown Secret"),
 ("a secret in a text", 'def f (s : Secret) : String := s!"{s}"', 5, "ToString Secret"),
 ("settings with a mistake that nobody handles", "structure A where\n  n : Nat" + U + "\ntsu part f -> done\n  settings.load\n  return done", 9, "the outcomes ok, bad"),
 ("a line without one of its values", 'tsu log accepted info "accepted" (id : nat, user : text)\ntsu function g -> ok (id : nat) := ok 1\ntsu part f -> done\n  g\n  accepted\n  return done', 9, "needs user: text"),
 ("a line with a value of another type", 'tsu log accepted info "accepted" (id : nat)\ntsu function g -> ok (id : text) := ok ""\ntsu part f -> done\n  g\n  accepted\n  return done', 9, "'id' is text"),
 ("a counter without its label", 'tsu counter orders "orders" (kind : text)\ntsu part f -> done\n  orders\n  return done', 7, "needs kind: text"),
 ("a label that is no text", 'tsu counter orders "orders" (body : bytes)', 5, "Label ByteArray"),
 ("a label that Prometheus keeps", 'tsu histogram packing "packing" (le : text)', 5, "keeps 'le'"),
 ("a label that the part has already", 'tsu counter orders "orders" (amount : nat)', 5, "has a 'amount' already"),
 ("a label that is there twice", 'tsu gauge waiting "waiting" (deskName : text, desk_name : text)', 5, "the label 'desk_name' is there twice"),
 ("a name that Prometheus does not take", 'tsu counter größe "sizes"', 5, "only letters from a to z"),
 ("a name of every program", 'tsu gauge process.memory "memory"', 5, "for what every program has"),
 ("bounds that do not grow", 'tsu histogram packing "packing" below 10, 10', 5, "larger than the one before"),
 ("a level that is none", '\ntsu log accepted inof "accepted"', 6, "there is no level 'inof'"),
 ("to log at the level `off`", '\ntsu log accepted off "accepted"', 6, "there is no level 'off'"),
 ("a value that no line can show", 'structure A where\n  n : Nat\ntsu log accepted info "accepted" (id : nat,\n  a : A)', 8, "Shown A"),
 ("a name that each line has", '\ntsu log accepted info "accepted" (time : nat)', 6, "each line has a 'time' already"),
 ("a value twice in a line", '\ntsu log accepted info "accepted" (id : nat, id : text)', 6, "'id' is there twice"),
 ("something open in a line", '\ntsu log accepted info "accepted" (conn : connection)', 6, "a function can only use values"),
 ("something after the end of the program", 'tsu part f -> never\n  log.exit status=0\n  finish\ntsu log accepted info "accepted"', 7, "this is never reached"),
 ("to come back from what never does", 'tsu part f -> never\n  return never', 6, "there is no `never` to return"),
 ("what never comes back, with something for its caller", 'tsu part f -> never (n : nat)\n  finish', 5, "gives nothing back"),
 ("a part that comes back, with one inside that never does", 'tsu log accepted info "accepted"\ntsu part f -> done\n  log.exit status=0', 7, "a part with exits cannot use 'log.exit', since its caller may hold open things. If nothing comes after this part, let it say `-> never`"),
 ("the name of a directory for what is in it", 'tsu part f (directory : place) -> ok (path : place) | bad\n  placeIn path=directory name="x"\n    | bad => return bad\n  return ok', 6, "needs within: place, but there is no 'within'"),
 ("a file at a place that nobody names", 'tsu part f (p : place) -> ok (data : bytes) | no\n  loadFile\n    | missing | err => return no\n  return ok', 6, "needs name: ownFile, but there is no 'name'. In its place it can take place, with path=NAME"),
 ("something open at the end of the program", 'tsu log accepted info "accepted"\ntsu part f (conn : connection) -> never\n  log.exit status=0', 7, "would leave open: conn"),
 ("a mistake in `tsu logged main`", 'tsu log accepted info "accepted" (id : nat)\ntsu part f -> done\n  return done\ntsu logged main\n  accepted\n  log.exit status=0', 9, "needs id: nat"),
 ("something after `tsu logged main`", 'tsu log accepted info "accepted"\ntsu part f -> done\n  return done\ntsu logged main\n  log.exit status=0\ndef a := 1', 10, "write this before `tsu main`"),
 ("to end the program in another thread", 'tsu log accepted info "accepted"\ntsu part f -> ok apart\n  accepted\n  log.exit status=0', 8, "'exit', which only the first thread can do"),
 ("a call that nobody answers", C + "  grpc.receiveOne\n    | over => return done\n  return done", 8, "leaves 'call' (grpc.call) open"),
 ("a call that is answered twice", C + "  empty\n  grpc.reply\n  grpc.reply\n  return done", 10, "there is no 'call'"),
 ("a call that is over already", C + "  good\n  grpc.receiveOne\n    | over => grpc.finish; return done\n  grpc.finish\n  return done", 10, "there is no 'call'"),
 ("a call whose client has gone", C + "  grpc.receiveOne\n  empty\n  grpc.reply\n  return done", 8, "the outcomes ok, over of `grpc.receiveOne`"),
 ("a message of which nobody says what became", 'tsu part f -> done\n  rmq.receive queue="a"\n    | ended => return done\n  return done', 6, "leaves 'delivery' (rmq.delivery) open"),
 ("a message that is done twice", 'tsu part f (delivery : rmq.delivery) -> done\n  rmq.ack\n    | gone => return done\n  rmq.nack\n    | gone => return done\n  return done', 8, "there is no 'delivery'"),
 ("a message that is forgotten when something goes wrong", 'tsu function g -> ok | bad := bad\ntsu part f (delivery : rmq.delivery) -> done\n  g\n    | bad => return done\n  rmq.ack\n    | ok | gone => return done', 7, "leaves 'delivery' (rmq.delivery) open"),
 ("a message that waits for the database and is forgotten", 'tsu part f (delivery : rmq.delivery, received : rmq.Received, work : rmqPostgres.Work) -> done\n  rmqPostgres.handle seconds=5\n    | done | twice | later | never | stuck => return done', 6, "leaves 'delivery' (rmq.delivery) open"),
 ("a seat that is not given back", 'tsu part f (conn : connection, seat : door.seat) -> ok\n  noDelay\n    | err => close it=conn; return ok\n  close it=conn\n  door.leave\n  return ok', 7, "leaves 'seat'"),
 ("a connection that breaks and nobody looks", 'tsu part f (delivery : rmq.delivery) -> done\n  rmq.ack\n  return done', 6, "gone"),
 ("a message that is sent and nobody asks what became of it", 'tsu part f (message : rmq.Message) -> done\n  rmq.publish seconds=1\n    | refused => return done\n  return done', 6, "unknown"),
 ("a notification that may be lost and nobody asks", 'tsu part f -> done\n  redis.receive channel="a"\n    | ended => return done\n  return done', 6, "missed"),
 ("something published and nobody asks what became of it", 'tsu part f (body : bytes) -> done\n  redis.publish channel="a" seconds=1\n    | refused => return done\n  return done', 6, "unknown"),
 ("a question that is left alone", 'tsu part f (call : grpc.asked) -> done\n  grpc.nextAnswer\n    | over => return done\n  return done', 6, "leaves 'call' (grpc.asked) open"),
 ("a duty that nobody does", D + "tsu main\n  lib.take n=1\n  finish", 16, "would leave open: it"),
 ("a duty that is left on one way", D + 'tsu function g -> yes | no := yes\ntsu part f -> done\n  lib.take n=1\n  g\n    | yes => lib.answer; return done\n    | no => return done', 17, "leaves 'it' (lib.call) open"),
 ("a duty done twice", D + "tsu main\n  lib.take n=1\n  lib.answer\n  lib.answer\n  finish", 17, "there is no 'it'"),
 ("a duty of another library", D + "tsu main\n  lib.take n=1\n  lib.call.open\n  finish", 16, "only the library 'lib'"),
 ("a duty out of nothing", D + "tsu main\n  lib.call.make n=1\n  lib.answer\n  finish", 15, "only the library 'lib'"),
 ("to close a duty", D + "tsu main\n  lib.take n=1\n  close\n  finish", 16, "'it' is lib.call"),
 ("another kind of duty", D + "tsu use lib as other\ntsu main\n  lib.take n=1\n  other.answer\n  finish", 17, "'it' is lib.call"),
 ("a duty in a pool", D + "tsu pool p of lib.call most 3", 14, "is not open in Linux"),
 ("a duty in a cell", D + "tsu cell c : lib.call := 1", 14, "only parts can have a lib.call"),
 ("a duty to another thread", D + "tsu part f (it : lib.call) -> ok apart\n  lib.answer\n  return ok", 14, "belongs to the tasks of the first thread"),
 ("a cell in another thread", 'tsu cell n : nat := 0\ntsu function f -> ok (n : nat) apart reads n := ok n', 6, "nobody else could use these cells"),
 ("an update of what is no cell", 'tsu update f -> ok of n := ok 1', 5, "there is no cell 'n'"),
 ("an update that waits", 'tsu cell n : nat := 0\ntsu update f -> ok of n := if n = 0 then wait else ok n', 6, "only `tsu updateWhen`"),
 ("a wait that never waits", 'tsu cell n : nat := 0\ntsu updateWhen f -> ok of n := ok 1', 6, "this never waits"),
 ("a wait for nothing", 'tsu updateWhen f -> ok := wait', 5, "say for which cells it waits"),
 ("a wait that changes the cell", 'tsu cell n : nat := 0\ntsu updateWhen f -> ok of n := if n = 0 then wait (n + 1) else ok n', 6, "Function expected"),
 ("an outcome with the name of `wait`", 'tsu cell n : nat := 0\ntsu updateWhen f -> ok | wait of n := if n = 0 then wait else ok n', 6, "Take another name"),
 ("an outcome with the name of `late`", 'tsu cell n : nat := 0\ntsu updateWhenBy f -> ok | late of n := if n = 0 then wait else ok n', 6, "`late` is there already"),
 ("a deadline twice", 'tsu cell n : nat := 0\ntsu updateWhenBy f (deadline : time) -> ok of n := if n = 0 then wait else ok n', 6, "`deadline` is there already"),
 ("a wait without its deadline", 'tsu cell n : nat := 0\ntsu updateWhenBy f -> ok of n := if n = 0 then wait else ok n\ntsu part g -> done\n  f\n    | late => return done\n  return done', 8, "deadline"),
 ("a function that waits for nothing has no `orRead`", 'tsu cell n : nat := 0\ntsu update f -> ok of n := ok 1\ntsu part g (conn : connection) -> done\n  f.orRead\n    | ready | err =>\n  close it=conn\n  return done', 8, "Only what `tsu updateWhen`"),
 ("a wait with an outcome `ready` has no `orRead`", 'tsu cell n : nat := 0\ntsu updateWhen f -> ready of n := if n = 0 then wait else ready n\ntsu part g (conn : connection) -> done\n  f.orRead\n    | ready | err =>\n  close it=conn\n  return done', 8, "no outcome `ready`"),
 ("a wait for a file", 'tsu cell n : nat := 0\ntsu updateWhen f -> ok of n := if n = 0 then wait else ok n\ntsu part g (conn : file) -> done\n  f.orRead\n    | ready => close it=conn; return done\n    | err => close it=conn; return done\n  close it=conn\n  return done', 8, "conn"),
 ("the connection is there after a wait for both", 'tsu cell n : nat := 0\ntsu updateWhen f -> ok of n := if n = 0 then wait else ok n\ntsu part g (conn : connection) -> done\n  f.orRead\n    | ready | err => close it=conn\n  return done', 8, "conn"),
 ("nobody asks whether it was too late", 'tsu cell n : nat := 0\ntsu updateWhenBy f -> ok of n := if n = 0 then wait else ok n\ntsu part g (deadline : time) -> done\n  f\n  return done', 8, "late"),
 ("an update that forgets the cell", 'tsu cell n : nat := 0\ntsu update f -> ok (m : nat) of n := ok n', 6, "Nat"),
 ("an outcome without `=>` over another one", 'tsu function g -> yes | no := yes\ntsu part f -> done\n  g\n    | no\n    | yes => print text="yes"\n  return done', 8, "`| no` has no `=>`, so it would do the same as `| yes` below it"),
 ("the same at the end of a line", 'tsu function g -> yes | no | other := yes\ntsu part f -> done\n  g\n    | no |\n      other => return done\n  return done', 8, "`| no` has no `=>`"),
 ("a queue for what is open", 'tsu queue q of connection most 5', 5, "Only values can be sent"),
 ("a queue without room", 'tsu queue q of nat most 0', 5, "room for 1 to 1000000"),
 ("nobody asks whether an inbox is full", 'tsu queue q of nat most 5\ntsu part f (to : q.to) -> done\n  q.send data=1\n  return done', 7, "the outcomes ok, full, gone of `q.send` have no `|` line"),
 ("the wrong value for an inbox", 'tsu queue q of nat most 5\ntsu part f (to : q.to) -> done\n  q.send data="a"\n    | ok | full | gone => return done', 7, "data"),
 ("an inbox that nobody closes", 'tsu queue q of nat most 5\ntsu part f -> done\n  q.open\n  return done', 7, "'inbox' (q.inbox)"),
 ("to receive with an address", 'tsu queue q of nat most 5\ntsu part f (to : q.to) -> done\n  q.receive inbox=to\n  return done', 7, "inbox"),
 ("the address of another queue", 'tsu queue q of nat most 5\ntsu queue r of nat most 5\ntsu part f (to : r.to) -> done\n  q.send data=1\n    | ok | full | gone => return done', 8, "r.to"),
 ("an inbox closed like a file", 'tsu queue q of nat most 5\ntsu part f (inbox : q.inbox) -> done\n  close it=inbox\n  return done', 7, "inbox"),
 ("an inbox after it went to an actor", 'tsu queue q of nat most 5\ntsu part a (inbox : q.inbox) -> never\n  repeat\n    q.receive\ntsu part f (inbox : q.inbox) -> done\n  a.spawn\n  q.close\n  return done', 11, "inbox"),
 ("to spawn what gives something open", 'tsu part a (conn : connection) -> ok (conn : connection) apart\n  return ok\ntsu part f (conn : connection) -> done\n  a.spawn\n  return done', 8, "nobody would get it"),
 ("to spawn what gives something open, and is not apart", 'tsu part a (conn : connection) -> ok (conn : connection)\n  return ok\ntsu part f (conn : connection) -> done\n  a.spawn\n  return done', 8, "Close it in 'a'"),
 ("what never returns, and says `apart`", 'tsu part a -> never apart\n  repeat\n    after seconds=1\n    sleepUntil', 5, "it needs no `apart`. `a.spawn` begins it"),
 ("to spawn what there is not", 'tsu part f -> done\n  nothere.spawn\n  return done', 6, "there is no operation, function or part 'nothere.spawn'"),
 ("to spawn without what it needs", 'tsu part a (n : nat) -> never\n  finish\ntsu part f -> done\n  a.spawn\n  return done', 8, "there is no 'n'"),
 ("to use what went to a spawned task", 'tsu part a (conn : listener) -> never\n  close it=conn\n  finish\ntsu part f (conn : listener) -> done\n  a.spawn\n  close it=conn\n  return done', 10, "conn"),
 ("something after an actor that is called here", 'tsu queue q of nat most 5\ntsu part a (inbox : q.inbox) -> never\n  repeat\n    q.receive\ntsu part f (inbox : q.inbox) -> done\n  a\n  return done', 11, "this is never reached"),
 ("another thread spawns what only the first can do", 'tsu part a -> never\n  exit status=1\ntsu part f -> ok apart\n  a.spawn\n  return ok', 8, "'exit', which only the first thread can do"),
 ("another thread spawns what has a listener", 'tsu part a (conn : listener) -> done\n  close it=conn\n  return done\ntsu part b -> ok\n  net.listenOn port=18099\n    | failed => return ok\n  a.spawn conn=socket\n  return ok\ntsu part f -> ok apart\n  b\n  return ok', 14, "'conn' cannot leave the first thread"),
 ("anything that is open to another thread", 'tsu part f (conn : handle) -> done apart\n  close it=conn\n  return done', 5, "It can be anything that is open"),
 ("anything that is open from another thread", 'tsu part f (conn : connection) -> ok (conn : handle) apart\n  return ok', 5, "It can be anything that is open"),
 ("a listener to another thread", 'tsu part f (conn : listener) -> done apart\n  close it=conn\n  return done', 5, "'conn' (listener) cannot go to another thread"),
 ("a socket from another thread", 'tsu part f -> ok (socket : socket) | no apart\n  socket\n    | ok => return ok\n    | err => return no', 5, "'socket' (socket) cannot go to another thread"),
 ("a state of a listener to another thread", 'tsu state mine of listener\ntsu part f (conn : mine) -> done apart\n  mine.open it=conn\n  close it=conn\n  return done', 6, "cannot go to another thread"),
 ("a connection that another thread has", 'tsu part g (conn : connection) -> ok (conn : connection) | no apart\n  return ok\ntsu part f (conn : connection) -> ok (conn : connection)\n  g.begin it=job\n  noDelay\n    | ok | err => g.await it=job\n        | ok | no => return ok', 9, "there is no 'conn'"),
 ("nobody takes back what is open", 'tsu part g (conn : connection) -> ok (conn : connection) | no apart\n  return ok\ntsu part f (conn : connection) -> done\n  g.begin\n  g.forget\n  return done', 9, "can give something open, so nobody may forget it. Take 'g.await'"),
 ("a future with something open is left", 'tsu part g (conn : connection) -> ok (conn : connection) | no apart\n  return ok\ntsu part f (conn : connection) -> done\n  g.begin\n  return done', 8, "Take `g.await`"),
 ("something that another thread leaves open", 'tsu part f -> ok apart\n  socket\n    | ok => return ok\n    | err => return ok', 6, "open"),
 ("a thread that ends the program", 'tsu part f -> ok apart\n  exit status=1', 6, "only the first thread"),
 ("a thread that tells tasks of the first", 'tsu part g -> ok\n  tell key=1\n  return ok\ntsu part f -> ok apart\n  g\n  return ok', 9, "only the first thread"),
 ("a thread with a pool", 'tsu pool free of connection most 3\ntsu part f -> ok apart\n  free.take key=1\n    | ok => close it=it; return ok\n    | none => return ok', 7, "Pools belong to the first thread"),
 ("nobody waits for it", 'tsu function g -> ok (n : nat) apart := ok 1\ntsu part f -> done\n  g.begin\n  return done', 7, "Take `g.await`, or `g.forget`"),
 ("nobody waits for it at the end", 'tsu function g -> ok (n : nat) apart := ok 1\ntsu main\n  g.begin\n  finish', 8, "would leave open: it"),
 ("nobody waits for it on one of the ways", 'tsu function g -> yes | no apart := yes\ntsu part f -> done\n  g.begin it=job\n  g\n    | yes => g.await it=job\n        | yes | no => return done\n    | no => return done', 8, "leaves 'job' (g.future) open"),
 ("the same future twice", 'tsu function g -> ok apart := ok\ntsu part f -> done\n  g.begin\n  g.await\n  g.await\n  return done', 9, "there is no 'it'"),
 ("a second one over the first", 'tsu function g -> ok apart := ok\ntsu part f -> done\n  g.begin\n  g.begin\n  g.await\n  return done', 8, "the old one is still open"),
 ("the future of another part", 'tsu function g -> ok apart := ok\ntsu function h -> ok apart := ok\ntsu part f -> done\n  g.begin\n  h.await\n  return done', 9, "'it' is g.future"),
 ("a future in a cell", 'tsu function g -> ok apart := ok\ntsu cell c : g.future := 1', 6, "only parts can have a g.future"),
 ("a future out of nothing", 'tsu function g -> ok apart := ok\ntsu function f -> ok (it : g.future) := ok 1', 6, "only parts can have a g.future"),
 ("a future in a pool", 'tsu function g -> ok apart := ok\ntsu pool p of g.future most 3', 6, "a future is not open in Linux"),
 ("a future to another thread", 'tsu function g -> ok apart := ok\ntsu part f (it : g.future) -> ok apart\n  g.await\n  return ok', 6, "Only the task that has a future can wait for it"),
 ("a future of what is not apart", 'tsu function g -> ok := ok\ntsu part f (it : g.future) -> ok\n  return ok', 6, "is not `apart`"),
 ("to begin what is not apart", 'tsu function g -> ok := ok\ntsu part f -> ok\n  g.begin\n  return ok', 7, "there is no operation, function or part 'g.begin'"),
 ("no threads at all", 'tsu threads 0', 5, "1 to 1000"),
 ("two numbers of threads", 'tsu threads 2\ntsu threads 3', 6, "said already"),
 ("a file is left open", "tsu part f (path : path) -> done\n  openFile\n    | missing | err => return done\n  fileSize\n    | other | err => return done\n  close it=file\n  return done", 8, "leaves 'file' (file) open"),
 ("answer twice", P + '  http.answer status=200 body="a"\n  http.answer status=200 body="b"\n  return done', 7, "there is no 'conn'"),
 ("close it unanswered", P + "  close it=conn\n  return done", 6, "http.owing"),
 ("a state of a library", P + "  http.owing.open it=conn\n  close it=conn\n  return done", 6, "only the library 'http'"),
 ("the next request before the answer", 'tsu part f (conn : http.owing) -> done\n  http.nextRequest idle=5 seconds=5\n    | over => return done\n  http.answer status=200 body="a"\n  return done', 6, "http.owing"),
 ("two answers to a client that stays", 'tsu part f (conn : http.owing, answer : http.Answer) -> done\n  http.reply seconds=5\n    | over => return done\n  http.reply seconds=5\n    | over => return done\n  return done', 8, "http.client"),
 ("a client that stays is forgotten", 'tsu part f (conn : http.owing, answer : http.Answer) -> done\n  http.reply seconds=5\n    | over => return done\n  return done', 6, "http.client"),
 ("a file that is not there, and no answer", 'tsu part f (conn : http.owing, path : path) -> next (conn : http.client) | over\n  http.replyFile cache="" seconds=5\n    | over | missing => return over\n  return next', 6, "http.owing"),
 ("an answer in pieces without an end", 'tsu part f (conn : http.owing, answer : http.Answer) -> over\n  http.replyStream seconds=5\n    | ok | over => return over', 6, "http.sending"),
 ("a forgotten outcome", "tsu part f (conn : connection) -> done\n  receive most=5\n    | got => close it=conn\n  return done", 6, "eof, again, err"),
 ("an exit that is not there", "tsu part f -> done\n  return don", 6, "no `don` to return"),
 ("an operation that is not there", 'tsu part f -> done\n  prin text="x"\n  return done', 6, "no operation, function or part 'prin'"),
 ("something new before the rest", 'tsu part f (conn : connection) -> done\n  send data="a"\n    | done | err => close it=conn; return done\n    | part => send data="b"\n        | done | part | err => close it=conn; return done', 8, "'conn' is unsent"),
 ("a type that is not there", "tsu function f (n : nut) -> ok := ok", 5, "no type 'nut'"),
 ("something open in a function", "tsu function f (c : connection) -> ok := ok", 5, "can only use values"),
 ("a result of another type", 'tsu function f -> ok (n : nat) := ok "x"', 5, "mismatch"),
 ("a cell that is not named", "tsu cell n : nat := 0\ntsu function f -> ok (m : nat) := ok n", 6, "n"),
 ("two of the same name", "tsu cell n : nat := 0\ntsu function n -> ok := ok", 6, "two things have the name 'n'"),
 ("never reached", 'tsu part f -> done\n  return done\n  print text="x"\n  return done', 7, "never reached"),
 ("break outside", "tsu part f -> done\n  break", 6, "outside of `repeat`"),
 ("no end", 'tsu part f -> done\n  print text="x"', 6, "nothing says what comes after"),
 ("sorry", "tsu function f -> ok := sorry", 5, "`sorry`"),
 ("sorry behind a definition", "def a : Nat := sorry\ntsu function f -> ok (n : nat) := ok a", 6, "`sorry`"),
 ("an axiom", "axiom no : False\ntsu function f -> ok := no.elim", 6, "`no` is an `axiom`"),
 ("implemented_by", "unsafe def b : Nat := 3\n@[implemented_by b] def a : Nat := 2\ntsu function f -> ok (n : nat) := ok a", 7, "implemented_by"),
 ("extern", '@[extern "puts"] opaque a (n : Nat) : Nat\ntsu function f -> ok (n : nat) := ok (a 1)', 6, "`a` is `extern`"),
 ("in a cell too", "axiom n : Nat\ntsu cell c : nat := n", 6, "axiom"),
 ("native_decide", "theorem t : 2 + 2 = 4 := by native_decide\ntsu function f -> ok (n : nat) := have := t; ok 1", 6, "native_decide"),
 ("a print inside", 'tsu function f -> ok := dbgTrace "x" fun _ => ok', 5, "dbgTrace"),
 ("something else in the place of what Lean makes", "inductive R | a | b deriving DecidableEq\ndef e : R → Nat := fun _ => 7\nattribute [implemented_by e] R.ctorIdx\ntsu function f (n : nat) -> ok (m : nat) := ok (if (if n = 0 then R.a else R.b) = R.a then 1 else 2)", 8, "implemented_by"),
 ("a lie about what Lean makes", "set_option genCtorIdx false in\ninductive R | a | b\nunsafe def R.ctorIdx._impl : R → Nat := fun x => getObjTagNat x\n@[implemented_by R.ctorIdx._impl] def R.ctorIdx : R → Nat := fun x => R.casesOn x 1 0\ntsu function f -> ok (m : nat) := ok (R.ctorIdx .a)", 9, "implemented_by"),
 ("a lie that does not look", "set_option genCtorIdx false in\ninductive R | a | b\nunsafe def R.ctorIdx._impl : R → Nat := fun x => getObjTagNat x\n@[implemented_by R.ctorIdx._impl] def R.ctorIdx : R → Nat := fun _ => 0\ntsu function f -> ok (m : nat) := ok (R.ctorIdx .b)", 9, "implemented_by"),
 ("a lie about which one", "inductive R | a | b\nunsafe def e : R → Nat := fun _ => getObjTagNat R.b\nattribute [implemented_by e] R.ctorIdx\ntsu function f -> ok (m : nat) := ok (R.ctorIdx .a)", 8, "implemented_by"),
 ("csimp without a proof", "def a (n : Nat) : Nat := n\ndef b (_ : Nat) : Nat := 7\n@[csimp] theorem ab : @a = @b := sorry\ntsu function f (n : nat) -> ok (m : nat) := ok (a n)", 8, "`sorry`"),
 ("initialize", 'initialize IO.println "early"\ntsu main\n  exit status=0', 6, "has an `initialize`"),
 ("init", '@[init] def early : IO Unit := IO.println "early"\ntsu main\n  exit status=0', 6, "has an `initialize`"),
 ("initialize after main", 'tsu main\n  exit status=0\ninitialize IO.println "early"', 7, "before `tsu main`"),
 ("a macro that makes a wrong part", """set_option hygiene false in
macro "wrong " x:ident : command => `(tsu part $x (conn : connection) -> done
  print text="a"
  close it=conn
  close it=conn
  return done)

wrong a""", 12, "there is no 'conn'"),
 ("a library twice with one name", "tsu use counts as a\ntsu use counts as a", 6, "already"),
 ("a program that nobody asks how it ended", 'tsu part f (program : place, arguments : texts) -> done\n  start\n    | missing | err => return done\n  close it=toChild\n  close it=fromChild\n  return done', 9, "leaves 'child' (child) open"),
 ("it cannot be closed", 'tsu part f (program : place, arguments : texts) -> done\n  start\n    | missing | err => return done\n  close it=toChild\n  close it=fromChild\n  close it=child\n  return done', 10, "child"),
 ("its input is left open", 'tsu part f (program : place, arguments : texts) -> done\n  start\n    | missing | err => return done\n  close it=fromChild\n  return done', 8, "leaves 'toChild' (output) open"),
 ("a raw terminal cannot be closed", 'tsu part f (screen : screen) -> done\n  close it=screen\n  return done', 6, "screen"),
 ("nor forgotten", 'tsu part f (terminal : terminal) -> done\n  rawOn\n    | err => close it=terminal; return done\n  return done', 6, "leaves 'screen' (screen) open"),
 ("a part that spawns leaves something open", 'tsu part a -> never\n  finish\ntsu main\n  openUdp\n    | err => exit status=1\n  a.spawn\n  finish', 11, "udp"),
 ("a place out of nothing", 'tsu part f (arguments : texts) -> done\n  start program="/bin/true"\n    | missing | err => return done\n  return done', 6, "`placeOf` makes one"),
 ("a file outside", 'tsu part f -> done\n  openFile path="/etc/passwd"\n    | missing | err => return done\n  close it=file\n  return done', 6, "For other places there is `placeOf`"),
 ("a hidden file", 'tsu part f -> done\n  removeFile path=".profile"\n    | ok | missing | err => return done', 6, "For other places there is `placeOf`"),
 ("without the right", 'tsu main\n  placeOf text="/etc"\n    | bad => exit status=1\n  exit status=0', 6, "there is no 'outside'"),
 ("a program without the right", 'tsu main\n  findProgram name="sort"\n    | missing => exit status=1\n  exit status=0', 6, "there is no 'outside'"),
 ("TLS without its library", 'tsu part f (data : bytes) -> done\n  trustIn\n    | ok | bad => return done', 6, "public import Tsunagi.Tls"),
 ("a page over a connection that nobody has checked", 'tsu part f (conn : securing, data : bytes) -> done\n  send\n    | done | part | err => close it=conn; return done', 6, "needs conn"),
 ("the request in the clear", 'tsu part f (conn : secure, data : bytes) -> done\n  net.sendAll seconds=1\n    | done | failed => close it=conn; return done', 6, "'conn' is secure"),
 ("a secure connection out of a plain one", 'tsu part f (conn : connection) -> ok (conn : secure)\n  return ok', 5, "secure"),
 ("a client that has shown nothing, as if we knew who it is", 'tsu part f (conn : connection, identity : identity) -> ok (conn : secure) | no\n  tlsServer.agree seconds=1\n    | ok => return ok\n    | failed => return no', 6, "is served"),
 ("an answer in the clear", 'tsu part f (conn : https.owing) -> done\n  http.answer status=200 body="x"\n  return done', 6, "https.owing"),
 ("an instead that does not fit", 'tsu use http as x with net as tls, connection as secure', 5, "it does not fit"),
 ("an instead that is not there", 'tsu use http as x with net as nett', 5, "no library 'nett'"),
 ("nobody asks whether it was cut off", 'tsu part f (conn : secure) -> done\n  receive most=9\n    | got | eof | again => close it=conn; return done\n    | err => close it=conn; return done', 6, "missing outcome 'cut'"),
 ("the right from a part that has none", 'tsu part f (outside : outside) -> done\n  return done\ntsu main\n  f\n  exit status=0', 8, "there is no 'outside'"),
 ("the right cannot be written", 'tsu function f -> ok (o : outside) := ok ⟨⟩', 5, "private"),
 ("nor a place", 'tsu function f -> ok (p : place) := ok ⟨"/etc".toUTF8, by decide⟩', 5, "private"),
 ("the right of main", 'tsu function f -> ok (o : outside) := ok Outside.given', 5, "out of nothing"),
    ("the right of main from its start", 'tsu function f -> ok (o : outside) := ok (Tsunagi.Core.mainEnv (T := []) true).1', 5, "out of nothing"),
 ("the right behind a definition", 'def a : Outside := .given\ntsu function f -> ok (o : outside) := ok a', 6, "out of nothing"),
 ("a place from another one", 'tsu function f (p : place) -> ok (p : place) := ok { p with bytes := "/etc".toUTF8, good := by decide }', 5, "private"),
 ("main wants something else", 'tsu main (x : nat)\n  exit status=0', 5, "only ask for"),
 ("two meanings", 'tsu part f (text : text, data : bytes) -> done\n  write\n    | ok | err => return done', 6, "can take [text] or [data], and both are there"),
 ("an argument twice", 'tsu part f -> done\n  print text="a" text="b"\n  return done', 6, "`text` is there twice"),
 ("a library that is not there", "tsu use count as a", 5, "no library"),
]
SAYS = [
 ("what there is", "tsu part f (path : path) -> done\n  openFile\n    | missing | err => return done\n  ?\n  close it=file\n  return done", 8, "file: file, path: path"),
 ("where a spawned part goes on", 'tsu part a (n : nat) -> never\n  finish\ntsu help a.spawn', 7, "a.spawn (n: nat) -> ok. It goes on in whichever thread has time"),
 ("why one stays", 'tsu part a (n : nat) -> never\n  exit status=n\ntsu part b -> ok\n  a.spawn n=1\n  return ok\ntsu help b.spawn', 9, "b.spawn -> ok. It stays in the first thread, as it uses 'exit', which only the first thread can do"),
 ("help", "tsu help http.answerWith", 5, "http.answerWith (conn: http.owing, data: bytes, seconds: nat) -> done | failed"),
]
# One mistake is said once, and not again wherever what it is in is used. What is wrong besides is still said: with how many errors, and where.
ONCE = [
 ("a part with a mistake inside, used by others", 'tsu part g -> ok\n  nosuch\n  return ok\ntsu part h -> ok\n  g\n  return ok\ntsu part k -> ok\n  h\n  return ok\ntsu main\n  k\n  exit status=0', [6]),
 ("one that does not fit", 'tsu part g (path : path) -> ok\n  openFile\n    | missing | err => return ok\n  return ok\ntsu part h (path : path) -> ok\n  g\n  return ok\ntsu use counts as a\ntsu main\n  exit status=0', [6]),
 ("one whose type is wrong", 'tsu part g (n : nut) -> ok\n  return ok\ntsu part h -> ok\n  g n=1\n  return ok\ntsu main\n  h\n  exit status=0', [5]),
 ("a function whose type is wrong", 'tsu function g (n : nut) -> ok := ok\ntsu part h -> ok\n  g n=1\n  return ok\ntsu main\n  h\n  exit status=0', [5]),
 ("another mistake in what uses it", 'tsu part g -> ok (n : nat)\n  nosuch\n  return ok\ntsu part h -> ok\n  g\n    | no => return ok\n  return ok', [6, 10]),
 ("a library with a mistake, taken once more", 'namespace lib\ntsu part g -> ok\n  nosuch\n  return ok\nend lib\ntsu use lib as other\ntsu use lib as third with counts as counts\ntsu main\n  lib.g\n  other.g\n  third.g\n  exit status=0', [7]),
]
GOOD = [
 ("some outcomes on one line", 'tsu function g -> yes | no | other := yes\ntsu part f -> done\n  g\n    | no | other =>\n      print text="no"\n  return done'),
 ("futures", open(ROOT + "/tests/Futures.lean").read().split("open Tsunagi\n", 1)[1]),
 ("another thread", 'tsu threads 2\ntsu function f (n : nat) -> ok (n : nat) apart := ok (n + 1)\ntsu part g (n : nat) -> ok (n : nat) | no apart\n  f\n  socket\n    | err => return no\n  close it=socket\n  return ok\ntsu main\n  f n=1\n  g\n    | ok | no => finish'),
 ("spawned with what only the first thread has", 'tsu pool free of connection most 3\ntsu part a (conn : listener) -> done\n  tell key=1\n  close it=conn\n  return done\ntsu part b -> ok\n  free.take key=1\n    | ok => close it=it; return ok\n    | none => return ok\ntsu part f (conn : listener) -> ok\n  a.spawn\n  b.spawn\n  return ok'),
 ("a program", "tsu function f -> ok (text : text) := ok \"x\"\n/-- begins here -/\ntsu main\n  f\n  print\n  exit status=0"),
 ("partial functions and proofs", "partial def g (n : Nat) : Nat := if n < 5 then n else g (n / 2)\ntheorem t : 2 + 2 = 4 := by decide\ntsu function f (n : nat) -> ok (m : nat) := have := t; ok (g n)"),
 ("a proof about a function", "tsu cell a : nat := 0\ntsu function f (n : nat) -> ok (m : nat) | no writes a := if n = 0 then no a else ok n (a + 1)\ntheorem t (a : Nat) : (f.run 0 a).1 = .inr () := by simp [f.run]"),
 ("a place", 'tsu function f (outside : outside, p : place) -> ok (p : place) | no := match Place.of outside "/etc".toUTF8, p.child "x".toUTF8 with | some a, some _ => ok a | _, _ => no\ntsu main (outside : outside)\n  placeOf text="/etc/passwd"\n    | bad => exit status=1\n  openFile\n    | missing | err => exit status=1\n  close it=file\n  exit status=0'),
 ("any character in a text", 'tsu part f -> done\n  write text="\\x1b[H\\x00\\x7f\\r\\n日本"\n    | ok | err => return done'),
 ("outcomes on a deeper line", 'tsu part f (n : nat) -> done\n  atMost number=n most=2\n    | no => atMost number=n most=5\n        | no | yes => return done\n    | yes =>\n      print text="y"\n  return done'),
 ("comparing constructors", "inductive R (t : Type) : Nat → Type | a : R t 0 | b (x : t) (n : Nat) : R t n | c : R t 1\ntsu function f (n : nat) -> ok (m : nat) := ok (R.ctorIdx (if n = 0 then .b true 1 else .c : R Bool 1))"),
 ("a limit of steps", "tsu function f (n : nat) -> ok (m : nat) | no steps 100 := do\n  Work.spend n\n  if n = 0 then return no else return ok n\ntsu part g (n : nat) -> done\n  f\n    | tooLong | no => return done\n  return done"),
 ("a Lean type of a library that another one replaces", """namespace one
structure Told where n : Nat
tsu function tell_ (n : nat) -> ok (told : Told) := ok ⟨n⟩
tsu part say (told : Told) -> done
  return done
end one
namespace two
tsu function tell_ (n : nat) -> ok (told : one.Told) := ok ⟨n + 1⟩
tsu part say (told : one.Told) -> done
  return done
end two
namespace user
tsu part pass (told : one.Told) -> ok (told : one.Told)
  one.say
  one.tell_ n=1
  return ok
end user
tsu use user as other with one as two
tsu part both -> ok (told : one.Told)
  one.tell_ n=1
  other.pass
  user.pass
  return ok"""),
 ("a macro that makes a part", """set_option hygiene false in
macro "twice " x:ident : command => `(tsu part $x -> done
  repeat
    after seconds=1
    isOver
      | yes => print text="a"; print text="a"; return done
      | no => sleepUntil; print text="b"; continue)
twice a
twice b
tsu part c -> done
  a
  b
  return done"""),
 ("a counter from another thread", 'tsu counter orders "orders"\ntsu part f -> done apart\n  orders\n  return done'),
 ("a duty, and one of a copy", D + "tsu use lib as other\ntsu main\n  lib.take n=1\n  other.take n=2 it=second\n  lib.answer\n  other.answer it=second\n  finish"),
 ("a library with two states", "tsu use counts as a\ntsu use counts as b\ntsu main\n  a.load name=\".a\"\n    | failed => exit status=1\n  b.load name=\".b\"\n    | failed => exit status=1\n  exit status=0"),
]
env = {**os.environ, "PATH": f"{ROOT}/.toolchain/lean-{open(ROOT + "/lean-toolchain").read().split(":v")[1].strip()}-linux/bin:" + os.environ["PATH"], "LEAN_NUM_THREADS": "1"}
with tempfile.TemporaryDirectory() as d:
    def lean(k, text):
        open(f"{d}/t{k}.lean", "w").write(text)
        return subprocess.run(["nice", "-n", "19", "lake", "env", "lean", f"{d}/t{k}.lean"], cwd=ROOT + "/programs", env=env, capture_output=True, text=True)
    def one(k, name, text, line, words):
        r = lean(k, text); errors = re.findall(r"lean:(\d+):\d+: error(?:\([^)]*\))?: ((?:.|\n)*?)(?=\n\S*lean:\d+:|\Z)", r.stdout)
        if name in [s[0] for s in ONCE]: return r.returncode != 0 and [int(n) for n, _ in errors] == words, name, r.stdout + r.stderr
        if name in [s[0] for s in SAYS]: return r.returncode == 0 and words in r.stdout, name, r.stdout
        if line is None: return r.returncode == 0 and not r.stdout, name, r.stdout
        return r.returncode != 0 and any(int(n) == line and words in m for n, m in errors), name, r.stdout + r.stderr
    cases = [(n, (CONFIG if re.search("tsu config|Secret|Port", t) else JSON if "tsu json " in t else SCHEDULE if re.search("tsu schedule|plan!", t) else LOG if "tsu log " in t else METRICS if re.search("tsu (counter|gauge|histogram) ", t) else RABBIT if "rmq." in t else REDIS if "redis." in t else GRPC if "grpc." in t else TLS if re.search("https|tlsServer|as tls", t) else HEAD) + t, l, w) for n, t, l, w in BAD + SAYS + [(n, t, 0, l) for n, t, l in ONCE]] + [(n, (METRICS if "tsu counter " in t else HEAD) + t, None, "") for n, t in GOOD]
    cases.append(("behind `private`", HEAD.replace("import Shared.Counts\n", "import Shared.Counts\nimport all Tsunagi.Check.Ctx\n", 1) + "tsu function f -> ok (o : outside) := ok ⟨⟩", 6, "out of nothing"))
    cases.append(("without `module`", "import Tsunagi\nopen Tsunagi\ntsu function f -> ok := ok" + MAIN, 4, "write `module`"))
    with concurrent.futures.ThreadPoolExecutor(3) as pool: results = list(pool.map(lambda c: one(c[0], *c[1]), enumerate(cases)))
for good, name, out in results: failed += not good; print("ok  " if good else "FAIL", name, "" if good else "\n" + out[:700])
# over two files
with tempfile.TemporaryDirectory() as d:
    def put(name, text): open(f"{d}/{name}", "w").write(text)
    TWO = {"Good": ("ok (viaGood 3).val", None), "Bad": ("ok viaBad", "it uses `sorry`"), "Hidden": ("ok hidden", None), "Derived": ("ok (reprStr (Told.mk 1 .b)).length", None),
           # What a file does not show is looked at all the same.
           "HiddenSorry": ("ok hiddenSorry", "it uses `sorry`"), "HiddenRuns": ("ok hiddenRuns", "`other` is `implemented_by` something else"), "HiddenUnsafe": ("ok hiddenUnsafe", "`trick` is `implemented_by` something else"), "HiddenSwap": ("ok within", "it uses `sorry`"), "HiddenPlace": ("ok (if (hiddenPlace .empty).isSome then 1 else 2)", "out of nothing"), "Kinds": ("ok (if kindOf 3 = .c then 1 else 2)", None)}
    put("lakefile.toml", f'name = "two"\n[[require]]\nname = "programs"\npath = "{ROOT}/programs"\n' + "".join(f'[[lean_lib]]\nname = "{n}"\n' for n in ["A", "Early", "Swaps", "Within", "Main", *TWO]))
    put("lean-toolchain", open(ROOT + "/lean-toolchain").read())
    put("A.lean", """module
public import Tsunagi
import all Tsunagi.Check.Ctx
@[expose] public section
theorem bad : 1 = 2 := sorry
theorem good (n : Nat) : n < n + 1 := by omega
def viaBad : Nat := if h : 1 = 2 then 1 else absurd bad h
def viaGood (n : Nat) : Fin (n + 1) := ⟨n, good n⟩
@[no_expose] def hidden : Nat := 5
inductive Kind | a | b | c deriving DecidableEq, Repr
structure Told where (n : Nat) (kind : Kind) deriving Repr
private theorem no : 1 = 2 := sorry
@[no_expose] def hiddenSorry : Nat := if h : 1 = 2 then 1 else absurd no h
private def seven : Nat := 7
@[implemented_by seven] private def other : Nat := 3
private def between : Nat := other
@[no_expose] def hiddenRuns : Nat := between
private unsafe def reads : Nat := unsafeCast 3
@[implemented_by reads] private opaque trick : Nat
@[no_expose] def hiddenUnsafe : Nat := trick
@[no_expose] def hiddenPlace (b : ByteArray) : Option Tsunagi.Place := if h : Tsunagi.Core.isPlace b = true then some ⟨b, h⟩ else none
def kindOf (n : Nat) : Kind := if n = 3 then .c else .a
""")
    # A file that `Within` takes for itself, so who takes `Within` does not see it. Lean runs `second` in place of `first` there.
    put("Swaps.lean", "module\n@[expose] public section\ndef first (n : Nat) : Nat := n\ndef second (_ : Nat) : Nat := 7\n@[csimp] theorem swap : @first = @second := sorry\n")
    put("Within.lean", "module\nimport Swaps\npublic section\ndef within : Nat := first 1\n")
    put("Early.lean", 'module\npublic import Tsunagi\ninitialize IO.println "early"\n')
    put("Main.lean", HEAD.replace("Counts\n", "Counts\npublic import Early\n", 1) + "tsu main\n  exit status=0\n"); TWO["Main"] = ("", "the file Early has an `initialize`")
    for n, (body, _) in TWO.items():
        if body: put(n + ".lean", HEAD.replace("Counts\n", "Counts\npublic import A\npublic import Within\n", 1) + f"tsu function f -> ok (n : nat) := {body}\n")
    for n, (_, words) in TWO.items():
        r = subprocess.run(["nice", "-n", "19", "lake", "build", n], cwd=d, env=env, capture_output=True, text=True); out = r.stdout + r.stderr
        good = r.returncode == 0 if words is None else r.returncode != 0 and words in out
        failed += not good; print("ok  " if good else "FAIL", "two files:", n, "" if good else "\n" + out[:700])
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)
