import Emit
import OwnStd
import Straight
import Tsunagi.Syntax
open Lean Tsunagi Core
/-! Writes the steps of a `tsu` program as C: one function with a label for each node, and one struct for a task. Parts cannot call themselves, so each has one place for what it holds. What is alive at each node is known here, and only that is kept while a task waits. -/
namespace Own
instance : Inhabited Ty := ⟨.val .nat⟩
instance : Inhabited Sig := ⟨⟨[], []⟩⟩

structure Node where
  part : Nat
  i : Nat
  n : RawNode
  sig : Sig
  Γ : Ctx
  deriving Inhabited
inductive Goal | node (i : Nat) | exit (o : String) deriving BEq, Inhabited
structure Body where
  b : RawBody
  nodes : Array Node
  entry : Goal
  /-- What is still needed at each node. -/
  live : Array (List String) := #[]
  /-- Where a way leads back to. -/
  back : Array Bool := #[]
  deriving Inhabited
structure FnOf where
  lean : Name
  reads : List Nat
  writes : List Nat
  manner : Manner
  sig : Sig

def goalOf (b : RawBody) (s : String) : Goal := if s.startsWith "exit." then .exit (s.drop 5).toString else .node (b.nodes.findIdx (·.name == s))
def Node.named (n : Node) (x : String) : String := match n.n.args.lookup x with | some (.var y) => y | _ => x
def Node.uses (n : Node) : List String := n.sig.needs.filterMap fun (x, _) => match n.n.args.lookup x with | some (.var y) => some y | none => some x | _ => none
def Node.gives (n : Node) (o : String) : Ctx := ((n.sig.outs.lookup o).getD []).rename n.named
def Node.goal (b : RawBody) (n : Node) (o : String) : Goal := goalOf b ((n.n.next.lookup o).getD "?")
def Body.needs (b : Body) (live : Array (List String)) : Goal → List String | .node i => live.getD i [] | .exit o => ((b.b.outs.lookup o).getD []).map (·.1)
/-- What is needed after this node, besides what it gives. -/
def Body.after (b : Body) (live : Array (List String)) (n : Node) : List String :=
  (n.sig.outs.flatMap fun (o, _) => let new := (n.gives o).map (·.1); (b.needs live (n.goal b.b o)).filter (!new.contains ·)).eraseDups
def Body.flow (b : Body) : Body := Id.run do
  let mut live : Array (List String) := b.nodes.map fun _ => []
  let mut more := true
  while more do
    more := false
    for n in b.nodes.reverse do
      let new := (n.uses ++ b.after live n).eraseDups
      if new.length != live[n.i]!.length then live := live.set! n.i new; more := true
  -- 0: not seen, 1: on the way, 2: done
  let mut back : Array Bool := b.nodes.map fun _ => false
  let mut seen : Array Nat := b.nodes.map fun _ => 0
  let mut todo : List (Goal × Bool) := [(b.entry, false)]
  while !todo.isEmpty do
    let (g, done) := todo.head!; todo := todo.tail!
    let .node i := g | continue
    if done then seen := seen.set! i 2; continue
    if seen[i]! == 1 then back := back.set! i true; continue
    if seen[i]! == 2 then continue
    seen := seen.set! i 1
    let n := b.nodes[i]!
    todo := n.sig.outs.map (fun (o, _) => (n.goal b.b o, false)) ++ (g, true) :: todo
  return { b with live, back }

structure World where
  bodies : Array Body
  fns : List (String × FnOf)
  cells : List (String × String)
  strings : Array String
  /-- What copies cell number `j` of a function on its way in. -/
  into : Name → Nat → String
  /-- Whether arrays change in their place in this cell. -/
  inPlace : Nat → Bool
  /-- The operations that are made from what `perform` says. -/
  straight : List (String × Name) := []
  queues : List RawQueue := []
  /-- Which cells are used together, so that one lock is enough for each function. -/
  groups : Array Nat := #[]
  slots : List (Nat × String × Bool) := []
  out : String := ""
  /-- Who calls a part: the part and the node. The number is what the task remembers. -/
  calls : Array (Nat × Nat × Nat) := #[]
  pcs : Nat := 0
  resumes : String := ""
abbrev M := StateT World (Except String)
def w (s : String) : M Unit := modify fun t => { t with out := t.out ++ s }
def isH : Ty → Bool | .res _ => true | _ => false
def slot (p : Nat) (x : String) (t : Ty) : M String := do
  let k := (p, x, isH t)
  modify fun w => if w.slots.contains k then w else { w with slots := k :: w.slots }
  return s!"t->{if isH t then "h" else "v"}{p}_{x}"
def textOf (s : String) : M String := do let k := (← get).strings.size; modify fun t => { t with strings := t.strings.push s }; return s!"((V)&s{k})"
def part? (x : String) : M (Option Nat) := return (← get).bodies.findIdx? (·.b.name == x)
def label : Goal → Nat → String | .node i, p => s!"n{p}_{i}" | .exit o, p => s!"x{p}_{o}"

/-- Goes on with outcome `o`. `vals`: what it gives, and the rest is what the node has got itself. -/
def go (n : Node) (o : String) (vals : List (String × String) := []) : M Unit := do
  let b := (← get).bodies[n.part]!
  let g := n.goal b.b o; let live := b.needs b.live g
  let some Δ := n.sig.outs.lookup o | throw s!"{n.n.op} has no {o}"
  for (x, t) in Δ do
    let y := n.named x
    if live.contains y || isH t then w s!"{← slot n.part y t} = {(vals.lookup x).getD s!"a_{x}"}; "
  match g with
  | .node i => if b.back[i]! then w s!"goto b{n.part}_{i};\n" else w s!"goto {label g n.part};\n"
  | _ => w s!"goto {label g n.part};\n"

def load (n : Node) : M Unit := do
  for (x, t) in n.sig.needs do
    let e ← match n.n.args.lookup x with
      | some (.nat k) => pure (Write.natLit k)
      | some (.text s) => textOf s
      | some (.var y) => slot n.part y t
      | none => slot n.part x t
    w s!"a_{x} = {e}; "
/-- What the task owns while it waits at this node. -/
def keep (p : Nat) (names : List String) (Γ : Ctx) : M Unit := do
  for x in names do if let some t := Γ.lookup x then
    if isH t then w s!"holdH(t, &{← slot p x t}); " else w s!"hold(t, &{← slot p x t}); "
  w s!"keep{p}(t); letGo(t); "
def pc (l : String) : M Nat := do let k := (← get).pcs + 1; modify fun t => { t with pcs := k, resumes := t.resumes ++ s!"case {k}: goto {l};\n" }; return k

/-- The value `x` is one of the results of a function: which, and what is in it. -/
partial def results (n : Node) (outs : List String) (x : String) (cells : String := "") : M Unit := do
  match outs with
  | [] => w "__builtin_unreachable();\n"
  | [o] => one o x
  | o :: rest => w s!"if (TAG({x}) == 0) \{ "; one o s!"FIELD({x}, 0)"; w "}\n"; w s!"\{ V {x}_ = FIELD({x}, 0); "; results n rest s!"{x}_" cells; w "}\n"
where one (o : String) (x : String) : M Unit := do
  let mut e := x; let mut vals := []
  for (y, _) in ((n.sig.outs.lookup o).getD []).filter fun (y, t) => !isH t || y != "conn" do vals := (y, s!"FIELD({e}, 0)") :: vals; e := s!"FIELD({e}, 1)"
  go n o vals

def bits (l : List Nat) : Nat := (l.map fun i => 2 ^ (i % 64)).foldl (· ||| ·) 0
def setCells (f : FnOf) (from_ : String) : M Unit := do
  if f.writes.isEmpty then return
  let mut e := from_
  for (c, j) in f.writes.zipIdx do w s!"changed |= setCell({c}, {(← get).into f.lean j}(FIELD({e}, 0))); "; e := s!"FIELD({e}, 1)"
  w "if (changed) news(changed); "
/-- Cells are looked at and changed while nobody else can. -/
def FnOf.held (f : FnOf) (s : String) : String := if f.reads.isEmpty && f.writes.isEmpty then "" else s
/-- Cells that some function uses together get the same number. So a function needs one lock, and nobody can wait for another in a circle. -/
def groupsOf (cells : Nat) (fns : List FnOf) : Array Nat := Id.run do
  let mut g := (List.range cells).toArray
  for f in fns do if let c :: l := f.reads ++ f.writes then
    for d in l do
      let (a, b) := (g[c]!, g[d]!); let (a, b) := (min a b, max a b)
      g := g.map fun x => if x == b then a else x
  return g
def callFn (f : FnOf) (needs : List String) : String :=
  let l := needs.map (s!"a_{·}") ++ (f.reads ++ f.writes).map (s!"C[{·}].v")
  if l.isEmpty then s!"{Write.fnName f.lean}()" else s!"w{Write.fnName f.lean}((V[])\{{", ".intercalate l}})"

def err : List (String × String) := [("why", "f_Own_reason(e)")]
/-- An operation as `perform` has it: what it gives is a number for the outcome, and the values in a row. -/
def straightOp (n : Node) (f : Name) : M Unit := do
  let args := n.sig.needs.map fun (x, t) => if isH t then s!"handle(&a_{x})" else s!"a_{x}"
  w s!"\{ V d = FIELD({Write.fnName f}({", ".intercalate (args ++ ["E"])}), 0), r = FIELD(d, 1); (void)r; switch (U(FIELD(d, 0))) \{ "
  for ((o, Δ), k) in n.sig.outs.zipIdx do
    w (if k + 1 == n.sig.outs.length then "default: " else s!"case {k}: ")
    go n o (Δ.zipIdx.map fun ((x, t), j) => let v := (List.range j).foldl (fun e _ => s!"FIELD({e}, 1)") "r"; (x, if isH t then s!"handleOf(FIELD({v}, 0))" else s!"FIELD({v}, 0)"))
  w "} }\n"
def op (n : Node) : M Unit := do
  let name := n.n.op
  let st ← get
  if let some f := st.straight.lookup name then return ← straightOp n f
  let has (x : String) := n.sig.needs.any (·.1 == x)
  let kind (x : String) := n.sig.needs.lookup x
  let calls (c : String) := do w s!"if ({c}) \{ int e = errno; (void)e; "; go n "err" err; w "} "
  let waitFd (want : Nat) := do
    w s!"if (!readyNow(a_conn.fd, {want})) \{ int e = watch(a_conn.fd); if (e && e != EPERM) \{ "; go n "err" err; w "}\n if (!e) { "
    keep n.part st.bodies[n.part]!.live[n.i]! n.Γ
    let k ← pc s!"r{n.part}_{n.i}"
    w s!"park(t, {k}, SAT(f_Own_msOf(a_deadline))); parkFd(t, a_conn.fd, {want}); return;\n r{n.part}_{n.i}: "; load n; w "if (why == LATE) { why = READY; "; go n "timeout"; w "} } }\n"; go n "ready"
  -- A part.
  if let some p ← part? name then
    let b := st.bodies[p]!
    for (x, t) in b.b.needs do w s!"{← slot p x t} = a_{x}; "
    modify fun t => { t with calls := t.calls.push (p, n.part, n.i) }
    w s!"t->ret{p} = {st.calls.size + 1}; goto {label b.entry p};\n"; return
  if name.endsWith ".spawn" then if let some p ← part? (name.dropEnd 6).toString then
    let b := st.bodies[p]!
    let e ← match b.entry with | .node e => pure e | _ => throw "a part without nodes"
    w "{ Task *o = t; Task *t = fresh(); (void)o; "
    for (x, t) in b.b.needs do w s!"{← slot p x t} = a_{x}; {if isH t then "holdH" else "hold"}(t, &{← slot p x t}); "
    w s!"letGo(t); t->pc = {← pc (label (.node e) p)}; t->ret{p} = 0; started(t); }\n"; go n "ok"; return
  -- A function of the program.
  let (fname, reads) := if name.endsWith ".orRead" then ((name.dropEnd 7).toString, true) else (name, false)
  if let some f := st.fns.lookup fname then
    let fneeds := f.sig.needs.map (·.1)
    let outs := f.sig.outs.map (·.1)
    let g := ((f.reads ++ f.writes).head?.bind (st.groups[·]?)).getD 0
    w ("{ uint64_t changed = 0; (void)changed; " ++ f.held s!"LOCK({g}); ")
    let out := if (f.reads ++ f.writes).any st.inPlace then "apart" else ""
    match f.manner with
    | .plain => w s!"V r = {callFn f fneeds}; "; setCells f "FIELD(FIELD(r, 1), 0)"; w s!"settle(); V x = {out}(FIELD(r, 0)); {f.held s!"UNLOCK({g}); "}"; results n outs "x"
    | .within _ => w s!"V r = {callFn f fneeds}; "; setCells f "FIELD(FIELD(r, 1), 0)"; w s!"settle(); V y = {out}(FIELD(r, 0)); {f.held s!"UNLOCK({g}); "}if"; w " (TAG(y)) { "; go n "tooLong"; w "} V x = FIELD(y, 0); "; results n (outs.filter (· != "tooLong")) "x"
    | .waits by_ =>
      let fneeds := fneeds.filter (· != "deadline")
      w s!"V r = {callFn f fneeds}; V y = FIELD(r, 0); if (TAG(y)) \{ "; setCells f "FIELD(FIELD(r, 1), 0)"; w s!"settle(); V x = {out}(FIELD(y, 0)); UNLOCK({g}); "; results n (outs.filter (· != "late")) "x"; w s!"}\nuint64_t seen = SEEN({bits (f.reads ++ f.writes)}ull); (void)seen; UNLOCK({g}); "
      if reads then w "if (readyNow(a_conn.fd, 1)) { "; go n "ready"; w "} "
      if by_ then w "if (why == LATE || SAT(f_Own_msOf(a_deadline)) <= lastNow) { why = READY; "; go n "late"; w "}\n"
      if reads then w "{ int e = watch(a_conn.fd); if (e && e != EPERM) { "; go n "err" err; w "} if (e) { "; go n "ready"; w "} }\n"
      keep n.part st.bodies[n.part]!.live[n.i]! n.Γ
      let k ← pc (label (.node n.i) n.part)
      w s!"park(t, {k}, {if by_ then "SAT(f_Own_msOf(a_deadline))" else "NEVER"}); parkCells(t, {bits (f.reads ++ f.writes)}ull, seen); "; if reads then w "parkFd(t, a_conn.fd, 1); "
      w "return; "
    w "}\n"; return
  -- Inboxes. What is sent is a value, `data`, or something open, `it`.
  for (q, i) in st.queues.zipIdx do
    let (x, thing) := match q.of with | .val _ => ("data", false) | _ => ("it", true)
    let receive (by_ : Bool) := do
      w s!"\{ V v = E; H h; (void)h; if (takeLetter(t, a_inbox.fd, &v, {if thing then "&h" else "0"})) \{ "; go n "got" [(x, if thing then "h" else "v")]; w "} }\n"
      if by_ then w "if (why == LATE || SAT(f_Own_msOf(a_deadline)) <= lastNow) { why = READY; "; go n "late"; w "}\n"
      keep n.part st.bodies[n.part]!.live[n.i]! n.Γ
      let k ← pc (label (.node n.i) n.part)
      w s!"park(t, {k}, {if by_ then "SAT(f_Own_msOf(a_deadline))" else "NEVER"}); parkBox(t, a_inbox.fd); return;\n"
    if name == q.name ++ ".open" then
      w s!"\{ H b = \{ openBox({i}, {q.most}), 0, E, E }; V to = ctor(0, 2, 0, (V[])\{N({i}), N(TO(b.fd))}); "; go n "ok" [("inbox", "b"), ("to", "to")]; w "}\n"; return
    if name == q.name ++ ".close" then w "closeBox(a_inbox.fd); "; go n "ok"; return
    if name == q.name ++ ".send" then
      w s!"switch (sendLetter(a_to, {i}, {if thing then "E, &a_it" else "a_data, 0"})) \{ case 0: "; go n "ok"; w "case 1: "; go n "full"; w "default: "; go n "gone"; w "}\n"; return
    if name == q.name ++ ".receive" then receive false; return
    if name == q.name ++ ".receiveBy" then receive true; return
  -- States and duties: only the types change.
  if name.endsWith ".make" then
    let v := n.sig.needs.find? (·.1 != "it")
    match kind "it" with
    | some (.res _) => if let some (x, _) := v then w s!"a_it.val = a_{x}; "
                       go n "ok"
    | _ => go n "ok" [("it", match v with | some (x, _) => s!"a_{x}" | none => "E")]
    return
  if name.endsWith ".open" then
    match kind "it" with
    | some (.res _) => w "{ V u = a_it.val; (void)u; a_it.val = E; "; go n "ok" (((n.sig.outs.lookup "ok").getD []).filterMap fun (x, t) => if isH t then none else some (x, "u")); w "}\n"
    | _ => go n "ok" (((n.sig.outs.lookup "ok").getD []).map fun (x, _) => (x, "a_it"))
    return
  match name with
  | "socket" => w "{ H a_socket = { opened(socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0)), 0, E, E }; "; calls "a_socket.fd < 0"; go n "ok" [("socket", "a_socket")]; w "}\n"
  | "reuse" => w "{ int one = 1, size = 131072; "; calls "setsockopt(a_socket.fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) | setsockopt(a_socket.fd, SOL_SOCKET, SO_SNDBUF, &size, sizeof size)"; go n "ok"; w "}\n"
  | "bind" => w "if (SAT(a_port) >= 65536) { "; go n "err" [("why", "f_Own_impossible(N(0))")]; w "}\n{ struct sockaddr_in s = { .sin_family = AF_INET, .sin_port = htons((uint16_t)SAT(a_port)), .sin_addr.s_addr = htonl(INADDR_LOOPBACK) }; "; calls "bind(a_socket.fd, (void *)&s, sizeof s)"; go n "ok"; w "}\n"
  | "listen" => calls "fcntl(a_socket.fd, F_SETFL, O_NONBLOCK) || listen(a_socket.fd, SAT(a_queue) > 65535 ? 65535 : (int)SAT(a_queue))"; go n "ok"
  | "accept" => w "if (isDry(a_socket.fd)) { "; go n "again"; w "}\n{ H c = { opened(acceptOne(a_socket.fd)), 0, E, E }; if (c.fd < 0) { int e = errno; if (f_Own_acceptAgain(e)) { "; go n "again"; w "} "; go n "err" err; w "} "; go n "ok" [("conn", "c")]; w "}\n"
  | "receive" =>
    w "{ V d = E; int e = 0; switch (pull(a_conn.fd, a_most, &d, &e)) { case 0: "; go n "got" [("data", "d")]; w "case 1: "; go n "eof"; w "case 2: "; go n "again"; w "default: "; go n "err" err; w "} }\n"
  | "send" | "sendRest" =>
    w s!"\{ int e = 0; switch (push(&a_conn, {if name == "send" then "a_data, 0" else "a_conn.rest, a_conn.from"}, &e)) \{ case 0: "; go n "done"; w "case 1: "; go n "part"; w "default: "; go n "err" err; w "} }\n"
  | "waitRead" => waitFd 1
  | "waitWrite" => waitFd 2
  | "waitEither" => waitFd 3
  | "sleepUntil" =>
    w "{ uint64_t until = SAT(f_Own_msOf(a_deadline)); "; keep n.part st.bodies[n.part]!.live[n.i]! n.Γ; let k ← pc s!"r{n.part}_{n.i}"
    w s!"if (until <= lastNow) \{ t->pc = {k}; yield(t, LATE); } else park(t, {k}, until); return; }\n r{n.part}_{n.i}: why = READY; "; go n "ok"
  | "after" => go n "ok" [("deadline", "f_Own_time(p_Nat_add(N(now()), p_Nat_mul(N(1000), a_seconds)))")]
  | "afterMilliseconds" => go n "ok" [("deadline", "f_Own_time(p_Nat_add(N(now()), a_milliseconds))")]
  | "now" => go n "ok" [("began", "f_Own_time(N(now()))")]
  | "elapsed" => w "{ V o = N(now()); "; go n "ok" [(((n.sig.outs.lookup "ok").getD []).head!.1, "p_Nat_sub(o, f_Own_msOf(a_began))")]; w "}\n"
  | "isOver" => w "if (SAT(f_Own_msOf(a_deadline)) <= now()) { "; go n "yes"; w "} "; go n "no"
  | "clock" => go n "ok" [("seconds", "N(clockMs() / 1000)")]
  | "clockMilliseconds" => go n "ok" [("milliseconds", "N(clockMs())")]
  | "moment" => go n "ok" [("began", "f_Own_time(N(now()))"), ("milliseconds", "N(clockMs())")]
  | "noDelay" => w "{ int one = 1; "; calls "setsockopt(a_conn.fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one)"; go n "ok"; w "}\n"
  | "peerAddress" =>
    w "{ struct sockaddr_in6 s; socklen_t k = sizeof s; "; calls "getpeername(a_conn.fd, (void *)&s, &k)"
    w "V r; if (s.sin6_family == AF_INET) { struct sockaddr_in *q = (void *)&s; r = f_Own_four(ntohl(q->sin_addr.s_addr), ntohs(q->sin_port)); } else { uint64_t h[2]; memcpy(h, &s.sin6_addr, 16); r = f_Own_six(__builtin_bswap64(h[0]), __builtin_bswap64(h[1]), s.sin6_scope_id, ntohs(s.sin6_port)); } "
    go n "ok" [(((n.sig.outs.lookup "ok").getD []).getLast!.1, "r")]; w "}\n"
  | "endSending" => calls "shutdown(a_conn.fd, SHUT_WR)"; go n "ok"
  | "close" => w "shut(a_it.fd); "; go n "closed"
  | "join" => go n "ok" [("data", "p_String_append(a_first, a_second)")]
  | "size" => go n "ok" [("size", "N(B(a_data)->size)")]
  | "atMost" => w "if (p_Nat_decLe(a_number, a_most)) { "; go n "yes"; w "} "; go n "no"
  | "reasonText" => go n "ok" [("text", "f_Own_reasonText(a_why)")]
  | "print" => w "{ ssize_t k = write(2, B(a_text)->d, B(a_text)->size); (void)k; } "; go n "ok"
  | "finish" => w "goto over;\n"
  | "exit" => w "QUIT(SAT(a_status) > 255 ? 255 : (int)SAT(a_status));\n"
  | "arguments" => w "{ V l; if (wordsGiven(&l)) { "; go n "ok" [(((n.sig.outs.lookup "ok").getD []).head!.1, "l")]; w "} "; go n "err" [("why", "f_Own_reason(84)")]; w "}\n"
  | "loadFile" => w "{ V d = E; int e = load(a_name, &d); if (!e) { "; go n "ok" [("data", "d")]; w "} if (e == ENOENT) { "; go n "missing"; w "} "; go n "err" err; w "}\n"
  | "saveToDisk" => w "{ int e = saveToDisk(a_name, a_data); if (e) { "; go n "err" err; w "} "; go n "ok"; w "}\n"
  | "openData" => w "{ H h = { openData(a_name), 0, E, E }; "; calls "h.fd < 0"; go n "ok" [("data", "h")]; w "}\n"
  | "lock" => w "if (flock(a_data.fd, LOCK_EX | LOCK_NB)) { int e = errno; if (e == EAGAIN) { "; go n "taken"; w "} "; go n "err" err; w "} "; go n "ok"
  | "dataSize" => w "{ struct stat s; "; calls "fstat(a_data.fd, &s)"; go n "ok" [("size", "N(s.st_size)")]; w "}\n"
  | "writeAt" => w "{ int e = writeAt(a_data.fd, LOW(a_place), a_bytes); if (e) { "; go n "err" err; w "} "; go n "ok"; w "}\n"
  | "resize" => calls "ftruncate(a_data.fd, LOW(a_size))"; go n "ok"
  | "dataToDisk" => calls "fsync(a_data.fd)"; go n "ok"
  | "openSignals" => w "{ H h = { openSignals(), 0, E, E }; "; calls "h.fd < 0"; go n "ok" [("signals", "h")]; w "}\n"
  | "nextSignal" => w "{ int e = 0; switch (nextSignal(a_signals.fd, &e)) { case 0: "; go n "stop"; w "case 1: "; go n "reload"; w "case 2: "; go n "again"; w "case 3: "; go n "err" err; w "default: "; go n "err" [("why", "f_Own_impossible(N(0))")]; w "} }\n"
  | "bindTo" | "bindShared" => w s!"\{ H h = \{ bindTo(f_Own_ipSix(a_address), f_Own_ipHigh(a_address), f_Own_ipLow(a_address), f_Own_ipZone(a_address), f_Own_portOf(a_address), {if name == "bindShared" then 1 else 0}), 0, E, E }; "; calls "h.fd < 0"; go n "ok" [("socket", "h")]; w "}\n"
  | "usage" => w "{ struct rusage u; "; calls "getrusage(RUSAGE_SELF, &u)"; go n "ok" [("milliseconds", "N((u.ru_utime.tv_sec + u.ru_stime.tv_sec) * 1000 + (u.ru_utime.tv_usec + u.ru_stime.tv_usec) / 1000)"), ("memory", "N((uint64_t)u.ru_maxrss * 1024)")]; w "}\n"
  | "usageNow" => w "{ uint64_t used, asked, open_; int e = usageNow(&used, &asked, &open_); if (e) { "; go n "err" err; w "} "; go n "ok" [("memory", "N(used)"), ("asked", "N(asked)"), ("opened", "N(open_)")]; w "}\n"
  | _ => throw s!"there is no '{name}' yet{if has "x" then "" else ""}"

def bodyOf (b : Body) (p : Nat) : M Unit := do
  w s!"\n// {b.b.name}\n"
  for n in b.nodes do
    if b.back[n.i]! then
      w s!"b{p}_{n.i}: if (tired()) \{ "; keep p b.live[n.i]! n.Γ; w s!"t->pc = {← pc (label (.node n.i) p)}; yield(t, GO); return; }\n"
    w s!"{label (.node n.i) p}: \{ // {n.n.op}\n"
    for (x, t) in n.sig.needs do w s!"{if isH t then "H" else "V"} a_{x}; (void)a_{x}; "
    load n; op n; w "}\n"

def write' (bodies : Array Body) (fns : List (String × FnOf)) (cells : List (String × String)) : M String := do
  for (b, p) in bodies.zipIdx do bodyOf b p
  -- Back to who has called.
  let calls := (← get).calls
  for (b, p) in bodies.zipIdx do
    for (o, Δ) in b.b.outs do
      w s!"x{p}_{o}: switch (t->ret{p}) \{\n"
      for ((c, q, i), k) in calls.zipIdx do if c == p then
        w s!"case {k + 1}: \{ "
        let n := bodies[q]!.nodes[i]!
        let mut vals := []
        for (x, t) in Δ do vals := (x, ← slot p x t) :: vals
        go n o vals; w "}\n"
      w "default: goto over;\n}\n"
  let code := (← get).out; modify ({ · with out := "" })
  -- What the callers still need.
  for (_, p) in bodies.zipIdx do w s!"static void keep{p}(Task *t);\n"
  for (_, p) in bodies.zipIdx do
    w s!"static void keep{p}(Task *t) \{ switch (t->ret{p}) \{\n"
    for ((c, q, i), k) in calls.zipIdx do if c == p then
      let b := bodies[q]!; let n := b.nodes[i]!
      w s!"case {k + 1}: "
      for x in b.after b.live n do if let some t := n.Γ.lookup x then
        if isH t then w s!"holdH(t, &{← slot q x t}); " else w s!"hold(t, &{← slot q x t}); "
      w s!"keep{q}(t); break;\n"
    w "} }\n"
  let keeps := (← get).out; let s ← get
  let fields := String.join (s.slots.reverse.map fun (p, x, h) => if h then s!"  H h{p}_{x};\n" else s!"  V v{p}_{x};\n")
  let some m := bodies.findIdx? (·.b.name == "main") | throw "no main"
  let .node e := bodies[m]!.entry | throw "an empty main"
  return s!"\n/* The steps. */\ntypedef struct \{ int fd; uint32_t _; V rest, val; uint64_t from; } H0;\ntypedef struct Block Block; typedef struct Task Task;\ntypedef struct \{ int fd; uint64_t from; V rest, val; } H;
struct Task \{\n  Task *next, *before, *behind; Block *own; uint64_t deadline, mask; int pc, why, fd, box; uint8_t queued, listed;
#if THREADS > 1
  struct Seat *seat; Task *mail, *near, *far; uint64_t seen; int want, letter; uint8_t waiting, again, done, known;
#endif
{String.join (bodies.zipIdx.toList.map fun (_, p) => s!"  int ret{p};\n")}{fields}};\n#define NCELLS {cells.length}\n#include \"tasks.h\"
{String.join (cells.zipIdx.map fun (_, i) => "")}{keeps}
static void run(Task *t, int why) \{\n  switch (t->pc) \{\n  case 0: goto {label (.node e) m};\n{s.resumes}  default: __builtin_unreachable(); }
{code}
over: over(t);\n}
int main(int argc, char **argv) \{ given = argv + 1; ngiven = argc - 1; {String.join (s.groups.toList.zipIdx.map fun (g, i) => s!"groupOf[{i}] = {g}; ")}begin(); cellsBegin(); {String.join (cells.zipIdx.map fun ((_, l), i) => let f := Write.fnName (l.toName ++ `init); s!"\{ void *o = stay(); V v = ARITY_{f} ? pap(w{f}, ARITY_{f}, 0, (V[])\{0}) : w{f}(0); leave(o); C[{i}].v = bring(&C[{i}], {s.into .anonymous i}(v)); } ")}later0(fresh()); loop(); }\n"

def isFn : Name → Bool | .str _ "tsuFn" => true | _ => false
/-- Writes the file again, with the number of its line around each part of a function. Nothing else changes, so what the decision says of it holds for the program. -/
def marked (file into : System.FilePath) : CoreM Unit := do
  let text ← IO.FS.readFile file; let ctx := Parser.mkInputContext text file.toString
  let (header, st, _) ← Parser.parseHeader ctx
  let map := ctx.fileMap; let mut st := st; let mut at_ : Array (String.Pos.Raw × Bool × Nat) := #[]
  let pm : Parser.ParserModuleContext := { env := ← getEnv, options := {}, openDecls := [.simple `Tsunagi []] }
  repeat
    let (cmd, s, _) := Parser.parseCommand ctx pm st {}
    st := s
    if Parser.isTerminalCommand cmd then break
    if isFn cmd.getKind || (cmd.find? fun s => s.isOfKind ``Lean.Parser.Command.definition).isSome then
      let mut todo := [cmd]
      while !todo.isEmpty do
        let s := todo.head!; todo := todo.tail!
        let k := s.getKind
        if k == ``Lean.Parser.Term.do || k == ``Lean.Parser.Term.byTactic then continue
        todo := s.getArgs.toList ++ todo
        let mine := if isFn k || k == ``Lean.Parser.Term.matchAlt || k == ``Lean.Parser.Term.letIdDecl then [s.getArgs.back!]
          else if k == ``Lean.Parser.Term.let then [s.getArgs.back!]
          else if k == ``Lean.Parser.Command.declValSimple then [s[1]] else if k == ``termIfThenElse then [s[3], s[5]] else if k == ``termDepIfThenElse then [s[5], s[7]] else []
        for t in mine do if let (some a, some b) := (t.getPos?, t.getTailPos?) then
          let line := (map.toPosition a).line; at_ := (at_.push (a, true, line)).push (b, false, line)
  -- From the back, so that the places before stay right. Where two meet, what closes comes first.
  let order := at_.toList.zipIdx.mergeSort fun ((a, x, _), i) ((b, y, _), j) => if a != b then a.byteIdx > b.byteIdx else if x != y then x else if x then i ≥ j else i ≤ j
  let mut out := text
  for ((p, opens, n), _) in order do
    let ins := if opens then s!"(Tsunagi.atLine{n} (" else "))"
    out := String.Pos.Raw.extract out 0 p ++ ins ++ String.Pos.Raw.extract out p out.rawEndPos
  -- One function for each line, as Lean would leave out a number that nobody uses. They come after the last `import`.
  let defs := String.join ((at_.toList.map (·.2.2)).eraseDups.map fun n => s!"@[noinline] public def Tsunagi.atLine{n} \{α : Type _} (x : α) : α := x\n")
  let p := header.raw.getTailPos?.getD 0
  IO.FS.writeFile into (String.Pos.Raw.extract out 0 p ++ "\n" ++ defs ++ String.Pos.Raw.extract out p out.rawEndPos)
/-- `steps FILE`: writes the program. `steps FILE (tell := SOURCE)`: only says what is copied of cells and where, for a file that `marked` has written. -/
def steps (file : System.FilePath) (source : String := "") (tell : Bool := false) : CoreM Unit := do
  let l := reached (items.getState (← getEnv)).toList
  let say {α} (x : Except String α) : CoreM α := match x with | .ok a => pure a | .error e => throwError "{e}"
  let names ← say (namesOf l); let p ← say (progOf names l); let sigs0 ← say (fnSigs names l)
  let cells := l.filterMap fun | .cell n lean _ => some (n, lean) | _ => none
  let all := p.sigs ((standard (T := [])).map (fun (n, f) => (n, f.sig)) ++ sigs0)
  let fns := l.filterMap fun | .fn n lean _ _ r w m => some (n, { lean := lean.toName ++ `run, reads := r.map fun c => cells.findIdx (·.1 == c), writes := w.map fun c => cells.findIdx (·.1 == c), manner := m, sig := (sigs0.lookup n).getD ⟨[], []⟩ : FnOf }) | _ => none
  let bodies ← p.bodies.toArray.mapIdxM fun k b => do
    let found := b.infer all (showTy names)
    unless found.problems.isEmpty do throwError "{found.problems}"
    let nodes ← b.nodes.toArray.mapIdxM fun i n => do
      let Γ := found.ctxs.getD n.name []
      let some (_, s) := all.find? fun (x, s) => x == n.op && (s.apply (showTy names) n.args Γ).isOk | throwError "{b.name}: {n.op}?"
      return ({ part := k, i, n, sig := s, Γ } : Node)
    return ({ b, nodes, entry := goalOf b b.entry } : Body).flow
  if cells.length > 64 then throwError "more than 64 cells"
  let roots := fns.map (·.2.lean) ++ cells.map (fun (_, l) => l.toName ++ `init) ++ [``time, ``msOf, ``reason, ``impossible, ``reasonText, ``acceptAgain, ``four, ``six, ``ipSix, ``ipHigh, ``ipLow, ``ipZone, ``portOf]
  let straight : List (String × Name) := if (← IO.getEnv "STRAIGHT").isSome then [("send", ``sendStraight), ("sendRest", ``sendRestStraight), ("receive", ``recvStraight)] else []
  let straight := straight.filter fun (o, _) => bodies.any fun b => b.nodes.any (·.n.op == o)
  let roots := roots ++ straight.map (·.2)
  let worded := (fns.filter fun (_, f) => !(f.sig.needs.filter (·.1 != "deadline")).isEmpty || !f.reads.isEmpty || !f.writes.isEmpty).map (·.2.lean) ++ cells.map fun (_, l) => l.toName ++ `init
  let owners : Give.Cells := (fns.filter fun (_, f) => !f.writes.isEmpty).map fun (_, f) => let k := (f.sig.needs.filter (·.1 != "deadline")).length + f.reads.length; (f.lean, f.writes.zipIdx.map fun (c, j) => (k + j, c))
  -- Those that a function only reads count too: it cannot put them into another cell without a copy.
  let all_ : Give.Cells := (fns.filter fun (_, f) => !f.writes.isEmpty).map fun (_, f) => let k := (f.sig.needs.filter (·.1 != "deadline")).length; (f.lean, (f.reads ++ f.writes).zipIdx.map fun (c, j) => (k + j, c))
  let name (n : Name) : String := match n with | .str p "run" => toString p | n => toString n
  let words (c : Give.Copied) : String :=
    let x := (cells[c.cell]!).1
    (match c.why with
    | .still => s!"`{x}` is changed here, and what it was before is still used afterwards."
    | .handed f => if f.isInternal then s!"After this the same array of `{x}` is in two places, and each may be changed later." else s!"`{name f}` changes `{x}`, and what it was before is still used afterwards."
    | .twice => s!"After this the same array of `{x}` is in two places, and each may be changed later."
    | .given => s!"This function only reads `{x}`, and here the array goes into another cell.") ++ s!" So all of it has to be copied, each time. If that is meant, say so with `copy`."
  -- Only where the cell can have an array, by its type: a function that serves many types may have copied a number or a text.
  let found (g : Give.G) : CoreM (List Give.Copied) := (Give.copied g all_ owners).filterM fun c => do
    let (_, l) := cells[c.cell]!
    try Meta.MetaM.run' do
      Write.holdsArray (← Meta.inferType (← Meta.mkConstWithFreshMVarLevels (l.toName ++ `init))) c.place.1 c.place.2
    catch _ => return true
  if tell then
    let (decls, _) ← Write.gather roots; let (g, _) := Give.solve decls owners (← Write.plainsOf decls #[])
    let mut said : List (Nat × String) := []
    for c in (← found g) do
      -- The innermost function of this file that has lines.
      let mut line := none
      for (f, s) in c.way.reverse do if line.isNone then if let some d := decls.find? (·.name == f) then if let .code k := d.value then
        line := (((Give.lines k).run' 0 |>.run).2.find? (·.1 == s)).bind (·.2)
      let l := match line with | some n => s!"{source}:{n}: {words c}" | none => s!"{source}: in `{name ((c.way.head?.map (·.1)).getD default)}`: {words c}"
      unless said.contains (line.getD 0, l) do said := (line.getD 0, l) :: said
    for (_, l) in said.mergeSort (fun a b => a.1 < b.1 || a.1 == b.1 && decide (a.2 ≤ b.2)) do IO.println s!"error: {l}"
    return
  let judge (g : Give.G) : CoreM Unit := do
    let l := (← found g)
    unless l.isEmpty do
      if source != "" then marked source "Marked.lean"
      throwError "cells are copied: {(l.map fun c => s!"{name ((c.way.head?.map (·.1)).getD default)}: {words c}").eraseDups}"
  Write.writeAll roots file worded (cells := owners) (judge := judge) (threads := if p.bodies.any (·.nodes.any (·.op.endsWith ".spawn")) then p.threads else 1) fun strings into inPlace => do
    match (write' bodies fns cells).run { bodies, fns, cells, groups := groupsOf cells.length (fns.map (·.2)), queues := p.names.queues, strings, into, inPlace, straight } with
    | .ok (s, w) => IO.println s!"{bodies.size} parts, {w.calls.size} calls, {w.pcs} places to go on, {w.slots.length} slots"; return (w.strings, s)
    | .error e => throwError "{e}"
end Own
