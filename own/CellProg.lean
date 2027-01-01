module
public import Tsunagi public import TsunagiHttp public import Std.Data.HashMap public import Copy
public section
open Tsunagi
/-! Cells of all kinds, changed from many connections. One line in, one line out. -/
tsu threads 1
abbrev Table := Std.HashMap String String
abbrev Row := Array Nat
abbrev Names := List String
structure Mixed where
  row : Array Nat := #[0, 0, 0]
  text : String := ""
  both : Array Nat × Array Nat := (#[1], #[2])
tsu cell table : Table := {}
tsu cell row : Row := #[0, 0, 0, 0]
tsu cell names : Names := []
tsu cell mixed : Mixed := {}
tsu cell journal : bytes := .empty
tsu cell count : nat := 0
abbrev Pair := Row × Row
abbrev Words := Array String
tsu cell words : Words := #[]
/-! Arrays in arrays, in objects in tables, and in tables in tables. -/
abbrev Rows := Array (Array Nat)
structure Group where
  name : String
  counts : Array Nat := #[0, 0, 0]
  inner : Std.HashMap String (Array Nat) := {}
abbrev Groups := Std.HashMap String Group
tsu cell rows : Rows := #[#[1], #[2, 3], #[]]
tsu cell groups : Groups := {}

def num (s : String) : Nat := s.toNat!
def nats (l : List Nat) : String := " ".intercalate (l.map toString)
/-- What a line does to the table, the row and the rest. -/
tsu function change (words : Names) -> ok (text : text) writes table, row, names, mixed, journal, count :=
  match words with
  | ["set", k, v] => ok "ok" (table.insert k v) row names mixed (journal ++ k.toUTF8) (count + 1)
  | ["del", k] => ok "ok" (table.erase k) row names mixed journal (count + 1)
  | ["row", i, v] => ok "ok" table (row.set! (num i % row.size) (num v)) names mixed journal (count + 1)
  | ["push", v] => ok (toString row.size) table (row.push (num v)) names mixed journal (count + 1)
  | ["pop"] => if row.size > 4 then ok "ok" table row.pop names mixed journal count else ok "no" table row names mixed journal count
  | ["name", x] => ok "ok" table row (x :: names) mixed journal count
  | ["short"] => ok "ok" table row (names.take 5) { mixed with text := "" } .empty count
  | ["mix", i, v] => ok "ok" table row names { mixed with row := mixed.row.set! (num i % 3) (num v), text := mixed.text ++ v } journal count
  -- The same array in two places. Whoever changes one later must not change the other.
  | ["twin"] => ok "ok" table row names { mixed with both := (copy row, copy row), row := row.extract 0 3 } journal count
  | ["twin2"] => ok "ok" table row names { mixed with both := (copy mixed.row, copy mixed.row) } journal count
  | ["twin1", v] => ok "ok" table row names { mixed with both := (mixed.both.1.set! 0 (num v), mixed.both.2) } journal count
  -- The row goes into the other cell, and stays here as well.
  | ["hand"] => ok "ok" table row names { mixed with row := copy row } journal count
  -- All of the table anew.
  | ["clear"] => ok "ok" {} #[9, 8, 7, 6] [] {} .empty 0
  | _ => ok "what?" table row names mixed journal count
tsu function word (args : Names) -> ok (text : text) writes words :=
  match args with
  | ["wpush", v] => ok "ok" (words.push v)
  | ["wset", i, v] => ok "ok" (words.set! (num i % (words.size + 1)) v)
  | ["wpop"] => ok "ok" words.pop
  -- The place has the longer text, and the shorter one is nowhere any more.
  | ["wadd", i, v] => ok "ok" (words.modify (num i % (words.size + 1)) (· ++ v))
  | ["wgrow"] => ok "ok" (if words.size > 2000 then words.extract 0 20 else (List.range 300).foldl (fun a i => a.push s!"g{i}") words)
  | ["wall"] => ok s!"{words.size} {",".intercalate words.toList}" words
  | ["wswap", i] => if h : num i < words.size then ok "ok" (words.swap 0 (num i) (by omega) h) else ok "no" words
  | _ => ok "what?" words
def Group.hit (k : String) (v : Nat) : Group → Group
  | ⟨name, counts, inner⟩ => ⟨name, counts.modify (v % 3) (· + v), if inner.contains k then inner.modify k (·.push v) else inner.insert k #[v]⟩
def rowsText (r : Rows) : String := "/".intercalate (r.toList.map fun x => nats x.toList)
def groupText (g : Group) : String := s!"{g.name} {nats g.counts.toList} {",".intercalate (g.inner.toList.map fun (k, x) => s!"{k}:{nats x.toList}")}"
tsu function nest (rest : Names) -> ok (text : text) writes rows, groups :=
  match rest with
  | ["nset", i, j, v] => ok "ok" (rows.modify (num i % 9) (·.set! (num j % 5) (num v))) groups
  | ["npush", i, v] => ok "ok" (rows.modify (num i % 9) (·.push (num v))) groups
  | ["nadd", v] => ok "ok" (if rows.size > 8 then #[#[num v]] else rows.push #[num v, 1]) groups
  | ["nlong", i] => ok "ok" (rows.modify (num i % 9) fun r => if r.size > 900 then #[] else (List.range 300).foldl (·.push ·) r) groups
  | ["nswap", i] => if h : num i < rows.size then ok "ok" (rows.swap 0 (num i) (by omega) h) groups else ok "no" rows groups
  -- The same row twice. Later changes of one must not change the other.
  | ["ntwin", i] => ok "ok" (rows.push (copy (rows.getD (num i) #[]))) groups
  | ["ncut"] => ok "ok" (copy (rows.extract 0 3)) groups
  | ["ghit", g, k, v] => ok "ok" rows (if groups.contains g then groups.modify g (·.hit k (num v)) else groups.insert g (({ name := g } : Group).hit k (num v)))
  | ["gdel", g] => ok "ok" rows (groups.erase g)
  -- A row out of one cell into a group of the other, and back.
  | ["gtake", g, i] => ok "ok" rows (groups.insert g { name := "taken", counts := copy (rows.getD (num i) #[7, 7, 7]) })
  | ["ggive", g] => match groups[g]? with
    | some x => ok "ok" (rows.set! 1 (copy x.counts)) groups
    | none => ok "no" rows groups
  | ["nall"] => ok s!"{rowsText rows} | {" ".intercalate (groups.toList.map fun (_, x) => groupText x)}" rows groups
  | _ => ok "what?" rows groups
/-- These give away what lies in the cells. -/
tsu function takeRow -> ok (one : Row, all : Rows, group : Group) reads rows, groups := ok (rows.getD 1 #[]) #[rows.getD 0 #[], rows.getD 1 #[]] (groups.getD "a" { name := "none" })
tsu function pokeRow (v : nat) -> ok writes rows, groups := ok ((rows.modify 1 (·.set! 0 v)).modify 0 (·.push v)) (groups.modify "a" (·.hit "z" v))
tsu function toldRow (one : Row, all : Rows, group : Group) -> ok (data : bytes) := ok s!"{nats one.toList} {rowsText all} {groupText group}\n".toUTF8
tsu function look (words : Names) -> ok (text : text) reads table, row, names, mixed, journal, count :=
  match words with
  | ["get", k] => ok (table.getD k "none")
  | ["all"] => ok (s!"{table.size} {nats row.toList} | {" ".intercalate names} | {nats mixed.row.toList} {mixed.text} {nats mixed.both.1.toList} {nats mixed.both.2.toList} | {journal.size} {journal.foldl (fun n b => (n * 31 + b.toNat) % 1000003) 7} {count} | " ++ " ".intercalate (table.toList.map fun (a, b) => a ++ "=" ++ b))
  | _ => ok ""
/-- Gives the array itself away. -/
tsu function take -> ok (old : Pair) reads row := ok (row, row)
tsu function takeMixed -> ok (held : Mixed) reads mixed := ok mixed
tsu function poke (v : nat) -> ok writes row := ok (row.set! 1 v)
tsu function pokeMixed (v : nat) -> ok writes mixed := ok { mixed with row := mixed.row.set! 1 v }
tsu function told (old : Pair, held : Mixed) -> ok (data : bytes) := ok s!"{nats old.1.toList} {nats (old.2.set! 0 5).toList} {nats held.row.toList}\n".toUTF8
tsu function kind (data : bytes) -> change (words : Names) | look (words : Names) | word (args : Names) | nest (rest : Names) | old (v : nat) | oldRow (v : nat) | quit :=
  let words := ((String.fromUTF8? data).getD "").trimAscii.toString.splitOn " "
  match words with
  | ["get", _] | ["all"] => look words
  | ["old", v] => old (num v)
  | ["oldrow", v] => oldRow (num v)
  | ["quit"] => quit
  | ["wall"] | ["wadd", _, _] | ["wgrow"] | ["wpop"] | ["wpush", _] | ["wswap", _] | ["wset", _, _] => word words
  | w :: _ => if w.startsWith "n" && w != "name" && w != "nonsense" || w.startsWith "g" then nest words else change words
  | _ => change words
tsu function line (text : text) -> ok (data : bytes) := ok (text ++ "\n").toUTF8
tsu part client (conn : connection) -> never
  repeat
    net.receiveSome seconds=60 data=asked
      | eof => net.close; finish
      | failed => close it=conn; finish
    kind data=asked
      | change => change; line
      | look => look; line
      | word => word; line
      | nest => nest; line
      | oldRow =>
        takeRow
        pokeRow
        afterMilliseconds milliseconds=3
        sleepUntil
        toldRow
      | old =>
        take; takeMixed
        poke; pokeMixed
        -- The others go on meanwhile, and change the row too.
        afterMilliseconds milliseconds=3
        sleepUntil
        told
      | quit => net.close; finish
    net.sendAll seconds=10
      | failed => close it=conn; finish
tsu main
  net.listenOn port=18391
    | failed => exit status=1
  repeat
    after seconds=600
    waitRead conn=socket
      | timeout | err => close it=socket; exit status=2
    accept
      | again => continue
      | err => close it=socket; exit status=3
    client.spawn
