import StoreNoMain
/-- The same, but the old size is read first. -/
def Now.set2 (s : Now) (name : String) (text : Option String) : Now :=
  let new := record name text
  let size (t : Option String) := match t with | some t => (record name (some t)).size | none => 0
  let old := size s.table[name]?
  match old with
  | 0 => { table := s.table.change name text, queue := s.queue ++ new, asked := s.asked + 1, live := s.live + size text }
  | old => { table := s.table.change name text, queue := s.queue ++ new, asked := s.asked + 1, live := s.live + size text - old }
@[noinline] def times (f : Now → String → Option String → Now) (k : Nat) (s : Now) : Now := (List.range k).foldl (fun s i => { f s s!"k{i}" (some "v") with queue := .empty }) s
def main : IO Unit := do
  for n in [1000, 10000, 100000] do
    let t := (List.range n).foldl (fun (t : Table) i => t.insert s!"k{i}" "v") {}
    let a ← IO.monoNanosNow
    let s := times Now.set 500 ⟨t, .empty, 0, 0⟩
    let x := s.table.size
    let b ← IO.monoNanosNow
    let s := times Now.set2 500 ⟨(List.range n).foldl (fun (t : Table) i => t.insert s!"k{i}" "w") {}, .empty, x, 0⟩
    let y := s.table.size
    IO.println s!"{n} names: as it is {(b - a) / 500000} us for one set ({x} {y})"
    let t2 := (List.range n).foldl (fun (t : Table) i => t.insert s!"k{i}" "z") {}
    let a ← IO.monoNanosNow
    let s := times Now.set2 500 ⟨t2, .empty, 0, 0⟩
    let y := s.table.size
    let b ← IO.monoNanosNow
    IO.println s!"{n} names: old one read first {(b - a) / 500000} us ({y})"
