import Tsunagi
import PROGRAM
open Tsunagi Tsunagi.Core
/-! For `tests/all.sh`, which puts the name of a program for PROGRAM. Breaks its graph at random and compares: what `Tsunagi/Check/Infer.lean` accepts, `Tsunagi/Check/Typed.lean` must be able
to build with its types. (Nothing can go the other way: the builder decides in the end.) -/
def pick {α} [Inhabited α] (l : List α) : IO α := do return l[← IO.rand 0 (l.length - 1)]?.getD default
def change (p : RawProg) : IO RawProg := do
  let body ← IO.rand 0 (p.bodies.length - 1)
  let b := p.bodies[body]?.getD default
  if b.nodes.isEmpty then return p
  -- Another thread is to do it.
  if (← IO.rand 0 9) == 0 then
    let bodies := p.bodies.set body { b with apart := !b.apart }
    return { p with bodies, names := { p.names with futures := (bodies.zipIdx.filter (·.1.apart)).map fun (b, i) => (b.name, i) } }
  let i ← IO.rand 0 (b.nodes.length - 1)
  let n := b.nodes[i]?.getD default
  -- Now and then from another part, which may belong to a library.
  let from_ ← if (← IO.rand 0 3) == 0 then pick p.bodies else pure b
  let other ← pick from_.nodes
  let n ← match ← IO.rand 0 5 with
    | 0 => do
      let o ← pick n.next
      pure { n with next := n.next.map fun (x, t) => if x == o.1 then (x, other.name) else (x, t) }
    | 1 => pure { n with op := other.op }
    | 2 => pure { n with op := other.op, args := other.args, next := other.next }
    | 3 => pure { n with args := (← pick ["conn", "file", "data", "size", "it"], Arg.var (← pick ["conn", "file", "x", "size", "path", "back"])) :: n.args.take 1 }
    | 4 => pure { n with args := [] }
    | _ => do
      let exits := b.outs.map fun (e, _) => "exit." ++ e
      if exits.isEmpty then pure n else do
      let o ← pick n.next; let e ← pick exits
      pure { n with next := n.next.map fun (x, t) => if x == o.1 then (x, e) else (x, t) }
  return { p with bodies := p.bodies.set body { b with nodes := b.nodes.set i n } }
def fuzz (rounds : Nat) : IO Unit := do
  let .ok p := readProg tsuGraph | throw (.userError "no graph")
  let fns := standard ++ tsuFunctions
  let used := fns.map (·.2.cells) ++ tsuWhens.map (·.2.cells)
  let cells := used.foldl (init := []) fun l f => l ++ f.filter fun c => !l.contains c
  -- Those that may wait, each with its `orRead`.
  let sigs := fns.map (fun (n, f) => (n, f.sig)) ++ tsuWhens.flatMap fun (n, f) => (n, f.sig) :: f.sig.orReads p.names.kept n
  let mut accepted := 0; let mut wrong := 0; let mut changed := 0
  for seed in List.range rounds do
    IO.setRandSeed (seed + 1)
    let mut q := p
    for _ in List.range (← IO.rand 1 2) do q ← change q
    if q != p then changed := changed + 1
    let (problems, _) := q.problems sigs
    -- Nodes that nothing reaches do no harm. Without them, more of the broken graphs are of use here.
    let real := problems.filter fun s => (s.splitOn "cannot be reached").length == 1
    if real.isEmpty then
      let used := q.bodies.map fun b =>
        let f := b.infer (q.sigs sigs) (showTy p.names)
        { b with nodes := b.nodes.filter fun n => (f.ctxs[n.name]?).isSome }
      if q != p then accepted := accepted + 1
      match ({ q with bodies := used } : RawProg).prog fns cells tsuWhens with
      | .ok _ => pure ()
      | .error e => wrong := wrong + 1; IO.println s!"seed {seed + 1}: {e}"
  IO.println s!"{rounds} rounds, {changed} changed, {accepted} of these accepted, {wrong} disagreements"
  -- With `exit` nothing of what was printed would be seen.
  if wrong > 0 || accepted < 50 then throw (.userError "they disagree, or too few were accepted")
#eval fuzz 1500
