/-! Hands jobs to some threads and takes their answers, as fast as it can. `races.sh` runs it under a tool that sees when two threads
use the same memory without a lock. It names the functions of `sys.c` itself, as `Tsunagi/Linux/Sys.lean` does, so that nothing else is needed. -/

opaque P : NonemptyType
def Crew := P.type
instance : Nonempty Crew := P.property
abbrev Out (α : Type) := BaseIO (Except UInt32 α)
instance {α} : Inhabited (Out α) := ⟨(pure (Except.error 0) : BaseIO (Except UInt32 α))⟩
@[extern "tsunagi_linux_crew"] opaque crew : Out (Crew × UInt32)
@[extern "tsunagi_linux_thread"] opaque thread (work : BaseIO Unit) : Out UInt32
@[extern "tsunagi_linux_hand"] opaque hand (crew : @& Crew) (what : Nat × List String) : Out UInt32
@[extern "tsunagi_linux_next_job"] opaque nextJob (crew : @& Crew) : Out (Nat × List String)
@[extern "tsunagi_linux_report"] opaque report (crew : @& Crew) (what : Nat × List String) : Out UInt32
@[extern "tsunagi_linux_reports"] opaque reports (crew : @& Crew) (bell : UInt32) : Out (List (Nat × List String))
partial def work (c : Crew) : BaseIO Unit := do
  if let .ok (n, l) ← nextJob c then discard (report c (n + 1, (toString n :: l).take 5))
  work c
def main (arguments : List String) : IO UInt32 := do
  let .ok (c, bell) ← crew | return 1
  for _ in [0:6] do discard (thread (work c))
  -- Not a constant: Lean does not count who uses one, and then there is nothing to see.
  let shared := (List.range (5 + arguments.length)).map toString
  let most := 60000
  let mut got := 0; let mut sum := 0; let mut given := 0
  while got < most do
    if given < most then for _ in [0:7] do if given < most then discard (hand c (given, shared)); given := given + 1
    if let .ok l ← reports c bell then for (n, s) in l do got := got + 1; sum := sum + n + s.length
  let right := sum == most * (most + 1) / 2 + 5 * most
  IO.println s!"{got} answers, right: {right}"
  return if right then 0 else 1
