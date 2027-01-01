/-! Hands jobs to some threads and takes their answers, and what they send beside that, as fast as it can. `races.sh` runs it under a tool that sees when two threads
use the same memory without a lock. It names the functions of `sys.c` itself, as `Tsunagi/Linux/Sys.lean` does, so that nothing else is needed. -/

opaque P : NonemptyType.{0}
def Crew := P.type
instance : Nonempty Crew := P.property
abbrev Out (α : Type) := BaseIO (Except UInt32 α)
instance {α} : Inhabited (Out α) := ⟨(pure (Except.error 0) : BaseIO (Except UInt32 α))⟩
abbrev What := Nat × List String
@[extern "tsunagi_linux_crew"] opaque crew : Out (Crew × UInt32)
@[extern "tsunagi_linux_thread"] opaque thread (work : BaseIO Unit) : Out UInt32
@[extern "tsunagi_linux_hand"] opaque hand (crew : @& Crew) (what : What) : Out UInt32
@[extern "tsunagi_linux_next_job"] opaque nextJob (crew : @& Crew) (wait : Bool) : Out (Option (What × UInt32))
@[extern "tsunagi_linux_report"] opaque report (crew : @& Crew) (what : What) : Out UInt32
@[extern "tsunagi_linux_reports"] opaque reports (crew : @& Crew) (bell : UInt32) : Out (List What)
@[extern "tsunagi_linux_open_box"] opaque openBox (crew : @& Crew) (most : UInt32) : Out (UInt32 × Nat)
@[extern "tsunagi_linux_end_box"] opaque endBox (crew : @& Crew) (box : UInt32) : Out (List What)
@[extern "tsunagi_linux_close_box"] opaque closeBox (crew : @& Crew) (box : UInt32) : Out UInt32
@[extern "tsunagi_linux_post"] opaque post (crew : @& Crew) (to : @& Nat) (what : What) : Out UInt32
@[extern "tsunagi_linux_poll"] opaque poll (crew : @& Crew) (box : UInt32) : Out (Option What)
@[extern "tsunagi_linux_expect"] opaque expect (crew : @& Crew) (box bell : UInt32) : Out Bool
@[extern "tsunagi_linux_news"] opaque news (crew : @& Crew) (bell : UInt32) : Out (List UInt32)
@[extern "tsunagi_linux_rest"] opaque rest (crew : @& Crew) (fd events : UInt32) (until_ : UInt64) (box : UInt32) (common : @& Option Crew) (uses seen : UInt64) (what : What) : Out UInt32
@[extern "tsunagi_linux_common"] opaque common (first : What) : Out Crew
@[extern "tsunagi_linux_update"] opaque update (common : @& Crew) (writes : UInt64) (f : What → What × What) : Out What
@[extern "tsunagi_linux_attempt"] opaque attempt (common : @& Crew) (writes : UInt64) (f : What → Option What × What) : Out (Option What × UInt64)
@[extern "tsunagi_linux_watch"] opaque watch (crew common : @& Crew) (uses seen : UInt64) (bell : UInt32) : Out Bool
/-- Whether Lean counts with atomic instructions who uses this. It is in `races.sh`. -/
@[extern "counted_for_all"] opaque counted (what : @& What) : Bool

/-- Half of them rest for 1 ms at most, and then look again. -/
def soon (n : Nat) : BaseIO UInt64 := do if n % 2 == 0 then return 0 - 1 else return .ofNat ((← IO.monoMsNow) + 1)
/-- Jobs from 1000000 on are actors: they take a letter out of their inbox, count it in the next job, and lie there again. All of them have the same number of letters to get.
Those from 500 on do the same with `gate`: each job before puts one more there, and they take it out, or lie there until there is one. -/
partial def work (c shared gate : Crew) (bell : UInt32) (own : List (UInt32 × Nat)) (mine : UInt32 × Nat) (each : Nat) : BaseIO Unit := do
  if let .ok (some (job, _)) ← nextJob c true then
    -- All of them change it, and each keeps a part of what lies there.
    let good := match ← update shared 1 fun (n, l) => ((n, l), (n + 1, (toString job.1 :: l ++ job.2).take 9)) with | .ok x => counted x && x.2.length ≤ 9 | _ => false
    let good := good && counted job
    let (n, l) := job
    if n ≥ 1000000 then
      let i := n % 1000; let got := n / 1000000
      if i ≥ 500 then
        match ← attempt gate 1 fun (n, l) => if n = 0 then (none, (n, l)) else (some (n, l), (n - 1, (toString n :: l).take 9)) with
        | .ok (some x, _) =>
          if !counted x then discard (report c (1, [])) else if got == each then discard (report c (0, [])) else discard (hand c (n + 1000000, l))
        | .ok (none, seen) => discard (rest c 0 0 (← soon n) 0 (some gate) 1 seen job)
        | _ => discard (report c (1, []))
        return (← work c shared gate bell own mine each)
      let (box, to) := own.getD i (0, 0)
      match ← poll c box with
      | .ok (some x) =>
        if got == each then
          -- One that nobody has taken comes out at the end, and nobody gets into it any more.
          let good := match ← post c to (n, l), ← endBox c box, ← post c to x with
            | .ok 0, .ok [y], .ok 2 => counted x && counted y && y.2.length == l.length
            | _, _, _ => false
          discard (closeBox c box)
          if let .ok 2 ← post c to x then discard (report c (if good then 0 else 1, [])) else discard (report c (1, []))
        else discard (hand c (if counted x then n + 1000000 else 1000000 + i, (toString n :: l).take 5))
      | _ => discard (rest c 0 0 (← soon n) box none 0 0 job)
    else
      let (_, to) := own.getD (n % own.length) (0, 0)
      -- If there is no room, somebody does this job later. To wait here could take the last thread from those who receive.
      if let .ok 1 ← post c to (n, (toString n :: l).take 5) then
        discard (hand c job)
        return (← work c shared gate bell own mine each)
      discard (update gate 1 fun (n, l) => ((n, l), (n + 1, l)))
      -- Somebody else changes it, and then this bell rings too.
      discard (watch c gate 1 0x4000000000000000 bell)
      -- An inbox that this thread has for itself, for the bell and the news.
      discard (expect c mine.1 bell)
      discard (post c mine.2 (n, l))
      discard (news c bell)
      discard (poll c mine.1)
      discard (report c (if good then n + 1 else 0, (toString n :: l).take 5))
  -- Each call gives something new, and here no memory is used twice.
  else IO.sleep 1
  work c shared gate bell own mine each
def main (arguments : List String) : IO UInt32 := do
  let .ok (c, bell) ← crew | return 1
  let most := 30000; let actors := 5
  let .ok shared ← common (0, ["0"]) | return 1
  let .ok gate ← common (0, [toString arguments.length]) | return 1
  let mut own := []
  for _ in [0:actors] do if let .ok b ← openBox c 5 then own := own ++ [b]
  for _ in [0:6] do
    let .ok mine ← openBox c 1 | return 1
    discard (thread (work c shared gate bell own mine (most / actors)))
  -- Not a constant: Lean does not count who uses one, and then there is nothing to see.
  let some_ := (List.range (5 + arguments.length)).map toString
  for i in [0:actors] do discard (hand c (1000000 + i, some_)); discard (hand c (1000500 + i, some_))
  let mut got := 0; let mut sum := 0; let mut given := 0
  while got < most + 2 * actors do
    let before := got
    -- Not all at once: the actors get their turn after what lies there already.
    if given < got + 15 then for _ in [0:7] do if given < most then discard (hand c (given, some_)); given := given + 1
    if let .ok l ← reports c bell then for answer in l do got := got + 1; if counted answer then sum := sum + answer.1 + answer.2.length
    if got == before then IO.sleep 1
  let right := sum == most * (most + 1) / 2 + 5 * most
  IO.println s!"{got} answers, right: {right}"
  return if right then 0 else 1
