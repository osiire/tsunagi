module
public import Tsunagi.Syntax
public import Tsunagi.Data.Plan
public import Tsunagi.Config
public import Tsunagi.Log
public meta import Tsunagi.Syntax
public meta import Tsunagi.Data.Plan
/-! What a program does again and again at its times: `tsu schedule nightly at "0 3 * * * +09:00"`, with what is to be done below it. Each has a task of its own, so it never runs twice at once, and one that takes long holds up no other. It is only in this program: nothing is kept for when it does not run. -/

@[expose] public section
namespace Tsunagi

namespace schedule

instance : config.Setting Plan := ⟨Plan.read, fun p => some p.text⟩

open Lean in
/-- The plan in a text of the program. That it is one is seen when the program is built. -/
meta def planOf (s : TSyntax `str) : MacroM Term := do
  let ints (l : List Nat) : Term := quote l
  match Plan.read s.getString with
  | .error why => Macro.throwErrorAt s why
  | .ok p =>
    let times ← match p.times with
      | .every n => `(Tsunagi.schedule.Times.every $(quote n))
      | .cron c => `(Tsunagi.schedule.Times.cron ⟨$(ints c.minutes), $(ints c.hours), $(ints c.days), $(quote c.lastDay), $(ints c.months), $(ints c.weekdays), $(quote c.either)⟩)
    let offset ← if p.offset < 0 then `(-(Int.ofNat $(quote p.offset.natAbs))) else `(Int.ofNat $(quote p.offset.natAbs))
    `(Tsunagi.schedule.Plan.mk $times $offset $(quote p.text))

/-- `plan! "0 3 * * *"` is a `schedule.Plan`, for example one that a setting has if nobody says another. -/
syntax (name := planText) "plan! " str : term
macro_rules | `(plan! $s:str) => planOf s

/-- What a job does now. -/
inductive Step where
  | run (late : Nat)
  | wait (milliseconds : Nat)
  deriving DecidableEq, Repr
/-- The longest wait before we look at the clock again: somebody may have set it, or the computer has slept. -/
def longest : Nat := 30000
/-- If the clock was set back by more than this, what was done before counts no more. Otherwise a clock that was once far ahead would stop all jobs until then. By less, nothing is done twice. -/
def slack : Nat := 60000
/-- `last` is when the job began last, or when the program did. If more than one time has passed since then, there is one run for all of them. -/
def Plan.step (p : Plan) (last now : Nat) : Step × Nat :=
  let last := if now + slack < last then now else last
  match p.next last with
  | none => (.wait longest, last)
  | some moment => if moment ≤ now then (.run (now - moment), now) else (.wait (min longest (moment - now)), last)
/-- After a run, the next one is for a moment that comes later than that run began. So there is one run for a moment, if the clock is not set back by more than `slack`. -/
theorem Plan.step_once {p : Plan} {last now late last' moment : Nat} (h : p.step last now = (.run late, last')) (n : p.next last' = some moment) : last < now ∧ now < moment := by
  simp only [Plan.step] at h
  split at h
  · cases h
  · rename_i due found
    split at h
    · rename_i passed
      simp only [Prod.mk.injEq] at h
      have a := Plan.next_later found
      have b := Plan.next_later n
      have c := h.2
      split at a <;> omega
    · cases h
/-- It never waits past the next moment. -/
theorem Plan.step_waits {p : Plan} {last now ms last' moment : Nat} (h : p.step last now = (.wait ms, last')) (n : p.next last' = some moment) : now + ms ≤ moment := by
  simp only [Plan.step] at h
  split at h
  · rename_i nothing
    simp only [Prod.mk.injEq] at h
    rw [← h.2, nothing] at n; cases n
  · rename_i due found
    split at h
    · cases h
    · simp only [Prod.mk.injEq, Step.wait.injEq] at h
      rw [← h.2, found] at n
      cases n; omega

/-- How many jobs are being done. -/
tsu cell running : Nat := 0
/-- Whether no new one is to begin. -/
tsu cell ending : Bool := false

tsu function begin_ -> ok | no reads ending writes running := if ending then no running else ok (running + 1)
tsu function end_ -> ok (key : nat) writes running := ok 0x7363686564 (running - 1)
tsu function endNow -> ok (key : nat) writes ending := ok 0x7363686564 true
tsu function anybody -> yes (jobs : nat) | no reads running := if running == 0 then no else yes running

tsu function firstTime (plan : Plan, milliseconds : nat) -> ok (next : text) := ok (match plan.next milliseconds with
  | some moment => s!"{log.stampOf (moment / 1000)}Z"
  | none => "never")
tsu function planShown (plan : Plan) -> ok (text : text) := ok plan.text
tsu log planned info "will be done at its times" (job : text, plan : text, next : text)
tsu log began debug "begins" (job : text, late : nat)
tsu log done info "done" (job : text, milliseconds : nat, late : nat)

/-- From now on no job begins, and it waits until those that have begun are over, or for `seconds`. After it the program can `exit`. `late`: so many `jobs` are still being done. Do not call it from a job, as that would wait for itself -/
tsu part drain (seconds : nat) -> done | late (jobs : nat)
  endNow
  after
  repeat
    anybody
      | no => return done
    waitTold
      | timeout => return late

/-- `tsu schedule nightly at "0 3 * * * +09:00"`, with a block below it, is a job: what is in the block is done whenever a time of the plan comes. `nightly.keep` does that for ever, so give it a task of its own, with `nightly.keep.spawn`. `nightly.runNow` has it done at once, and `nightly.work` is the block as a part. In place of the text there can be a `schedule.Plan`, such as one from the settings: `tsu schedule nightly (config : Config) at config.nightly`. What stands in the brackets the block can use too, and `keep` and `work` need it. -/
syntax (name := tsuSchedule) (docComment)? "tsu " &"schedule " ident (ppSpace Core.tsuCtx)? " at " term:max ppLine Core.tsuBlock : command

open Lean in
set_option hygiene false in
macro_rules
  | `($[$_:docComment]? tsu schedule $x:ident $[$needs:tsuCtx]? at $plan:term $b:tsuBlock) => do
    let plan ← match plan with
      | `($s:str) => planOf s
      | _ => pure plan
    unless x.getId.isAtomic do Macro.throwErrorAt x "the name of a job has no `.` in it. Put it into a namespace"
    let named (s : Name) := mkIdentFrom x (x.getId ++ s)
    let whole := ((← Macro.getCurrNamespace) ++ x.getId).toString (escape := false)
    let name := Syntax.mkStrLit whole
    -- The same key for two jobs only means that one of them looks once more.
    let key := Syntax.mkNumLit (toString (2 ^ 49 + whole.hash.toNat % 2 ^ 48))
    let statements := match b with
      | `(Core.tsuBlock| $[$s]*) => s
      | _ => b.raw[0].getSepArgs.map (⟨·⟩)
    let last ← `(Core.tsuBlock|
      return ok)
    let last := match last with
      | `(Core.tsuBlock| $[$s]*) => s
      | _ => last.raw[0].getSepArgs.map (⟨·⟩)
    let all := statements ++ last
    -- A cell of its own, so that a copy made by `tsu use` has another one.
    let asked := mkIdentFrom x (Name.mkSimple (x.getId.toString (escape := false) ++ "Asked"))
    `(/-- Whether somebody has said `runNow`. -/
      tsu cell $asked:ident : Bool := false
      tsu function $(named `ask):ident -> ok writes $asked:ident := ok true
      tsu function $(named `look):ident (plan : Tsunagi.schedule.Plan, last : nat, milliseconds : nat) -> run (last : nat, late : nat) | wait (last : nat, milliseconds : nat) writes $asked:ident :=
        if $asked:ident then run last 0 false else
        match Tsunagi.schedule.Plan.step plan last milliseconds with
        | (.run late, last) => run last late false
        | (.wait n, last) => wait last n false
      tsu function $(named `plan):ident $[$needs]? -> ok (plan : Tsunagi.schedule.Plan) := ok $plan
      /-- does the job, here and now, also if it is being done by `keep` -/
      tsu part $(named `work):ident $[$needs]? -> ok
        $[$all]*
      /-- has `keep` do the job at once, or once more when it is over if it is being done. Its times stay as they are -/
      tsu part $(named `runNow):ident -> ok
        $(named `ask):ident
        Tsunagi.tell key=$key:num
        return ok
      /-- does the job at its times, as long as the program runs. It is for a task of its own -/
      tsu part $(named `keep):ident $[$needs]? -> never
        $(named `plan):ident plan=thePlan
        Tsunagi.schedule.planShown plan=thePlan text=planText
        Tsunagi.clockMilliseconds milliseconds=lastTime
        Tsunagi.schedule.firstTime plan=thePlan milliseconds=lastTime next=nextTime
        Tsunagi.schedule.planned job=$name:str plan=planText next=nextTime
        repeat
          Tsunagi.clockMilliseconds milliseconds=clockNow
          $(named `look):ident plan=thePlan last=lastTime milliseconds=clockNow late=lateBy
            | wait =>
              Tsunagi.afterMilliseconds milliseconds=clockNow deadline=nextLook
              Tsunagi.waitTold key=$key:num deadline=nextLook
                | told | timeout => continue
          Tsunagi.schedule.begin_
            | no =>
              Tsunagi.after seconds=60 deadline=nextLook
              Tsunagi.sleepUntil deadline=nextLook
              continue
          Tsunagi.schedule.began job=$name:str late=lateBy
          Tsunagi.now began=begunAt
          $(named `work):ident
          Tsunagi.elapsed began=begunAt milliseconds=tookSo
          Tsunagi.schedule.end_ key=endKey
          Tsunagi.tell key=endKey
          Tsunagi.schedule.done job=$name:str milliseconds=tookSo late=lateBy)

end schedule
end Tsunagi
