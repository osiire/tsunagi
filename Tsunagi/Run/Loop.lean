module
public import Std.Data.HashMap
/-! What the event loop decides, as plain functions: whom to wake, and how long to sleep. Reading
the clock and waiting are in `Tsunagi/Run/Machine.lean`. Times are in milliseconds.

Each task has a number that is never used again, so an event that comes late finds no task. -/

@[expose] public section
namespace Tsunagi.Core

structure Waiting (T : Type u) where
  deadline : Nat
  task : T

structure Loop (T : Type u) where
  tasks : Std.HashMap Nat (Waiting T)
  bound : Nat
  /-- No task has an earlier deadline. So most of the time nobody has to look. -/
  right : ∀ {id : Nat} {w : Waiting T}, tasks[id]? = some w → bound ≤ w.deadline

variable {T : Type u}

def Loop.empty : Loop T := ⟨∅, 0, by simp⟩

def Loop.park (l : Loop T) (id deadline : Nat) (task : T) : Loop T where
  tasks := l.tasks.insert id ⟨deadline, task⟩
  bound := min l.bound deadline
  right := by
    intro i w found
    rw [Std.HashMap.getElem?_insert] at found
    split at found
    · cases found; exact Nat.min_le_right ..
    · exact Nat.le_trans (Nat.min_le_left ..) (l.right found)

/-- Takes the task out, if it still waits. -/
def Loop.wake (l : Loop T) (id : Nat) : Option T × Loop T :=
  ((l.tasks[id]?).map (·.task), {
    tasks := l.tasks.erase id
    bound := l.bound
    right := by
      intro i w found
      rw [Std.HashMap.getElem?_erase] at found
      split at found
      · cases found
      · exact l.right found })

/-- The longest sleep. -/
def longest : Nat := 60000

def earliest (start : Nat) (ws : List (Nat × Waiting T)) : Nat :=
  ws.foldl (fun b w => min b w.2.deadline) start

theorem earliest_le (ws : List (Nat × Waiting T)) (b : Nat) :
    earliest b ws ≤ b ∧ ∀ w ∈ ws, earliest b ws ≤ w.2.deadline := by
  induction ws generalizing b with
  | nil => simp [earliest]
  | cons x xs ih =>
    have := ih (min b x.2.deadline)
    simp only [earliest, List.foldl_cons, List.mem_cons, forall_eq_or_imp] at this ⊢
    exact ⟨by omega, by omega, this.2⟩

/-- The tasks whose time is over. They stay until someone wakes them. -/
def Loop.late (l : Loop T) (now : Nat) : List Nat × Loop T :=
  if now < l.bound then ([], l) else
  let all := l.tasks.toList
  ((all.filter fun w => w.2.deadline ≤ now).map (·.1), {
    tasks := l.tasks
    bound := earliest (now + longest) all
    right := fun {id w} found =>
      (earliest_le _ _).2 (id, w) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found) })

/-- How long to wait for events. -/
def Loop.sleep (l : Loop T) (now : Nat) : Nat := min longest (l.bound - now)

/-! ## What users of the loop may rely on -/

/-- Looking for them changes nothing. -/
theorem Loop.late_tasks (l : Loop T) (now : Nat) : (l.late now).2.tasks = l.tasks := by
  unfold Loop.late; split <;> rfl

/-- Nobody is late before the deadline, and who is late was waiting. -/
theorem Loop.late_sound {l : Loop T} {now id : Nat} (h : id ∈ (l.late now).1) :
    ∃ w, w.deadline ≤ now ∧ l.tasks[id]? = some w := by
  simp only [Loop.late] at h
  split at h
  · cases h
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨⟨i, w⟩, ⟨found, over⟩, rfl⟩ := h
    exact ⟨w, over, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp found⟩

/-- Nobody is forgotten. -/
theorem Loop.late_complete {l : Loop T} {now id : Nat} {w : Waiting T} (found : l.tasks[id]? = some w)
    (over : w.deadline ≤ now) : id ∈ (l.late now).1 := by
  have := l.right found
  simp only [Loop.late]
  split
  · omega
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨(id, w), ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found, over⟩, rfl⟩

/-- The loop never sleeps past a deadline. -/
theorem Loop.sleep_in_time {l : Loop T} {now id : Nat} {w : Waiting T}
    (found : l.tasks[id]? = some w) (early : now ≤ w.deadline) :
    now + l.sleep now ≤ w.deadline := by
  have := l.right found
  simp only [Loop.sleep]; omega

/-- A task that is woken goes on with what it left. -/
theorem Loop.wake_park (l : Loop T) (id deadline : Nat) (task : T) :
    ((l.park id deadline task).wake id).1 = some task := by
  simp [Loop.park, Loop.wake]

/-- Waking one task leaves the others alone. -/
theorem Loop.wake_other (l : Loop T) {id other : Nat} (h : id ≠ other) :
    (l.wake id).2.tasks[other]? = l.tasks[other]? := by
  simp [Loop.wake, Std.HashMap.getElem?_erase, h]

end Tsunagi.Core
