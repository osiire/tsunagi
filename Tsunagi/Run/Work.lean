module
/-! Functions that pay for what they do. While a function of the graph runs, every other connection
waits. So it gets a number of steps, and pays before each part of its work. If it cannot pay, it ends
there, and the node has the outcome `tooLong`.

The constructor is private: a function can pay, but it cannot give itself steps. What a part costs is
for the function to say. Nobody checks that the price is right. -/

public section
namespace Tsunagi

structure Work (α : Type) where
  private mk ::
  /-- The result and the steps that are left, unless they did not suffice. -/
  run : Nat → Option (α × Nat)

namespace Work
variable {α β : Type}

@[no_expose] instance : Monad Work where
  pure a := ⟨fun n => some (a, n)⟩
  bind x f := ⟨fun n => match x.run n with | some (a, m) => (f a).run m | none => none⟩

/-- Pays for what comes next. About a byte looked at for each step is a good price. -/
def spend (cost : Nat) : Work Unit := ⟨fun n => if cost ≤ n then some ((), n - cost) else none⟩

def filterGo (cost : α → Nat) (p : α → Bool) : List α → List α → Nat → Option (List α × Nat)
  | [], out, n => some (out.reverse, n)
  | a :: rest, out, n =>
    if cost a ≤ n then filterGo cost p rest (if p a then a :: out else out) (n - cost a) else none

/-- Pays for each element before looking at it. -/
def filter (cost : α → Nat) (p : α → Bool) (l : List α) : Work (List α) := ⟨filterGo cost p l []⟩

def within (w : Work α) (steps : Nat) : Option α := (w.run steps).map (·.1)

@[simp] theorem run_pure (a : α) (n : Nat) : (pure a : Work α).run n = some (a, n) := by rfl
@[simp] theorem run_bind (x : Work α) (f : α → Work β) (n : Nat) :
    (x >>= f).run n = match x.run n with | some (a, m) => (f a).run m | none => none := by rfl
@[simp] theorem run_spend (cost n : Nat) :
    (spend cost).run n = if cost ≤ n then some ((), n - cost) else none := by rfl

theorem filter_go {cost : α → Nat} {p : α → Bool} {l out r : List α} {n m : Nat}
    (h : filterGo cost p l out n = some (r, m)) :
    r = out.reverse ++ l.filter p ∧ (l.map cost).sum + m = n := by
  induction l generalizing out n with
  | nil => simp [filterGo] at h; simp [h]
  | cons a rest ih =>
    simp only [filterGo] at h
    split at h
    · have := ih h
      refine ⟨?_, by simp; omega⟩
      rw [this.1]; cases hp : p a <;> simp [hp]
    · cases h

/-- If the steps suffice, the result is that of the plain `filter`, and each element was paid for. -/
theorem run_filter {cost : α → Nat} {p : α → Bool} {l r : List α} {n m : Nat}
    (h : (filter cost p l).run n = some (r, m)) :
    r = l.filter p ∧ (l.map cost).sum + m = n := by
  simpa using filter_go h

end Work

end Tsunagi
