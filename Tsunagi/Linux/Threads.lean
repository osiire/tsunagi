module
public import Tsunagi.Linux.Spec
/-! **Threads side by side.** The table speaks of all that the process has open. A thread knows only what it holds itself. Here is proved
that this is enough: if each thread is safe by itself, beginning with nothing open, then all of them together are, in whatever order
their calls come and whatever Linux answers. Nobody touches what is another's, and no number is given out twice.

This is so because each call looks only at what it names (`may_within`), and changes only that, or what was free
(`after_within`, `failed_within`). So a call that breaks this rule cannot be added to the table without a proof here that fails.

A call is one step here. That Linux itself keeps two calls at the same moment apart is believed. -/
@[expose] public section
namespace Tsunagi.Linux

/-- What one thread holds is a part of all that is open. -/
def Kernel.within (k g : Kernel) : Prop := ∀ fd o, k fd = some o → g fd = some o
/-- One call: each number is as before for all, or it was mine or free, and now it is what I think that it is. -/
def Step (k g k' g' : Kernel) : Prop :=
  ∀ fd, (k' fd = k fd ∧ g' fd = g fd) ∨ (g' fd = k' fd ∧ (k fd ≠ none ∨ g fd = none))

variable {k g : Kernel}
theorem is_within (h : k.within g) {fd : UInt32} {p : Open → Bool} (m : k.is fd p = true) : g.is fd p = true := by
  unfold Kernel.is at *
  cases e : k fd with
  | none => simp [e] at m
  | some o => rw [h fd o e]; simpa [e] using m
theorem mine {fd : UInt32} {p : Open → Bool} (m : k.is fd p = true) : k fd ≠ none := by
  intro e; simp [Kernel.is, e] at m

theorem may_within {α : Type} (c : Call α) (h : k.within g) (m : may k c = true) : may g c = true := by
  cases c <;> first
    | (simp only [may.eq_def]; done)
    | (simp only [may.eq_def] at m ⊢; first
        | exact m
        | exact is_within h m
        | (simp only [Bool.and_eq_true] at m ⊢
           first
           | exact ⟨is_within h m.1, m.2⟩
           | exact ⟨is_within h m.1, is_within h m.2⟩
           | exact ⟨⟨is_within h m.1.1, m.1.2⟩, m.2⟩
           | exact ⟨⟨m.1, is_within h m.1.2⟩, is_within h m.2⟩
           | exact ⟨⟨⟨is_within h m.1.1.1, m.1.1.2⟩, is_within h m.1.2⟩, m.2⟩
           | exact ⟨⟨m.1.1, is_within h m.1.2⟩, is_within h m.2⟩))
    | (rename_i o; cases o <;> simp_all [may.eq_def])

theorem Step.same : Step k g k g := fun _ => .inl ⟨rfl, rfl⟩
theorem Step.set {fd : UInt32} {o : Option Open} (m : k fd ≠ none ∨ g fd = none) : Step k g (k.set fd o) (g.set fd o) := fun x => by
  by_cases e : x = fd
  · subst e; exact .inr ⟨by simp [Kernel.set], m⟩
  · exact .inl (by simp [Kernel.set, e])
theorem Step.change {fd : UInt32} {f : Open → Open} (h : k.within g) (m : k fd ≠ none) : Step k g (k.change fd f) (g.change fd f) := by
  have : g fd = k fd := by cases e : k fd with | none => exact absurd e m | some o => exact h _ _ e
  unfold Kernel.change; rw [this]; exact .set (.inl m)
theorem free (h : k.within g) {fd : UInt32} (e : g fd = none) : k fd = none := by
  cases q : k fd with | none => rfl | some o => rw [h _ _ q] at e; cases e
theorem give_within {fd : UInt32} {o : Open} {g' : Kernel} (h : k.within g) (e : g.give fd o = some g') :
    k.give fd o = some (k.set fd (some o)) ∧ g' = g.set fd (some o) ∧ g fd = none := by
  unfold Kernel.give at *
  split at e
  · next n => have n := Option.isNone_iff_eq_none.1 n; cases e; simp [free h n, n]
  · cases e
theorem Step.within {k' g' : Kernel} (h : k.within g) (s : Step k g k' g') : k'.within g' := fun fd o e => by
  rcases s fd with ⟨a, b⟩ | ⟨a, _⟩
  · rw [b]; exact h _ _ (a ▸ e)
  · rw [a]; exact e
theorem Step.trans {k₁ g₁ k₂ g₂ : Kernel} (a : Step k g k₁ g₁) (b : Step k₁ g₁ k₂ g₂) : Step k g k₂ g₂ := fun fd => by
  rcases a fd with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b fd with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact .inl ⟨b1.trans a1, b2.trans a2⟩
  · exact .inr ⟨b1, by rwa [a1, a2] at b2⟩
  · exact .inr ⟨by rw [b1, b2, a1], a2⟩
  · exact .inr ⟨b1, a2⟩

/-- **Whatever Linux answers to all, it is an answer that the thread has reckoned with, and it touches nothing of the others.** -/
theorem after_within {α : Type} (c : Call α) (a : α) {g' : Kernel} (h : k.within g) (m : may k c = true) (e : after g c a = some g') :
    ∃ k', after k c a = some k' ∧ Step k g k' g' := by
  cases c
  case pipe =>
    obtain ⟨r, w⟩ := a
    simp only [after.eq_def, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨g₁, e₁, e₂⟩ := e
    obtain ⟨x, rfl, n⟩ := give_within h e₁
    have s := Step.set (k := k) (o := some { phase := .pipeIn }) (.inr n)
    obtain ⟨y, rfl, n'⟩ := give_within (s.within h) e₂
    exact ⟨_, ⟨_, x, y⟩, s.trans (.set (.inr n'))⟩
  case outcome =>
    simp only [may.eq_def] at m
    cases a <;> simp only [after.eq_def, Option.some.injEq] at e ⊢ <;> subst e
    · exact ⟨_, rfl, .same⟩
    · exact ⟨_, rfl, .change h (mine m)⟩
  case send =>
    simp only [may.eq_def] at m
    simp only [after.eq_def] at e ⊢
    split at e <;> cases e
    rename_i q; simp only [q, ite_true]
    exact ⟨_, rfl, .change h (mine m)⟩
  case epollCtl =>
    simp only [may.eq_def, Bool.and_eq_true] at m
    simp only [after.eq_def, Option.some.injEq] at e ⊢; subst e
    exact ⟨_, rfl, .change h (mine m.2)⟩
  all_goals first
    | (simp only [after.eq_def] at e ⊢; obtain ⟨x, rfl, n⟩ := give_within h e; exact ⟨_, x, .set (.inr n)⟩)
    | (simp only [after.eq_def, Option.some.injEq] at e ⊢; subst e; exact ⟨_, rfl, .same⟩)
    | (simp only [may.eq_def] at m; simp only [after.eq_def, Option.some.injEq] at e ⊢; subst e; exact ⟨_, rfl, .change h (mine m)⟩)
    | (simp only [may.eq_def] at m; simp only [after.eq_def, Option.some.injEq] at e ⊢; subst e; exact ⟨_, rfl, .set (.inl (mine m))⟩)
    | (simp only [may.eq_def, Bool.and_eq_true] at m; simp only [after.eq_def, Option.some.injEq] at e ⊢; subst e; exact ⟨_, rfl, .change h (mine m.1)⟩)
    | (simp only [may.eq_def, Bool.and_eq_true] at m; simp only [after.eq_def, Option.some.injEq] at e ⊢; subst e; exact ⟨_, rfl, .change h (mine m.1.1)⟩)
    | (simp only [after.eq_def] at e ⊢; split at e <;> cases e; rename_i q; simp only [q, ite_true]; exact ⟨_, rfl, .same⟩)

theorem failed_within {α : Type} (c : Call α) (e : UInt32) (h : k.within g) (m : may k c = true) : Step k g (failed k c e) (failed g c e) := by
  cases c <;> simp only [failed.eq_def] <;> first
    | exact .same
    | (simp only [may.eq_def] at m; exact .set (.inl (mine m)))
    | (simp only [may.eq_def] at m; exact .change h (mine m))
    | (simp only [may.eq_def] at m; split <;> first | exact .same | exact .change h (mine m))
    | (simp only [may.eq_def, Bool.and_eq_true] at m; split <;> first | exact .same | exact .change h (mine m.1))

/-! ## Any number of threads -/

/-- Each has what it still has to say, and what it holds. -/
structure Side where
  {α : Type}
  talk : Talk α
  has : Kernel
  post : α → Kernel → Prop
def Side.good (s : Side) : Prop := s.talk.safe s.has s.post
/-- All are safe by themselves, nobody holds what another one holds, and all of it is there. -/
structure Apart (l : Nat → Side) (g : Kernel) : Prop where
  safe : ∀ i, (l i).talk.safe (l i).has (l i).post
  within : ∀ i, (l i).has.within g
  apart : ∀ i j fd, i ≠ j → (l i).has fd ≠ none → (l j).has fd = none
/-- Any one of them makes its next call, and Linux answers, by the table for all of the process. -/
inductive Next' (l : Nat → Side) (g : Kernel) : (Nat → Side) → Kernel → Prop
  | ok {β : Type} (i : Nat) (c : Call β) (next : Except UInt32 β → Talk (l i).α) (a : β) (g' k' : Kernel) (q : (l i).talk = .call c next)
      (e : after g c a = some g') (e' : after (l i).has c a = some k') :
      Next' l g (fun j => if j = i then { talk := next (.ok a), has := k', post := (l i).post } else l j) g'
  | error {β : Type} (i : Nat) (c : Call β) (next : Except UInt32 β → Talk (l i).α) (n : UInt32) (q : (l i).talk = .call c next) :
      Next' l g (fun j => if j = i then { talk := next (.error n), has := failed (l i).has c n, post := (l i).post } else l j) (failed g c n)

theorem Apart.step {l : Nat → Side} {i : Nat} {t : Talk (l i).α} {k' g' : Kernel} (h : Apart l g) (s : Step (l i).has g k' g')
    (safe : t.safe k' (l i).post) : Apart (fun j => if j = i then { talk := t, has := k', post := (l i).post } else l j) g' where
  safe j := by
    show Side.good (if j = i then _ else l j)
    split
    · exact safe
    · exact h.safe j
  within j := by
    by_cases e : j = i <;> simp only [e, ite_true, ite_false]
    · exact s.within (h.within i)
    · intro fd o q
      have none_ := h.apart j i fd e (by simp [q])
      rcases s fd with ⟨_, b⟩ | ⟨_, b | b⟩
      · rw [b]; exact h.within j _ _ q
      · exact absurd none_ b
      · rw [h.within j _ _ q] at b; cases b
  apart a b fd ne x := by
    have key : ∀ j, j ≠ i → (l j).has fd ≠ none → k' fd = none := fun j e q => by
      have none_ := h.apart j i fd e q
      rcases s fd with ⟨a, _⟩ | ⟨_, b | b⟩
      · rw [a]; exact none_
      · exact absurd none_ b
      · exact absurd (free (h.within j) b) q
    by_cases ea : a = i <;> by_cases eb : b = i <;> simp only [ea, eb, ite_true, ite_false] at x ⊢
    · exact absurd (ea.trans eb.symm) ne
    · cases q : (l b).has fd with
      | none => rfl
      | some o => exact absurd (key b eb (by simp [q])) x
    · exact key a ea x
    · exact h.apart a b fd ne x

/-- **Whichever thread goes next, and whatever Linux answers: all stay safe, and nobody touches what is another's.** -/
theorem Apart.next {l l' : Nat → Side} {g' : Kernel} (h : Apart l g) (n : Next' l g l' g') : Apart l' g' := by
  cases n with
  | ok i c next a _ k' q e e' =>
    have s := h.safe i; rw [q] at s
    obtain ⟨k₂, e₂, st⟩ := after_within c a (h.within i) s.1 e
    rw [e'] at e₂; cases e₂
    exact h.step st (s.2.1 a k' e')
  | error i c next n q =>
    have s := h.safe i; rw [q] at s
    exact h.step (failed_within c n (h.within i) s.1) (s.2.2 n)
/-- And the call that comes next is one that the process may make. -/
theorem Apart.may {l : Nat → Side} (h : Apart l g) (i : Nat) {β : Type} (c : Call β) (next : Except UInt32 β → Talk (l i).α) (q : (l i).talk = .call c next) :
    Linux.may g c = true := by
  have s := h.safe i; rw [q] at s; exact may_within c (h.within i) s.1

/-- Any number of calls, by whoever comes next. -/
inductive Runs : (Nat → Side) → Kernel → (Nat → Side) → Kernel → Prop
  | none {l g} : Runs l g l g
  | more {l g l₁ g₁ l₂ g₂} (runs : Runs l g l₁ g₁) (next : Next' l₁ g₁ l₂ g₂) : Runs l g l₂ g₂

/-- **Threads that are safe by themselves, beginning with nothing open, are safe together, however long they run.** -/
theorem Runs.apart {l l' : Nat → Side} {g : Kernel} (r : Runs l .empty l' g) (nothing : ∀ i, (l i).has = .empty)
    (safe : ∀ i, (l i).talk.safe .empty (l i).post) : Apart l' g := by
  have begin_ : Apart l .empty :=
    ⟨fun i => (nothing i).symm ▸ safe i, fun i fd o x => (by rw [nothing] at x; cases x), fun i _ fd _ x => absurd (by rw [nothing]; rfl) x⟩
  clear nothing safe
  generalize Kernel.empty = e at r begin_
  induction r with
  | none => exact begin_
  | more _ next ih => exact ih.next next

end Tsunagi.Linux
