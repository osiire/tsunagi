module
public import Tsunagi.Linux.Spec
/-! **Threads side by side.** The table speaks of all that the process has open. A thread knows only what it holds itself. Here is proved
that this is enough: if each thread is safe by itself, beginning with nothing open, then all of them together are, in whatever order
their calls come and whatever Linux answers. Nobody touches what is another's, and no number is given out twice.

What goes from one to another lies in the line between them, and then nobody holds it.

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

/-- What a call puts into the line between the threads. -/
def Call.gives : {α : Type} → Call α → List (UInt32 × Open)
  | _, @Call.hand _ _ _ _ _ what | _, @Call.report _ _ _ _ _ what | _, @Call.rest _ _ _ _ _ _ _ _ _ _ what | _, @Call.post _ _ _ _ _ _ what => Carried.opens what
  | _, _ => []
/-- What comes out of it with an answer. -/
def Call.takes : {α : Type} → Call α → α → List (UInt32 × Open)
  | _, @Call.nextJob _ _ _ _ _ _, job => Carried.opens job
  | _, @Call.reports .., l | _, @Call.endBox .., l => l.flatMap Carried.opens
  | _, @Call.poll .., letter => Carried.opens letter
  | _, _, _ => []
/-- Whether a call is about the line at all. What did not get into an inbox never lay there. -/
def Call.lines : {α : Type} → Call α → α → Option Bool
  | _, @Call.hand .., _ | _, @Call.report .., _ | _, @Call.rest .., _ => some true
  | _, @Call.nextJob .., _ | _, @Call.reports .., _ | _, @Call.poll .., _ | _, @Call.endBox .., _ => some false
  | _, @Call.post .., n => if n == 0 then some true else none
  | _, _, _ => none

variable {k g : Kernel}
theorem is_within (h : k.within g) {fd : UInt32} {p : Open → Bool} (m : k.is fd p = true) : g.is fd p = true := by
  unfold Kernel.is at *
  cases e : k fd with
  | none => simp [e] at m
  | some o => rw [h fd o e]; simpa [e] using m
theorem mine {fd : UInt32} {p : Open → Bool} (m : k.is fd p = true) : k fd ≠ none := by
  intro e; simp [Kernel.is, e] at m

theorem fits_within (h : k.within g) {l : List (UInt32 × Open)} (m : k.fitsAll l = true) : g.fitsAll l = true := by
  simp only [Kernel.fitsAll, Bool.and_eq_true, List.all_eq_true] at m ⊢
  exact ⟨m.1, fun x n => is_within h (m.2 x n)⟩
theorem may_within {α : Type} (c : Call α) (h : k.within g) (m : may k c = true) : may g c = true := by
  cases c <;> first
    | (simp only [may.eq_def] at m ⊢; exact fits_within h m)
    -- A task that rests: what it waits for goes with it.
    | (rename_i fd _ box _ what; simp only [may.eq_def, Bool.and_eq_true] at m ⊢
       refine ⟨⟨fits_within h m.1.1, ?_⟩, ?_⟩
       · cases fd <;> simp only [Option.all_none, Option.all_some, Bool.and_eq_true] at m ⊢; exact ⟨is_within h m.1.2.1, m.1.2.2⟩
       · cases box <;> simp only [Option.all_none, Option.all_some, Bool.and_eq_true] at m ⊢; exact ⟨is_within h m.2.1, m.2.2⟩)
    -- Starting a program: its errors can go to a pipe of ours, or not.
    | (rename_i errors; cases errors <;> simp only [may.eq_def, Bool.and_eq_true, Option.all_none, Option.all_some] at m ⊢
       · exact ⟨⟨⟨m.1.1.1, is_within h m.1.1.2⟩, is_within h m.1.2⟩, m.2⟩
       · exact ⟨⟨⟨m.1.1.1, is_within h m.1.1.2⟩, is_within h m.1.2⟩, is_within h m.2⟩)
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
theorem after_within {α : Type} (c : Call α) (a : α) {g' : Kernel} (h : k.within g) (m : may k c = true) (own : c.lines a = none) (e : after g c a = some g') :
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
  case hand | report | nextJob | reports | rest | poll | endBox => simp [Call.lines] at own
  case post =>
    have no : (a == 0) = false := by cases q : a == 0 <;> simp [Call.lines, q] at own ⊢
    simp only [after.eq_def, no, Bool.false_eq_true, ite_false, Option.some.injEq] at e ⊢; subst e
    exact ⟨_, rfl, .same⟩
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
  {α : Type 1}
  talk : Talk α
  has : Kernel
  post : α → Kernel → Prop
def Side.good (s : Side) : Prop := s.talk.safe s.has s.post

/-- What the table knows of what lies in the line: just what was said of it. -/
def Kernel.setAll (g : Kernel) (l : List (UInt32 × Open)) : Kernel := fun fd => match l.lookup fd with | some o => some o | none => g fd

/-- All are safe by themselves, nobody holds what another one holds, and all of it is there. **What lies in the line is held by nobody**,
and it is still what it was. -/
structure Apart (l : Nat → Side) (line : List (UInt32 × Open)) (g : Kernel) : Prop where
  safe : ∀ i, (l i).talk.safe (l i).has (l i).post
  within : ∀ i, (l i).has.within g
  apart : ∀ i j fd, i ≠ j → (l i).has fd ≠ none → (l j).has fd = none
  once : (line.map (·.1)).Nodup
  lies : ∀ x ∈ line, g x.1 = some x.2
  nobody : ∀ i, ∀ x ∈ line, (l i).has x.1 = none

/-- One of them goes on. -/
def next (l : Nat → Side) (i : Nat) (t : Talk (l i).α) (k : Kernel) : Nat → Side :=
  fun j => if j = i then { talk := t, has := k, post := (l i).post } else l j
/-- Any one of them makes its next call, and Linux answers, by the table for all of the process. What comes out of the line is something
that lies in it. This is all that is believed of the line. -/
inductive Next' (l : Nat → Side) (line : List (UInt32 × Open)) (g : Kernel) : (Nat → Side) → List (UInt32 × Open) → Kernel → Prop
  | ok {β : Type} (i : Nat) (c : Call β) (n : Except UInt32 β → Talk (l i).α) (a : β) (g' k' : Kernel) (q : (l i).talk = .call c n)
      (own : c.lines a = none) (e : after g c a = some g') (e' : after (l i).has c a = some k') :
      Next' l line g (next l i (n (.ok a)) k') line g'
  | give {β : Type} (i : Nat) (c : Call β) (n : Except UInt32 β → Talk (l i).α) (a : β) (k' : Kernel) (q : (l i).talk = .call c n)
      (own : c.lines a = some true) (e' : after (l i).has c a = some k') :
      Next' l line g (next l i (n (.ok a)) k') (c.gives ++ line) (g.setAll c.gives)
  | take {β : Type} (i : Nat) (c : Call β) (n : Except UInt32 β → Talk (l i).α) (a : β) (k' : Kernel) (rest : List (UInt32 × Open))
      (q : (l i).talk = .call c n) (own : c.lines a = some false) (from_ : line.Perm (c.takes a ++ rest)) (e' : after (l i).has c a = some k') :
      Next' l line g (next l i (n (.ok a)) k') rest g
  | error {β : Type} (i : Nat) (c : Call β) (n : Except UInt32 β → Talk (l i).α) (e : UInt32) (q : (l i).talk = .call c n) :
      Next' l line g (next l i (n (.error e)) (failed (l i).has c e)) line (failed g c e)

theorem Apart.step {l : Nat → Side} {line : List (UInt32 × Open)} {i : Nat} {t : Talk (l i).α} {k' g' : Kernel} (h : Apart l line g)
    (s : Step (l i).has g k' g') (safe : t.safe k' (l i).post) : Apart (next l i t k') line g' where
  safe j := by
    show Side.good (if j = i then _ else l j)
    split
    · exact safe
    · exact h.safe j
  within j := by
    by_cases e : j = i <;> simp only [next, e, ite_true, ite_false]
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
    by_cases ea : a = i <;> by_cases eb : b = i <;> simp only [next, ea, eb, ite_true, ite_false] at x ⊢
    · exact absurd (ea.trans eb.symm) ne
    · cases q : (l b).has fd with
      | none => rfl
      | some o => exact absurd (key b eb (by simp [q])) x
    · exact key a ea x
    · exact h.apart a b fd ne x
  once := h.once
  lies x m := by
    rcases s x.1 with ⟨_, b⟩ | ⟨_, b | b⟩
    · rw [b]; exact h.lies x m
    · exact absurd (h.nobody i x m) b
    · rw [h.lies x m] at b; cases b
  nobody j x m := by
    by_cases e : j = i <;> simp only [next, e, ite_true, ite_false]
    · rcases s x.1 with ⟨a, _⟩ | ⟨_, b | b⟩
      · rw [a]; exact h.nobody i x m
      · exact absurd (h.nobody i x m) b
      · rw [h.lies x m] at b; cases b
    · exact h.nobody j x m

theorem lookup_some {l : List (UInt32 × Open)} {fd : UInt32} {o : Open} (e : l.lookup fd = some o) : (fd, o) ∈ l := by
  induction l with
  | nil => cases e
  | cons x l ih =>
    obtain ⟨y, p⟩ := x
    by_cases q : fd = y
    · subst q; simp at e; subst e; exact .head _
    · rw [List.lookup_cons, beq_eq_false_iff_ne.2 q] at e; exact .tail _ (ih e)
theorem lookup_mem {l : List (UInt32 × Open)} (once : (l.map (·.1)).Nodup) {x : UInt32 × Open} (m : x ∈ l) : l.lookup x.1 = some x.2 := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    simp only [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.1 m with rfl | m
    · rw [List.lookup_cons, beq_self_eq_true]
    · have : x.1 ≠ y.1 := fun e => once.1 (e ▸ List.mem_map_of_mem m)
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact ih once.2 m
theorem lookup_none {l : List (UInt32 × Open)} {fd : UInt32} (no : fd ∉ l.map (·.1)) : l.lookup fd = none := by
  cases e : l.lookup fd with
  | none => rfl
  | some o => exact absurd (List.mem_map_of_mem (f := (·.1)) (lookup_some e)) no

/-- What one gets out of the line. -/
theorem giveAll_some {l : List (UInt32 × Open)} {k k' : Kernel} (e : k.giveAll l = some k') :
    (l.map (·.1)).Nodup ∧ (∀ x ∈ l, k x.1 = none ∧ k' x.1 = some x.2) ∧ ∀ fd, fd ∉ l.map (·.1) → k' fd = k fd := by
  induction l generalizing k with
  | nil => cases e; simp
  | cons x l ih =>
    obtain ⟨k₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨free, rfl⟩ : k x.1 = none ∧ k₁ = k.set x.1 (some x.2) := by
      unfold Kernel.give at e₁; split at e₁
      · next n => cases e₁; exact ⟨Option.isNone_iff_eq_none.1 n, rfl⟩
      · cases e₁
    obtain ⟨once, all, others⟩ := ih e₂
    have new : x.1 ∉ l.map (·.1) := fun m => by
      obtain ⟨y, m, q⟩ := List.mem_map.1 m
      have := (all y m).1; rw [q] at this; simp [Kernel.set] at this
    refine ⟨List.nodup_cons.2 ⟨new, once⟩, fun y m => ?_, fun fd no => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨free, by rw [others _ new]; simp [Kernel.set]⟩
      · have ne : y.1 ≠ x.1 := fun q => new (q ▸ List.mem_map_of_mem m)
        have := all y m; simpa [Kernel.set, ne] using this
    · simp only [List.map_cons, List.mem_cons, not_or] at no
      rw [others fd no.2]; simp [Kernel.set, no.1]
theorem giveAll_free {l : List (UInt32 × Open)} {k : Kernel} (once : (l.map (·.1)).Nodup) (free : ∀ x ∈ l, k x.1 = none) : ∃ k', k.giveAll l = some k' := by
  induction l generalizing k with
  | nil => exact ⟨k, rfl⟩
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at once
    have : k.give x.1 x.2 = some (k.set x.1 (some x.2)) := by simp [Kernel.give, free x (.head _)]
    simp only [Kernel.giveAll, this, Option.bind_some]
    exact ih once.2 fun y m => by
      have ne : y.1 ≠ x.1 := fun q => once.1 (q ▸ List.mem_map_of_mem m)
      simpa [Kernel.set, ne] using free y (.tail _ m)

theorem Apart.give {l : Nat → Side} {line : List (UInt32 × Open)} (h : Apart l line g) (i : Nat) {what : List (UInt32 × Open)}
    {t : Talk (l i).α} (m : (l i).has.fitsAll what = true) (safe : t.safe ((l i).has.without what) (l i).post) :
    Apart (next l i t ((l i).has.without what)) (what ++ line) (g.setAll what) := by
  simp only [Kernel.fitsAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at m
  have mine_ : ∀ x ∈ what, (l i).has x.1 ≠ none := fun x n => mine (m.2 x n)
  have other : ∀ j, j ≠ i → ∀ x ∈ what, (l j).has x.1 = none := fun j e x n => h.apart i j _ (Ne.symm e) (mine_ x n)
  have still {fd} (no : fd ∉ what.map (·.1)) : g.setAll what fd = g fd := by simp [Kernel.setAll, lookup_none no]
  exact {
    safe := fun j => by
      show Side.good (if j = i then _ else l j)
      split
      · exact safe
      · exact h.safe j
    within := fun j => by
      by_cases e : j = i <;> simp only [next, e, ite_true, ite_false]
      · intro fd o q
        unfold Kernel.without at q; split at q
        · cases q
        · next no => rw [still no]; exact h.within i _ _ q
      · intro fd o q
        have no : fd ∉ what.map (·.1) := fun n => by
          obtain ⟨x, m', rfl⟩ := List.mem_map.1 n; rw [other j e x m'] at q; cases q
        rw [still no]; exact h.within j _ _ q
    apart := fun a b fd ne x => by
      have less : ∀ {fd}, ((l i).has.without what) fd ≠ none → (l i).has fd ≠ none := fun {fd} x => by
        unfold Kernel.without at x; split at x
        · exact absurd rfl x
        · exact x
      by_cases ea : a = i <;> by_cases eb : b = i <;> simp only [next, ea, eb, ite_true, ite_false] at x ⊢
      · exact absurd (ea.trans eb.symm) ne
      · exact h.apart i b fd (Ne.symm eb) (less x)
      · have := h.apart a i fd ea x
        unfold Kernel.without; split
        · rfl
        · exact this
      · exact h.apart a b fd ne x
    once := by
      rw [List.map_append, List.nodup_append]
      refine ⟨m.1, h.once, fun a n b n' e => ?_⟩
      obtain ⟨x, p, rfl⟩ := List.mem_map.1 n; obtain ⟨y, p', q⟩ := List.mem_map.1 n'
      exact mine_ x p (by rw [e, ← q]; exact h.nobody i y p')
    lies := fun x n => by
      rcases List.mem_append.1 n with n | n
      · simp [Kernel.setAll, lookup_mem m.1 n]
      · rw [still]
        · exact h.lies x n
        · intro n'; obtain ⟨y, n', e⟩ := List.mem_map.1 n'
          exact mine_ y n' (e ▸ h.nobody i x n)
    nobody := fun j x n => by
      by_cases e : j = i <;> simp only [next, e, ite_true, ite_false]
      · unfold Kernel.without; split
        · rfl
        · next no => rcases List.mem_append.1 n with n | n
                     · exact absurd (List.mem_map_of_mem n) no
                     · exact h.nobody i x n
      · rcases List.mem_append.1 n with n | n
        · exact other j e x n
        · exact h.nobody j x n }

theorem Apart.take {l : Nat → Side} {line what rest : List (UInt32 × Open)} (h : Apart l line g) (i : Nat)
    {t : Talk (l i).α} {k' : Kernel} (p : line.Perm (what ++ rest)) (e : (l i).has.giveAll what = some k') (safe : t.safe k' (l i).post) :
    Apart (next l i t k') rest g := by
  obtain ⟨_, got, others⟩ := giveAll_some e
  have once := (p.map (·.1)).nodup_iff.1 h.once
  rw [List.map_append, List.nodup_append] at once
  have here {x} (n : x ∈ what) : x ∈ line := p.mem_iff.2 (List.mem_append_left _ n)
  have there {x} (n : x ∈ rest) : x ∈ line := p.mem_iff.2 (List.mem_append_right _ n)
  exact {
    safe := fun j => by
      show Side.good (if j = i then _ else l j)
      split
      · exact safe
      · exact h.safe j
    within := fun j => by
      by_cases e : j = i <;> simp only [next, e, ite_true, ite_false]
      · intro fd o q
        by_cases n : fd ∈ what.map (·.1)
        · obtain ⟨x, p, rfl⟩ := List.mem_map.1 n
          rw [(got x p).2] at q; cases q; exact h.lies x (here p)
        · rw [others fd n] at q; exact h.within i _ _ q
      · exact h.within j
    apart := fun a b fd ne x => by
      have key : ∀ j, j ≠ i → (l j).has fd ≠ none → k' fd = none := fun j e q => by
        rw [others fd fun n => by obtain ⟨y, p, rfl⟩ := List.mem_map.1 n; exact q (h.nobody j y (here p))]
        exact h.apart j i fd e q
      by_cases ea : a = i <;> by_cases eb : b = i <;> simp only [next, ea, eb, ite_true, ite_false] at x ⊢
      · exact absurd (ea.trans eb.symm) ne
      · cases q : (l b).has fd with
        | none => rfl
        | some o => exact absurd (key b eb (by simp [q])) x
      · exact key a ea x
      · exact h.apart a b fd ne x
    once := once.2.1
    lies := fun x n => h.lies x (there n)
    nobody := fun j x n => by
      by_cases e : j = i <;> simp only [next, e, ite_true, ite_false]
      · rw [others _ fun n' => once.2.2 _ n' _ (List.mem_map_of_mem n) rfl]; exact h.nobody i x (there n)
      · exact h.nobody j x (there n) }

/-- Whatever comes out of the line, whoever gets it has reckoned with it: it holds nothing with that number. -/
theorem Apart.comes {l : Nat → Side} {line rest : List (UInt32 × Open)} (h : Apart l line g) (i : Nat) {β : Type} {c : Call β} {a : β}
    (own : c.lines a = some false) (p : line.Perm (c.takes a ++ rest)) : ∃ k', after (l i).has c a = some k' := by
  have once := (p.map (·.1)).nodup_iff.1 h.once
  rw [List.map_append, List.nodup_append] at once
  have := giveAll_free (k := (l i).has) once.1 fun x n => h.nobody i x (p.mem_iff.2 (List.mem_append_left _ n))
  cases c <;> simp only [Call.lines, reduceCtorEq, Option.some.injEq, Bool.true_eq_false] at own <;> first | exact this | (split at own <;> cases own)

/-- **Whichever thread goes next, and whatever Linux answers: all stay safe, and nobody touches what is another's or lies in the line.** -/
theorem Apart.next {l l' : Nat → Side} {line line' : List (UInt32 × Open)} {g' : Kernel} (h : Apart l line g) (n : Next' l line g l' line' g') :
    Apart l' line' g' := by
  cases n with
  | ok i c next a _ k' q own e e' =>
    have s := h.safe i; rw [q] at s
    obtain ⟨k₂, e₂, st⟩ := after_within c a (h.within i) s.1 own e
    rw [e'] at e₂; cases e₂
    exact h.step st (s.2.1 a k' e')
  | give i c next a k' q own e' =>
    have s := h.safe i; rw [q] at s
    have s' := s.2.1 a k' e'
    cases c <;> simp only [Call.lines, reduceCtorEq, Option.some.injEq, Bool.false_eq_true] at own
    case post =>
      have yes : (a == 0) = true := by cases q : a == 0 <;> simp [q] at own ⊢
      simp only [after.eq_def, yes, ite_true, Option.some.injEq] at e'; subst e'; exact h.give i (by simpa only [may.eq_def] using s.1) s'
    case rest =>
      have m := s.1; simp only [may.eq_def, Bool.and_eq_true] at m
      simp only [after.eq_def, Option.some.injEq] at e'; subst e'; exact h.give i m.1.1 s'
    all_goals
      (simp only [after.eq_def, Option.some.injEq] at e'; subst e'; exact h.give i (by simpa only [may.eq_def] using s.1) s')
  | take i c next a k' rest q own p e' =>
    have s := h.safe i; rw [q] at s
    have s' := s.2.1 a k' e'
    cases c <;> simp only [Call.lines, reduceCtorEq, Option.some.injEq, Bool.true_eq_false] at own
    case post => split at own <;> cases own
    all_goals (simp only [after.eq_def] at e'; exact h.take i p e' s')
  | error i c next n q =>
    have s := h.safe i; rw [q] at s
    exact h.step (failed_within c n (h.within i) s.1) (s.2.2 n)
/-- And the call that comes next is one that the process may make. -/
theorem Apart.may {l : Nat → Side} {line : List (UInt32 × Open)} (h : Apart l line g) (i : Nat) {β : Type} (c : Call β) (next : Except UInt32 β → Talk (l i).α)
    (q : (l i).talk = .call c next) : Linux.may g c = true := by
  have s := h.safe i; rw [q] at s; exact may_within c (h.within i) s.1

/-- Any number of calls, by whoever comes next. -/
inductive Runs : (Nat → Side) → List (UInt32 × Open) → Kernel → (Nat → Side) → List (UInt32 × Open) → Kernel → Prop
  | none {l line g} : Runs l line g l line g
  | more {l line g l₁ line₁ g₁ l₂ line₂ g₂} (runs : Runs l line g l₁ line₁ g₁) (next : Next' l₁ line₁ g₁ l₂ line₂ g₂) : Runs l line g l₂ line₂ g₂

/-- **Threads that are safe by themselves, beginning with nothing open, are safe together, however long they run and whatever they hand
to each other.** -/
theorem Runs.apart {l l' : Nat → Side} {line : List (UInt32 × Open)} {g : Kernel} (r : Runs l [] .empty l' line g) (nothing : ∀ i, (l i).has = .empty)
    (safe : ∀ i, (l i).talk.safe .empty (l i).post) : Apart l' line g := by
  have begin_ : Apart l [] .empty :=
    ⟨fun i => (nothing i).symm ▸ safe i, fun i fd o x => (by rw [nothing] at x; cases x), fun i _ fd _ x => absurd (by rw [nothing]; rfl) x,
      .nil, fun _ m => (nomatch m), fun _ _ m => (nomatch m)⟩
  clear nothing safe
  generalize Kernel.empty = e at r begin_
  generalize ([] : List (UInt32 × Open)) = f at r begin_
  induction r with
  | none => exact begin_
  | more _ next ih => exact ih.next next

end Tsunagi.Linux
