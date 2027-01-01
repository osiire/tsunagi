import Tsunagi.Run.Machine
import Tsunagi.Linux.Data
import Tsunagi.Linux.Threads
/-! **What one may rely on, for every program that the checker accepts, and for every answer of Linux
that the table in `Tsunagi/Linux/Spec.lean` allows:**

- Every system call is one that we may make: never on a closed descriptor or on that of someone else,
  never in the wrong state, and never one that would stop the other tasks by waiting.
- Everything that is open belongs to exactly one task, or to the server. So nothing leaks.
  When the program is over, only epoll and the bell are open.

- On each connection, Linux takes just what the program gave to `send`: all of it, in order, nothing twice and
  nothing in between. What it has not taken yet is in the connection, and the next `send` has to wait for it.

The theorems are `Machine.step_safe` for each step, `Prog.safe` for a whole run, and `Prog.data` for the bytes. -/

variable {T : Types}
namespace Tsunagi.Core
open Linux

/-! ## Something is true of all that is open -/

/-- What is true of a thing is true of it under a type that says less. -/
def Mono (φ : Res → Handle → Prop) : Prop := ∀ r r' h, r.le r' = true → φ r h → φ r' h

theorem Holds.mono {bases : List Res} {k : Kernel} : Mono (Holds bases k) := by
  intro r r' h le ⟨o, ho, tr, w⟩
  refine ⟨o, ho, ?_, w⟩
  by_cases e : r = r'
  · exact e ▸ tr
  · have : r' = .handle ∧ r.closable = true := by simpa [Res.le, e] using le
    obtain ⟨rfl, own⟩ := this
    cases r with
    | base t => exact Thing.closable_of own tr
    | own => simp [Res.closable] at own

def Ty.all (φ : Res → Handle → Prop) : (t : Ty) → t.den T → Prop
  | .val _, _ => True
  | .res r, a => φ r (r.thing a)
  | .duty _ _, _ => True

section
variable {φ : Res → Handle → Prop} (mono : Mono φ)

theorem Env.all_cons {x : String} {t : Ty} {Γ : Ctx} (a : t.den T) (e : Env T Γ) :
    Env.all (Γ := (x, t) :: Γ) φ (a, e) ↔ t.all φ a ∧ e.all φ := by
  cases t <;> simp [Env.all, Ty.all]

include mono in
theorem Get.all : {Γ Γ' : Ctx} → {x : String} → {t : Ty} → (g : Get Γ x t Γ') → (e : Env T Γ) → e.all φ →
    t.all φ (g.run e).1 ∧ (g.run e).2.all φ
  | _, _, _, _, .val, (_, _), h | _, _, _, _, .duty, (_, _), h => ⟨trivial, h⟩
  | _, _, _, _, .res le, (a, _), h => ⟨by simpa [Get.run, Ty.all, Res.thing_pass] using mono _ _ _ le h.1, h.2⟩
  | (_, .val _) :: _, _, _, _, .skip _ g, (_, rest), h | (_, .duty _ _) :: _, _, _, _, .skip _ g, (_, rest), h => Get.all g rest h
  | (_, .res _) :: _, _, _, _, .skip _ g, (_, rest), h =>
    have := Get.all g rest h.2; ⟨this.1, h.1, this.2⟩

include mono in
theorem Take.all : {Γ needs rest : Ctx} → (t : Take Γ needs rest) → (e : Env T Γ) → e.all φ →
    (t.run e).1.all φ ∧ (t.run e).2.all φ
  | _, _, _, .done, _, h => ⟨trivial, h⟩
  | _, _, _, .var _ g more, e, h => by
    have a := g.all mono e h
    have b := more.all _ a.2
    exact ⟨(Env.all_cons _ _).2 ⟨a.1, b.1⟩, b.2⟩
  | _, _, _, .lit _ more, e, h => more.all e h

include mono in
theorem Fits.all : {Γ needs : Ctx} → (f : Fits Γ needs) → (e : Env T Γ) → e.all φ → (f.run e).all φ
  | _, _, .done _, _, _ => trivial
  | _, _, .more g fits, e, h => by
    have a := g.all mono e h
    exact (Env.all_cons _ _).2 ⟨a.1, fits.all _ a.2⟩
  | _, _, .same, _, h => h
  | _, _, .keep fits, (a, e), h => (Env.all_cons _ _).2 ⟨((Env.all_cons a e).1 h).1, fits.all e ((Env.all_cons a e).1 h).2⟩
  | _, _, .drop fits, (_, e), h => fits.all e h

theorem Env.all_join : {Γ Δ : Ctx} → (a : Env T Γ) → (b : Env T Δ) → a.all φ → b.all φ → (a.join b).all φ
  | [], _, _, _, _, h => h
  | (_, .val _) :: _, _, (_, rest), b, h, h' | (_, .duty _ _) :: _, _, (_, rest), b, h, h' => all_join rest b h h'
  | (_, .res _) :: _, _, (_, rest), b, h, h' => ⟨h.1, all_join rest b h.2 h'⟩

theorem Env.all_rename (f : String → String) : {Γ : Ctx} → (a : Env T Γ) → a.all φ → (a.rename f).all φ
  | [], _, _ => trivial
  | (_, .val _) :: _, (_, rest), h | (_, .duty _ _) :: _, (_, rest), h => all_rename f rest h
  | (_, .res _) :: _, (_, rest), h => ⟨h.1, all_rename f rest h.2⟩
end

/-- If their descriptors did not change, all is still true. -/
theorem Env.all_same {bases : List Res} {k k' : Kernel} : {Γ : Ctx} → (e : Env T Γ) → e.all (Holds bases k) →
    (∀ fd ∈ e.fds, k' fd = k fd) → e.all (Holds bases k')
  | [], _, _, _ => trivial
  | (_, .val _) :: _, (_, rest), h, s | (_, .duty _ _) :: _, (_, rest), h, s => all_same rest h s
  | (_, .res _) :: _, (_, rest), ⟨⟨o, ho, tr, w⟩, h⟩, s =>
    ⟨⟨o, (s _ (by simp [Env.fds, Env.handles])).trans ho, tr, w⟩,
      all_same rest h fun fd m => s fd (by simp only [Env.fds, Env.handles, List.map_cons]; exact .tail _ m)⟩

theorem Env.all_open {bases : List Res} {k : Kernel} : {Γ : Ctx} → (e : Env T Γ) → e.all (Holds bases k) →
    ∀ fd ∈ e.fds, k fd ≠ none
  | [], _, _, _, m => by cases m
  | (_, .val _) :: _, (_, rest), h, fd, m | (_, .duty _ _) :: _, (_, rest), h, fd, m => all_open rest h fd m
  | (_, .res _) :: _, (_, rest), ⟨⟨o, ho, _⟩, h⟩, fd, m => by
    simp only [Env.fds, Env.handles, List.map_cons, List.mem_cons] at m
    rcases m with rfl | m
    · simp [ho]
    · exact all_open rest h fd m

theorem Env.fds_noRes {Γ : Ctx} (h : Γ.noRes = true) (e : Env T Γ) : e.fds = [] := by
  simp [Env.fds, Env.handles_noRes h]

theorem Env.all_noRes {φ : Res → Handle → Prop} : {Γ : Ctx} → Γ.noRes = true → (e : Env T Γ) → e.all φ
  | [], _, _ => trivial
  | (_, .val _) :: _, h, (_, rest) => by
    simp only [Ctx.noRes, List.all_cons, Ty.isOpen, Bool.not_false, Bool.true_and] at h; exact all_noRes h rest
  | (_, .res _) :: _, h, _ | (_, .duty _ _) :: _, h, _ => by simp [Ctx.noRes, Ty.isOpen] at h

theorem Env.all_nil {φ : Res → Handle → Prop} : {Γ : Ctx} → (e : Env T Γ) → e.fds = [] → e.all φ
  | [], _, _ => trivial
  | (_, .val _) :: _, (_, rest), h | (_, .duty _ _) :: _, (_, rest), h => all_nil rest h
  | (_, .res _) :: _, _, h => by simp [Env.fds, Env.handles] at h

/-! ## Tasks -/
variable {P : Prog T}

def Stack.fds : {s : Sig} → Stack P s → List UInt32
  | _, .bottom | _, .job .. | _, .alone .. => []
  | _, .push _ _ rest _ _ below => rest.fds ++ below.fds
def Stack.all (φ : Res → Handle → Prop) : {s : Sig} → Stack P s → Prop
  | _, .bottom | _, .job .. | _, .alone .. => True
  | _, .push _ _ rest _ _ below => rest.all φ ∧ below.all φ

def At.fds (a : At P) : List UInt32 := a.env.fds ++ a.stack.fds
def At.all (φ : Res → Handle → Prop) (a : At P) : Prop := a.env.all φ ∧ a.stack.all φ

/-- Whoever called a part without exits, and all their callers, left nothing open. -/
theorem Stack.empty : {s : Sig} → (st : Stack P s) → s.outs.isEmpty = true → st.fds = []
  | _, .bottom, _ | _, .job .., _ | _, .alone .., _ => rfl
  | _, .push _ block rest same whole below, h => by
    simp only [Stack.fds, List.append_eq_nil_iff]
    exact ⟨Env.fds_noRes (block.closed (Bool.or_eq_true_iff.2 (.inl (same ▸ h)))) rest, below.empty (whole h)⟩

theorem Stack.all_same {bases : List Res} {k k' : Kernel} : {s : Sig} → (st : Stack P s) → st.all (Holds bases k) →
    (∀ fd ∈ st.fds, k' fd = k fd) → st.all (Holds bases k')
  | _, .bottom, _, _ | _, .job .., _, _ | _, .alone .., _, _ => trivial
  | _, .push _ _ rest _ _ below, h, s =>
    ⟨rest.all_same h.1 fun fd m => s fd (List.mem_append_left _ m), below.all_same h.2 fun fd m => s fd (List.mem_append_right _ m)⟩
theorem Stack.all_open {bases : List Res} {k : Kernel} : {s : Sig} → (st : Stack P s) → st.all (Holds bases k) →
    ∀ fd ∈ st.fds, k fd ≠ none
  | _, .bottom, _, _, m | _, .job .., _, _, m | _, .alone .., _, _, m => by cases m
  | _, .push _ _ rest _ _ below, h, fd, m => by
    rcases List.mem_append.1 m with m | m
    · exact rest.all_open h.1 fd m
    · exact below.all_open h.2 fd m

theorem Stack.all_nil {φ : Res → Handle → Prop} : {s : Sig} → (st : Stack P s) → st.fds = [] → st.all φ
  | _, .bottom, _ | _, .job .., _ | _, .alone .., _ => trivial
  | _, .push _ _ rest _ _ below, h => by
    simp only [Stack.fds, List.append_eq_nil_iff] at h
    exact ⟨rest.all_nil h.1, below.all_nil h.2⟩

theorem At.all_same {bases : List Res} {k k' : Kernel} (a : At P) (h : a.all (Holds bases k))
    (s : ∀ fd ∈ a.fds, k' fd = k fd) : a.all (Holds bases k') :=
  ⟨a.env.all_same h.1 fun fd m => s fd (List.mem_append_left _ m), a.stack.all_same h.2 fun fd m => s fd (List.mem_append_right _ m)⟩
theorem At.all_open {bases : List Res} {k : Kernel} (a : At P) (h : a.all (Holds bases k)) :
    ∀ fd ∈ a.fds, k fd ≠ none := fun fd m => by
  rcases List.mem_append.1 m with m | m
  · exact a.env.all_open h.1 fd m
  · exact a.stack.all_open h.2 fd m

section
variable {part : Fin P.world.sigs.size} {Γ : Ctx}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
    (stack : Stack P P.world.sigs[part]) (d : Did T block.sig)

theorem Did.go_fds : (d.go block rest stack).fds.Perm (d.env.fds ++ (rest.fds ++ stack.fds)) := by
  have := (block.next d.outcome).fits.handles ((d.env.rename block.name).join rest)
  rw [Env.handles_join, Env.handles_rename, ← Env.renameJoin_eq] at this
  have := (this.map (·.fd)).append_right stack.fds
  rw [List.map_append, List.append_assoc] at this
  exact this

theorem Did.go_all {φ : Res → Handle → Prop} (mono : Mono φ) (h : d.env.all φ) (r : rest.all φ) (s : stack.all φ) :
    (d.go block rest stack).all φ :=
  ⟨Fits.all mono _ _ (Env.renameJoin_eq _ _ _ ▸ Env.all_join _ _ (Env.all_rename _ _ h) r), s⟩
end

/-- Whoever comes back holds what it gives and what was left. A thread that is done with its job holds just what it reports. -/
theorem Stack.leave_good {φ : Res → Handle → Prop} (mono : Mono φ) : {s : Sig} → (st : Stack P s) → (d : Did T s) →
    d.env.all φ → st.all φ → match st.leave d with
      | .inl a => a.fds.Perm (d.env.fds ++ st.fds) ∧ a.all φ
      | .inr (some r) => r.did.env.fds = d.env.fds ++ st.fds ∧ r.did.env.all φ
      | .inr none => d.env.fds ++ st.fds = []
  | _, .bottom, d, _, _ => d.outcome.elim0
  | _, .job _ part _, d, h, _ => ⟨(List.append_nil _).symm, h⟩
  | _, .alone _ plain, d, _, _ => by
    show d.env.fds ++ [] = []
    rw [List.append_nil]; exact Env.fds_noRes (List.all_eq_true.1 plain _ (List.get_mem _ _)) _
  | _, .push _ block rest same _ below, d, h, h' => by
    subst same; exact ⟨d.go_fds block rest below, d.go_all block rest below mono h h'.1 h'.2⟩

/-! What is open in a task that goes to another thread. All of this is so for what it has here and for what those keep who have called it. -/

theorem Stack.handles_fds : {s : Sig} → (st : Stack P s) → st.handles.map (·.fd) = st.fds
  | _, .bottom | _, .job .. | _, .alone .. => rfl
  | _, .push _ _ rest _ _ below => by simp only [Stack.handles, Stack.fds, List.map_append, below.handles_fds]; rfl
theorem Stack.opens_fds : {s : Sig} → (st : Stack P s) → st.opens.map (·.1) = st.fds
  | _, .bottom | _, .job .. | _, .alone .. => rfl
  | _, .push _ _ rest _ _ below => by simp only [Stack.opens, Stack.fds, List.map_append, below.opens_fds, Env.opens_fds]
theorem Stack.arrived_fds : {s : Sig} → (st : Stack P s) → st.arrived.fds = st.fds
  | _, .bottom | _, .job .. | _, .alone .. => rfl
  | _, .push _ _ rest _ _ below => by simp only [Stack.arrived, Stack.fds, below.arrived_fds, Env.arrived_fds]
theorem Stack.arrived_all {k : Kernel} : {s : Sig} → (st : Stack P s) → st.goes = true → (∀ x ∈ st.opens, k x.1 = some x.2) → st.arrived.all (Holds P.world.bases k)
  | _, .bottom, _, _ | _, .job .., _, _ | _, .alone .., _, _ => trivial
  | _, .push _ _ rest _ _ below, g, h => by
    have g := Bool.and_eq_true_iff.1 g
    exact ⟨Env.arrived_all g.1 rest fun x m => h x (List.mem_append_left _ m), below.arrived_all g.2 fun x m => h x (List.mem_append_right _ m)⟩
theorem Stack.opens_fit {k k' : Kernel} : {s : Sig} → (st : Stack P s) → st.goes = true → st.all (Holds P.world.bases k) →
    (∀ fd ∈ st.fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → ∀ x ∈ st.opens, k'.is x.1 (·.fits x.2) = true
  | _, .bottom, _, _, _, _, m | _, .job .., _, _, _, _, m | _, .alone .., _, _, _, _, m => nomatch m
  | _, .push _ _ rest _ _ below, g, h, s, x, m => by
    have g := Bool.and_eq_true_iff.1 g
    rcases List.mem_append.1 m with m | m
    · exact Env.opens_fit g.1 rest h.1 (fun fd m => s fd (List.mem_append_left _ m)) x m
    · exact below.opens_fit g.2 h.2 (fun fd m => s fd (List.mem_append_right _ m)) x m
theorem Stack.portable {k : Kernel} : {s : Sig} → (st : Stack P s) → st.goes = true → st.all (Holds P.world.bases k) →
    ∀ h ∈ st.handles, ∃ o, k h.fd = some o ∧ o.watched = h.known ∧ o.phase.portable = true
  | _, .bottom, _, _, _, m | _, .job .., _, _, _, m | _, .alone .., _, _, _, m => nomatch m
  | _, .push _ _ rest _ _ below, g, h, x, m => by
    have g := Bool.and_eq_true_iff.1 g
    rcases List.mem_append.1 m with m | m
    · exact Env.portable g.1 rest h.1 x m
    · exact below.portable g.2 h.2 x m

/-- What goes away: its handles, how it is to be, and what is so because it can go. -/
structure Leaves (k : Kernel) (fds : List UInt32) (handles : List Handle) (opens : List (UInt32 × Open)) : Prop where
  same : handles.map (·.fd) = fds
  same' : opens.map (·.1) = fds
  portable : ∀ h ∈ handles, ∃ o, k h.fd = some o ∧ o.watched = h.known ∧ o.phase.portable = true
  fit : ∀ k' : Kernel, (∀ fd ∈ fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → ∀ x ∈ opens, k'.is x.1 (·.fits x.2) = true
theorem Env.leaves {bases : List Res} {k : Kernel} {Γ : Ctx} (goes : Γ.goes bases = true) (e : Env T Γ) (all : e.all (Holds bases k)) :
    Leaves k e.fds e.handles (e.opens bases) := ⟨rfl, Env.opens_fds e, Env.portable goes e all, fun _ s => Env.opens_fit goes e all s⟩
theorem At.leaves {k : Kernel} (a : At P) (goes : a.goes = true) (all : a.all (Holds P.world.bases k)) : Leaves k a.fds a.handles a.opens := by
  have g := Bool.and_eq_true_iff.1 goes
  refine ⟨?_, ?_, fun h m => ?_, fun k' s x m => ?_⟩
  · simp only [At.handles, At.fds, List.map_append, a.stack.handles_fds]; rfl
  · simp only [At.opens, At.fds, List.map_append, a.stack.opens_fds, Env.opens_fds]
  · rcases List.mem_append.1 m with m | m
    · exact Env.portable g.1 a.env all.1 h m
    · exact a.stack.portable g.2 all.2 h m
  · rcases List.mem_append.1 m with m | m
    · exact Env.opens_fit g.1 a.env all.1 (fun fd m => s fd (List.mem_append_left _ m)) x m
    · exact a.stack.opens_fit g.2 all.2 (fun fd m => s fd (List.mem_append_right _ m)) x m
/-- And whoever gets it has it. -/
theorem At.arrived_good {k : Kernel} (a : At P) (goes : a.goes = true) (h : ∀ x ∈ a.opens, k x.1 = some x.2) :
    a.arrived.all (Holds P.world.bases k) ∧ a.arrived.fds = a.opens.map (·.1) := by
  have g := Bool.and_eq_true_iff.1 goes
  refine ⟨⟨Env.arrived_all g.1 a.env fun x m => h x (List.mem_append_left _ m), a.stack.arrived_all g.2 fun x m => h x (List.mem_append_right _ m)⟩, ?_⟩
  simp only [At.arrived, At.fds, At.opens, List.map_append, a.stack.arrived_fds, a.stack.opens_fds, Env.arrived_fds, Env.opens_fds]

/-! ## One node -/

/-- What is open is there in both, so two tasks after the same change hold the same. -/
theorem only_one {k k' : Kernel} {old new new' : List UInt32} (p : ∀ fd ∈ new, k' fd ≠ none) (d : Changed k old k' new)
    (p' : ∀ fd ∈ new', k' fd ≠ none) (d' : Changed k old k' new') (fd : UInt32) : fd ∈ new ↔ fd ∈ new' := by
  have sub {new new' : List UInt32} (p : ∀ fd ∈ new, k' fd ≠ none) (d : Changed k old k' new) (d' : Changed k old k' new')
      (m : fd ∈ new) : fd ∈ new' := Classical.byContradiction fun n => by
    have there := p fd m
    by_cases q : fd ∈ old
    · exact there (d'.closed fd q n)
    · exact there ((d'.others fd q n).trans ((d.opened fd m).resolve_left q))
  exact ⟨sub p d d', sub p' d' d⟩

section
variable {k k' : Kernel} {old old' new new' : List UInt32}
theorem Changed.perm (c : Changed k old k' new) (a : old.Perm old') (b : new.Perm new') : Changed k old' k' new' :=
  ⟨b.nodup_iff.1 c.once, fun fd m n => c.closed fd (a.mem_iff.2 m) (mt b.mem_iff.1 n),
    fun fd m => (c.opened fd (b.mem_iff.2 m)).imp_left a.mem_iff.1,
    fun fd m n => c.others fd (mt a.mem_iff.1 m) (mt b.mem_iff.1 n)⟩

/-- What an operation does not take is not touched by it. -/
theorem Changed.apart {rest : List UInt32} (c : Changed k old k' new) (once : (old ++ rest).Nodup)
    (there : ∀ fd ∈ rest, k fd ≠ none) (fd : UInt32) (m : fd ∈ rest) : fd ∉ old ∧ fd ∉ new := by
  have no : fd ∉ old := fun n => (List.nodup_append.1 once).2.2 fd n fd m rfl
  exact ⟨no, fun n => (c.opened fd n).elim no (there fd m)⟩

theorem Changed.frame {rest : List UInt32} (c : Changed k old k' new) (once : (old ++ rest).Nodup)
    (there : ∀ fd ∈ rest, k fd ≠ none) : Changed k (old ++ rest) k' (new ++ rest) where
  once := List.nodup_append.2 ⟨c.once, (List.nodup_append.1 once).2.1, fun a m b n e =>
    (c.apart once there b n).2 (e ▸ m)⟩
  closed fd m n := by
    simp only [List.mem_append, not_or] at m n
    exact c.closed fd (m.resolve_right n.2) n.1
  opened fd m := by
    simp only [List.mem_append] at m ⊢
    rcases m with m | m
    · exact (c.opened fd m).imp_left .inl
    · exact .inl (.inr m)
  others fd m n := by
    simp only [List.mem_append, not_or] at m n
    exact c.others fd m.1 n.1
end

abbrev Prog.bases (P : Prog T) : List Res := P.world.states.map (·.base)

def At.good (k : Kernel) (old : List UInt32) (k' : Kernel) (a : At P) : Prop :=
  a.all (Holds P.bases k') ∧ Changed k old k' a.fds

/-- **Whatever comes back to a task that waits, it has that and what it had kept, and all of it is as its types say.** Much may have
happened until then, but not to what it has kept. -/
def Back {A : Type u} (at_ : A → At P) (k : Kernel) (held : List UInt32) (back : Report P → Option A) : Prop :=
  ∀ r a, back r = some a → ∀ k', (∀ fd ∈ held, k' fd = k fd) → r.did.env.all (Holds P.bases k') →
    (at_ a).all (Holds P.bases k') ∧ (at_ a).fds.Perm (r.did.env.fds ++ held)

theorem Back.live {k : Kernel} {held : List UInt32} {part : Fin P.world.sigs.size} {back : Did T P.world.sigs[part] → Live P}
    (h : Back id k held (Report.give part fun d => (back d).at)) : Back Live.at k held (Report.give part back) := fun r a e => by
  refine h r a.at ?_
  unfold Report.give at e ⊢
  split <;> rename_i q
  · rw [dite_eq_left q] at e; cases e; rfl
  · rw [dite_eq_right q] at e; cases e

/-- **Whoever gets a letter has what is in it and what it had kept.** -/
def Gets {A : Type u} (at_ : A → At P) (k : Kernel) (held : List UInt32) {Γ : Ctx} (got : Env T Γ → A) : Prop :=
  ∀ it k', (∀ fd ∈ held, k' fd = k fd) → it.all (Holds P.bases k') → (at_ (got it)).all (Holds P.bases k') ∧ (at_ (got it)).fds.Perm (it.fds ++ held)
theorem Queue.keep_fds : (q : Queue) → (e : Env T q.gives) → (q.keep e).fds = e.fds
  | ⟨.val _, _⟩, _ | ⟨.res _, _⟩, _ | ⟨.duty .., _⟩, _ => rfl
theorem Queue.keep_all {φ : Res → Handle → Prop} : (q : Queue) → (e : Env T q.gives) → e.all φ → (q.keep e).all φ
  | ⟨.val _, _⟩, _, _ => trivial
  | ⟨.res _, _⟩, _, h | ⟨.duty .., _⟩, _, h => h
theorem Letter.goes (l : Letter P) : (P.world.queues[l.queue].gives).goes P.bases = true := Ctx.goes_cons.2 ⟨Ty.goes_of_lies l.lies, rfl⟩
theorem Letter.give_good {A : Type u} {queue : Fin P.world.queues.length} {got : Env T P.world.queues[queue].gives → A} {l : Letter P} {a : A} (e : l.give queue got = some a)
    {k : Kernel} (h : ∀ x ∈ Carried.opens l, k x.1 = some x.2) : ∃ it, a = got it ∧ it.all (Holds P.bases k) ∧ it.fds = (Carried.opens l).map (·.1) := by
  have goes := l.goes
  obtain ⟨q, lies, what⟩ := l
  unfold Letter.give at e; split at e
  · next q' =>
    cases e; dsimp only at q'; subst q'
    exact ⟨_, rfl, Env.arrived_all goes what h, (Env.arrived_fds what).trans (Env.opens_fds what).symm⟩
  · cases e

def Turn.good (busy : Bool) (k : Kernel) (old : List UInt32) (k' : Kernel) : Turn P (At P) → Prop
  | .go a => a.good k old k'
  | .wait _ ready timeout => ready.good k old k' ∧ timeout.good k old k'
  | .rest fd _ self => k' = k ∧ (∀ x, fd = some x → x.1 ∈ old ∧ k.is x.1 (·.phase.watchable) = true) ∧ ∀ a, self = some a → a.all (Holds P.bases k) ∧ a.fds.Perm old
  | .count a => ∀ n, (a n).good k old k'
  | .serve listener _ connection err => busy = false ∧ listener.known = true ∧
      (∀ why, (err why).good k old k' ∧ listener.fd ∈ (err why).fds) ∧
      Holds P.bases k' .listener listener ∧
      ∀ c, (connection c).fds = [c.fd] ∧ ∀ k, Holds P.bases k .connection c → (connection c).all (Holds P.bases k)
  | .finish => old = [] ∧ k' = k
  | .report r => k' = k ∧ old.Perm r.did.env.fds ∧ r.did.env.all (Holds P.bases k)


  | .apart job back here => k' = k ∧ (here.all (Holds P.bases k) ∧ old.Perm here.fds) ∧
      ∃ held, old.Perm (job.env.fds ++ held) ∧ job.env.all (Holds P.bases k) ∧ Back id k held (Report.give job.part back)
  | .openBox q _ back => k' = k ∧ ∀ box to, (back box to).fds.Perm (box.fd :: old) ∧
      ∀ k', (∀ fd ∈ old, k' fd = k fd) → Holds P.bases k' (.base (.inbox q)) box → (back box to).all (Holds P.bases k')
  | .closeBox box a => k' = k ∧ old.Perm (box.fd :: a.fds) ∧ k.is box.fd (·.phase == .inbox) = true ∧ a.all (Holds P.bases k)
  | .post _ what ok full gone => k' = k ∧ ∃ held, old.Perm (what.what.fds ++ held) ∧ what.what.all (Holds P.bases k) ∧
      (∀ k', (∀ fd ∈ held, k' fd = k fd) → ok.all (Holds P.bases k') ∧ ok.fds.Perm held) ∧
      ∀ k', (∀ fd ∈ held, k' fd = k fd) → (∀ fd ∈ what.what.fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) →
        (full.all (Holds P.bases k') ∧ full.fds.Perm old) ∧ gone.all (Holds P.bases k') ∧ gone.fds.Perm old
  | .receive box _ got late self => k' = k ∧ (box.fd ∈ old ∧ k.is box.fd (·.phase == .inbox) = true) ∧ Gets id k old got ∧
      (∀ x, late = some x → x.2.all (Holds P.bases k) ∧ x.2.fds.Perm old) ∧ ∀ a, self = some a → a.all (Holds P.bases k) ∧ a.fds.Perm old
  -- epoll may know something that it did not know before.
  | .when_ _ got ready reads self => (Changed k old k' old ∧ ∀ fd ∈ old, k' fd ≠ none) ∧ (∀ d, (got d).all (Holds P.bases k') ∧ (got d).fds.Perm old) ∧
      (∀ a, ready = some a → a.all (Holds P.bases k') ∧ a.fds.Perm old) ∧ (∀ fd, reads = some fd → fd ∈ old ∧ k'.is fd (·.phase.watchable) = true) ∧
      ∀ a, self = some a → a.all (Holds P.bases k') ∧ a.fds.Perm old
  | .spawn new here => k' = k ∧ old.Perm (new.fds ++ here.fds) ∧ new.all (Holds P.bases k) ∧ here.all (Holds P.bases k)
  | .exit _ => True

theorem Holds.own {bases : List Res} {i : Nat} {b : Res} (at_ : bases[i]? = some b) (own : b.isOwn = false) {k : Kernel}
    {v : Option Val} {h : Handle} : Holds bases k (.own i v) h ↔ Holds bases k b h := by
  have : ∀ o, Res.true bases (.own i v) o = Res.true bases b o := by
    intro o; cases b <;> simp_all [Res.true, Res.isOwn]
  simp [Holds, this]

theorem State.make_all {bases : List Res} (k : Kernel) : (s : State) → (i : Nat) → bases[i]? = some s.base →
    (e : Env T (s.making i).needs) → e.all (Holds bases k) → (s.make i e).env.all (Holds bases k)
  | ⟨_, _, none, own⟩, _, at_, (_, _), h => ⟨(Holds.own at_ own).2 h.1, trivial⟩
  | ⟨_, _, some _, own⟩, _, at_, (_, _, _), h => ⟨(Holds.own at_ own).2 h.1, trivial⟩
theorem State.open_all {bases : List Res} (k : Kernel) : (s : State) → (i : Nat) → bases[i]? = some s.base →
    (e : Env T (s.opening i).needs) → e.all (Holds bases k) → (s.open i e).env.all (Holds bases k)
  | ⟨_, base, none, own⟩, _, at_, (a, _), h => ⟨Eq.mpr (congrArg (Holds bases k base) (base.thing_ofHandle (T := T) own a)) ((Holds.own at_ own).1 h.1), trivial⟩
  | ⟨_, base, some _, own⟩, _, at_, ((a, _), _), h => ⟨Eq.mpr (congrArg (Holds bases k base) (base.thing_ofHandle (T := T) own a)) ((Holds.own at_ own).1 h.1), trivial⟩

/-- Whatever other threads have made of the cells, only values come from there. -/
theorem Shared.run_safe (all : Shared P) (f : Fn T) (slots : Slots P.world.cells f.cells) (e : Env T f.sig.needs) {k : Kernel} {post : Did T f.sig × Shared P → Kernel → Prop}
    (h : ∀ x, post x k) : (all.run f slots e).safe k post := by
  obtain ⟨cells, common⟩ := all
  simp only [Shared.run]
  cases Shared.place common slots with
  | none => exact h _
  | some => exact ⟨rfl, fun _ _ e => by cases e; exact h _, fun _ => h _⟩

/-- What comes back from a wait for both is what was there, and what the cells gave. -/
theorem Did.beside_all {needs : Ctx} {r : Res} {more : List (String × Ctx)} {a : r.den T} {φ : Res → Handle → Prop} : (outs : List (String × Ctx)) → (i : Fin outs.length) → (e : Env T (outs.get i).2) →
    ((Did.beside (needs := needs) (r := r) (more := more) a outs i e).env.all φ ↔ φ r (r.thing a) ∧ e.all φ)
  | _ :: _, ⟨0, _⟩, _ => .rfl
  | _ :: outs, ⟨i + 1, p⟩, e => Did.beside_all outs ⟨i, Nat.lt_of_succ_lt_succ p⟩ e
theorem Did.beside_fds {needs : Ctx} {r : Res} {more : List (String × Ctx)} {a : r.den T} : (outs : List (String × Ctx)) → (i : Fin outs.length) → (e : Env T (outs.get i).2) →
    (Did.beside (needs := needs) (r := r) (more := more) a outs i e).env.fds = (r.thing a).fd :: e.fds
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: outs, ⟨i + 1, p⟩, e => Did.beside_fds outs ⟨i, Nat.lt_of_succ_lt_succ p⟩ e
theorem Res.waits_watchable {bases : List Res} {r : Res} (c : r.waits bases = Bool.true) {o : Open} (h : r.true bases o = Bool.true) : o.phase.watchable = Bool.true := by
  cases r with
  | base t => exact Thing.watchable_of c h
  | own i v =>
    simp only [Res.waits] at c; simp only [Res.true] at h
    split at c
    · next q => rw [q] at h; exact Thing.watchable_of c h
    · cases c
theorem Res.true_watched {bases : List Res} {r : Res} {o : Open} (h : r.true bases o = Bool.true) : r.true bases { o with watched := Bool.true } = Bool.true := by
  cases r with
  | base t => exact tr_watched h
  | own i v =>
    simp only [Res.true] at h ⊢
    split at h
    · exact tr_watched h
    · cases h
theorem Did.past_all {needs : Ctx} {c : String × Ty} {more : List (String × Ctx)} {φ : Res → Handle → Prop} (d : Did T ⟨needs, more⟩) : (outs : List (String × Ctx)) → ((d.past (c := c) outs).env.all φ ↔ d.env.all φ)
  | [] => .rfl
  | _ :: outs => Did.past_all d outs
theorem Did.past_fds {needs : Ctx} {c : String × Ty} {more : List (String × Ctx)} (d : Did T ⟨needs, more⟩) : (outs : List (String × Ctx)) → (d.past (c := c) outs).env.fds = d.env.fds
  | [] => rfl
  | _ :: outs => Did.past_fds d outs

theorem At.node_safe {k : Kernel} {epoll : Option UInt32} (kind : ∀ fd, epoll = some fd → ∃ e, k fd = some e ∧ e.phase = .epoll)
    (all : Shared P) (id : Nat) (busy : Bool) {part : Fin P.world.sigs.size} {Γ : Ctx}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
    (stack : Stack P P.world.sigs[part]) {s : Sig} (op : Op P.world (P.world.homes part) s) (e : Env T s.needs)
    (same : s = block.sig) (whole : op.wholeTask = true → P.world.sigs[part].outs.isEmpty = true)
    (closed : (s.outs.isEmpty || op.forks) = true → block.rest.noRes = true)
    (h : e.all (Holds P.bases k)) (r : rest.all (Holds P.bases k)) (st : stack.all (Holds P.bases k))
    (once : (e.fds ++ (rest.fds ++ stack.fds)).Nodup)
    {self : At P} (me : self.all (Holds P.bases k) ∧ self.fds.Perm (e.fds ++ (rest.fds ++ stack.fds))) :
    (At.turn.node epoll id busy all self block rest stack op e same whole).safe k
      fun out k' => out.2.good busy k (e.fds ++ (rest.fds ++ stack.fds)) k' := by
  have there : ∀ fd ∈ rest.fds ++ stack.fds, k fd ≠ none := fun fd m => by
    rcases List.mem_append.1 m with m | m
    · exact rest.all_open r fd m
    · exact stack.all_open st fd m
  -- What is not touched goes on as it was.
  have goes {k' : Kernel} (d : Did T s) (g : d.good P.bases k e.fds k') :
      ((same ▸ d : Did T block.sig).go block rest stack).good k (e.fds ++ (rest.fds ++ stack.fds)) k' := by
    subst same
    have keep fd (m : fd ∈ rest.fds ++ stack.fds) : k' fd = k fd :=
      have := g.2.apart once there fd m; g.2.others fd this.1 this.2
    exact ⟨d.go_all block rest stack Holds.mono g.1 (rest.all_same r fun fd m => keep fd (List.mem_append_left _ m))
        (stack.all_same st fun fd m => keep fd (List.mem_append_right _ m)),
      (g.2.frame once there).perm (.refl _) (d.go_fds block rest stack).symm⟩
  -- What comes back later.
  have comes (d : Did T s) {k' : Kernel} (keep : ∀ fd ∈ rest.fds ++ stack.fds, k' fd = k fd) (g : d.env.all (Holds P.bases k')) :
      ((same ▸ d : Did T block.sig).go block rest stack).all (Holds P.bases k') ∧
      ((same ▸ d : Did T block.sig).go block rest stack).fds.Perm (d.env.fds ++ (rest.fds ++ stack.fds)) := by
    subst same
    exact ⟨d.go_all block rest stack Holds.mono g (rest.all_same r fun fd m => keep fd (List.mem_append_left _ m))
      (stack.all_same st fun fd m => keep fd (List.mem_append_right _ m)), d.go_fds block rest stack⟩
  have alike (d : Did T s) : ((same ▸ d : Did T block.sig).go block rest stack).fds.Perm (d.env.fds ++ (rest.fds ++ stack.fds)) := by
    subst same; exact d.go_fds block rest stack
  have fine := (List.nodup_append.1 once).1
  have nothing (o : (s.outs.isEmpty || op.forks) = true) (w : op.wholeTask = true) : rest.fds = [] ∧ stack.fds = [] :=
    ⟨Env.fds_noRes (closed o) rest, stack.empty (whole w)⟩
  have base (i : Fin P.world.states.length) : P.bases[(i : Nat)]? = some P.world.states[i].base := by simp [Prog.bases]
  cases op with
  | act a =>
    simp only [At.turn.node, Talk.safe_bind]
    refine Talk.safe_mono (perform_safe kind id busy a e h fine) fun step k' g => ?_
    cases step with
    | did d => exact goes d g
    | wait _ ready timeout => exact ⟨goes ready g.1, goes timeout g.2⟩
    | rest fd _ =>
      obtain ⟨rfl, g⟩ := g
      exact ⟨rfl, fun x q => ⟨List.mem_append_left _ (g x q).1, (g x q).2⟩, fun a q => by cases q; exact me⟩
    | exit _ => trivial
    | finish =>
      obtain ⟨⟨o, w⟩, none, rfl⟩ := g
      have := nothing (by simp [o]) w
      exact ⟨by rw [none, this.1, this.2]; rfl, rfl⟩
    | count d => exact fun n => goes (d n) (g n)
    | serve listener most connection err =>
      obtain ⟨⟨f, w⟩, free, known, g, holds, conns⟩ := g
      have none := nothing (Bool.or_eq_true_iff.2 (.inr f)) w
      refine ⟨free, known, fun why => ⟨goes (err why) (g why).1, ?_⟩, holds, fun c => ?_⟩
      · exact (by subst same; exact ((err why).go_fds block rest stack).mem_iff.2 (List.mem_append_left _ ((g why).2 ▸ .head _)))
      · subst same
        refine ⟨?_, fun k' h => ?_⟩
        · have := (connection c).go_fds block rest stack
          rw [(conns c).1, none.1, none.2] at this
          exact List.perm_singleton.1 this
        · refine (connection c).go_all block rest stack Holds.mono ((conns c).2 _ h) ?_ ?_
          · exact Env.all_noRes (closed (Bool.or_eq_true_iff.2 (.inr f))) rest
          · exact stack.all_nil none.2
  | fn f slots =>
    have p := f.plain
    simp only [Sig.plain, Bool.and_eq_true, List.all_eq_true] at p
    have still (d : Did T f.sig) : d.good P.bases k e.fds k := by
      have := p.2 _ (List.get_mem f.sig.outs d.outcome)
      exact ⟨Env.all_noRes this _, by rw [Env.fds_noRes this, Env.fds_noRes p.1]; exact Changed.same k .nil⟩
    exact Talk.safe_bind.2 (all.run_safe f slots e fun _ => goes _ (still _))
  | when_ f slots =>
    have p := f.plain
    simp only [Sig.plain, Bool.and_eq_true, List.all_eq_true] at p
    have none_ : e.fds = [] := Env.fds_noRes p.1 _
    refine ⟨⟨Changed.same k once, fun fd m => self.all_open me.1 fd (me.2.mem_iff.2 m)⟩, fun d => ?_, fun _ q => (nomatch q), fun _ q => (nomatch q), fun a q => by cases q; exact me⟩
    have := p.2 _ (List.get_mem f.sig.outs d.outcome)
    have c := comes d (fun _ _ => rfl) (Env.all_noRes this _)
    rw [Env.fds_noRes this] at c; rw [none_]; exact c
  | whenRead f slots res can =>
    have p := f.plain
    simp only [Sig.plain, Bool.and_eq_true, List.all_eq_true] at p
    obtain ⟨a', e⟩ := e
    have whole_ := h
    obtain ⟨⟨o', ho, tr, w⟩, _⟩ := h
    have mine : Env.fds (Γ := (Sig.orRead f.sig res).needs) ((a', e) : Env T (Sig.orRead f.sig res).needs) = [(res.thing a').fd] := congrArg ((res.thing a').fd :: ·) (Env.fds_noRes p.1 _)
    have plain (d : Did T f.sig) : d.env.fds = [] ∧ ∀ k', d.env.all (Holds P.bases k') :=
      have := p.2 _ (List.get_mem f.sig.outs d.outcome); ⟨Env.fds_noRes this _, fun _ => Env.all_noRes this _⟩
    have ho : k (res.thing a').fd = some o' := ho
    cases epoll with
    | none =>
      have can := Res.waits_watchable can tr
      have at_ : (res.thing a').fd ∈ Env.fds (Γ := (Sig.orRead f.sig res).needs) ((a', e) : Env T (Sig.orRead f.sig res).needs) := by rw [mine]; exact .head _
      refine ⟨⟨Changed.same k once, fun fd m => self.all_open me.1 fd (me.2.mem_iff.2 m)⟩, fun d => ?_, fun _ q => (nomatch q),
        fun _ q => by cases q; exact ⟨List.mem_append_left _ at_, by show (k (res.thing a').fd).any _ = true; rw [ho]; exact can⟩, fun a q => by cases q; exact me⟩
      have g := comes (f.did res a' d) (fun _ _ => rfl) ((Did.beside_all ..).2 ⟨whole_.1, (plain d).2 _⟩)
      refine ⟨g.1, g.2.trans (.append_right _ (.of_eq ?_))⟩
      rw [mine]; rw [show (f.did res a' d).env.fds = _ from Did.beside_fds .., (plain d).1]
    | some epoll =>
    obtain ⟨_, he, ep⟩ := kind epoll rfl
    simp only [At.turn.node, Talk.safe_bind, Handle.watch, Call.safe_ask]
    refine ⟨watchable he ep ho w.1 (Res.waits_watchable can tr), fun r k' x => ?_, fun why => (goes _ ?_)⟩
    · simp only [after.eq_def, change_at ho, watches] at x
      cases x
      have c := Changed.one k (res.thing a').fd (some { o' with watched := true })
      rw [← mine] at c
      have keep : ∀ fd ∈ rest.fds ++ stack.fds, k.set (res.thing a').fd (some { o' with watched := true }) fd = k fd := fun fd m =>
        have := c.apart once there fd m; c.others fd this.1 this.2
      have now : Holds P.bases (k.set (res.thing a').fd (some { o' with watched := true })) res (res.thing (res.known a')) := by
        rw [Res.thing_known]; exact ⟨_, Kernel.set_same .., Res.true_watched tr, rfl, w.2⟩
      have same_ : (res.thing (res.known a')).fd = (res.thing a').fd := by rw [Res.thing_known]
      refine ⟨⟨c.frame once there, fun fd m => ?_⟩, fun d => ?_, fun _ q => ?_, fun _ q => (nomatch q), fun _ q => (nomatch q)⟩
      · rcases List.mem_append.1 m with m | m
        · rw [mine] at m; rw [List.mem_singleton.1 m, Kernel.set_same]; exact nofun
        · rw [keep fd m]; exact there fd m
      · have g := comes (f.did res (res.known a') d) keep ((Did.beside_all ..).2 ⟨now, (plain d).2 _⟩)
        refine ⟨g.1, g.2.trans (.append_right _ (.of_eq ?_))⟩
        rw [mine]; rw [show (f.did res (res.known a') d).env.fds = _ from Did.beside_fds .., (plain d).1, same_]
      · cases q
        have g := comes (f.ready res (res.known a')) keep ((Did.past_all ..).2 ⟨now, trivial⟩)
        refine ⟨g.1, g.2.trans (.append_right _ (.of_eq ?_))⟩
        rw [mine, ← same_]; exact Did.past_fds ..
    · exact good_same fine ((Did.past_fds ..).trans mine.symm) ((Did.past_all ..).2 ⟨whole_.1, trivial⟩)
  | call callee =>
    refine ⟨⟨Fits.all Holds.mono _ _ h, r, st⟩, ?_⟩
    exact (Changed.same k once).perm (.refl _)
      (((P.body callee).entry.fits.handles e).map (·.fd) |>.symm.append_right _)
  | apart callee goes_ ends =>
    refine ⟨rfl, ⟨⟨Fits.all Holds.mono _ _ h, r, st⟩, ?_⟩, rest.fds ++ stack.fds, .refl _, h, fun x a got k' keep g => ?_⟩
    · exact ((P.body callee).entry.fits.handles e).map (·.fd) |>.symm.append_right _
    · dsimp only at got
      unfold Report.give at got; split at got <;> cases got
      next q => obtain ⟨_, part, _, d⟩ := x; dsimp only at q; subst q; exact comes d keep g
  | make i mine =>
    exact (goes _ ⟨State.make_all k _ i (base i) e h, by
      have : (P.world.states[i].make i e).env.fds = e.fds := congrArg (List.map Handle.fd) (State.make_handles P.world.states[i] i e)
      rw [this]; exact Changed.same k fine⟩)
  | owe i mine =>
    have q := Owed.make_handles P.world.duties[i] i e
    exact (goes _ ⟨Env.all_nil _ (congrArg (List.map Handle.fd) q.1), by
      have : (P.world.duties[i].make i e).env.fds = e.fds := congrArg (List.map Handle.fd) (q.1.trans q.2.symm)
      rw [this]; exact Changed.same k fine⟩)
  | settle i mine =>
    have q := Owed.open_handles P.world.duties[i] i e
    exact (goes _ ⟨Env.all_nil _ (congrArg (List.map Handle.fd) q.1), by
      have : (P.world.duties[i].open i e).env.fds = e.fds := congrArg (List.map Handle.fd) (q.1.trans q.2.symm)
      rw [this]; exact Changed.same k fine⟩)
  | open_ i mine =>
    exact (goes _ ⟨State.open_all k _ i (base i) e h, by
      have : (P.world.states[i].open i e).env.fds = e.fds := congrArg (List.map Handle.fd) (State.open_handles P.world.states[i] i e)
      rw [this]; exact Changed.same k fine⟩)
  | openBox i =>
    exact ⟨rfl, fun box to => ⟨(alike ⟨(0 : Fin 1), box, to, ()⟩).trans (.refl _), fun k' s hb => (comes ⟨(0 : Fin 1), box, to, ()⟩ (fun fd m => s fd (List.mem_append_right _ m)) (by exact ⟨hb, trivial⟩)).1⟩⟩
  | closeBox i =>
    obtain ⟨box, _⟩ := e
    obtain ⟨⟨o, ho, tr, _⟩, _⟩ := h
    have c := comes ⟨(0 : Fin 1), ()⟩ (fun _ _ => rfl) trivial
    exact ⟨rfl, .cons _ c.2.symm, by simp only [Res.true, Thing.holds, Bool.and_eq_true] at tr; have ho : k box.fd = some o := ho; show (k box.fd).any _ = true; rw [ho]; exact tr.1, c.1⟩
  | post i lies =>
    obtain ⟨to, e⟩ := e
    simp only [At.turn.node]
    split
    · refine ⟨rfl, rest.fds ++ stack.fds, .refl _, h, fun k' keep => comes ⟨(0 : Fin 3), ()⟩ keep trivial, fun k' keep off => ?_⟩
      have a := Queue.keep_all P.world.queues[i] _ (Env.unknown_all e h off)
      have f := (Queue.keep_fds P.world.queues[i] e.unknown).trans (Env.unknown_fds e)
      have one := comes ⟨(1 : Fin 3), P.world.queues[i].keep e.unknown⟩ keep a
      have two := comes ⟨(2 : Fin 3), P.world.queues[i].keep e.unknown⟩ keep a
      exact ⟨⟨one.1, one.2.trans (.append_right _ (.of_eq f))⟩, two.1, two.2.trans (.append_right _ (.of_eq f))⟩
    · exact (goes ⟨(2 : Fin 3), P.world.queues[i].keep e⟩ ⟨Queue.keep_all _ _ h, by
        rw [show (⟨(2 : Fin 3), P.world.queues[i].keep e⟩ : Did T (P.world.queues[i].sending i)).env.fds = e.fds from Queue.keep_fds _ e]; exact Changed.same k (List.nodup_append.1 once).1⟩)
  | receive i =>
    obtain ⟨box, _⟩ := e
    obtain ⟨⟨o, ho, tr, w⟩, _⟩ := h
    have gets : Gets _root_.id k _ _ := fun it k' keep a => by
      have c := comes ⟨(0 : Fin 1), box, it⟩ (fun fd m => keep fd (.tail _ m)) ⟨⟨o, (keep _ (.head _)).trans ho, tr, w⟩, a⟩
      exact ⟨c.1, c.2.trans List.perm_middle.symm⟩
    refine ⟨rfl, ⟨.head _, ?_⟩, gets, (fun _ q => by cases q), fun a q => by cases q; exact me⟩
    simp only [Res.true, Thing.holds, Bool.and_eq_true] at tr; have ho : k box.fd = some o := ho; show (k box.fd).any _ = true; rw [ho]; exact tr.1
  | receiveBy i =>
    obtain ⟨box, deadline, _⟩ := e
    obtain ⟨⟨o, ho, tr, w⟩, _⟩ := h
    have gets : Gets _root_.id k _ _ := fun it k' keep a => by
      have c := comes ⟨(0 : Fin 2), box, it⟩ (fun fd m => keep fd (.tail _ m)) ⟨⟨o, (keep _ (.head _)).trans ho, tr, w⟩, a⟩
      exact ⟨c.1, c.2.trans List.perm_middle.symm⟩
    refine ⟨rfl, ⟨.head _, ?_⟩, gets,
      (fun _ q => by cases q; exact comes ⟨(1 : Fin 2), box, ()⟩ (fun _ _ => rfl) ⟨⟨o, ho, tr, w⟩, trivial⟩), fun a q => by cases q; exact me⟩
    simp only [Res.true, Thing.holds, Bool.and_eq_true] at tr; have ho : k box.fd = some o := ho; show (k box.fd).any _ = true; rw [ho]; exact tr.1
  | spawn callee plain =>
    have c := comes ⟨(0 : Fin 1), ()⟩ (fun _ _ => rfl) trivial
    have a : (Env.fds ((P.body callee).entry.fits.run e) ++ []).Perm e.fds := by rw [List.append_nil]; exact ((P.body callee).entry.fits.handles e).map (·.fd)
    exact ⟨rfl, (a.symm.append_right _).trans (c.2.symm.append_left _), ⟨Fits.all Holds.mono _ _ h, trivial⟩, c.1⟩

theorem At.turn_safe {k : Kernel} {epoll : Option UInt32} (kind : ∀ fd, epoll = some fd → ∃ e, k fd = some e ∧ e.phase = .epoll)
    (all : Shared P) (id : Nat) (busy : Bool) (a : At P) (h : a.all (Holds P.bases k)) (once : a.fds.Nodup) :
    (a.turn all epoll id busy).safe k fun out k' => out.2.good busy k a.fds k' := by
  match a with
  | ⟨part, .exit e, env, stack⟩ =>
    have g := stack.leave_good Holds.mono ⟨e, env⟩ h.1 h.2
    show Turn.good ..
    dsimp only
    split at g <;> rename_i q <;> simp only [q]
    · exact ⟨g.2, (Changed.same k once).perm (.refl _) g.1.symm⟩
    · exact ⟨rfl, by rw [g.1]; exact .refl _, g.2⟩
    · exact ⟨g, rfl⟩
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    have took := block.take.all Holds.mono env h.1
    have p : ((block.take.run env).1.fds ++ ((block.take.run env).2.fds ++ stack.fds)).Perm (At.fds ⟨part, .node i, env, stack⟩) := by
      have := ((block.take.handles env).map (·.fd)).append_right stack.fds
      rw [List.map_append, List.append_assoc] at this
      exact this
    refine Talk.safe_mono (At.node_safe kind all id busy block _ stack block.op _ rfl block.whole block.closed
      took.1 took.2 h.2 (p.nodup_iff.2 once) (self := ⟨part, .node i, env, stack⟩) ⟨h, p.symm⟩) fun out k' g => ?_
    match out, g with
    | (_, .go _), g => exact ⟨g.1, g.2.perm p (.refl _)⟩
    | (_, .wait ..), g => exact ⟨⟨g.1.1, g.1.2.perm p (.refl _)⟩, ⟨g.2.1, g.2.2.perm p (.refl _)⟩⟩
    | (_, .rest ..), g => exact ⟨g.1, fun x q => ⟨p.mem_iff.1 (g.2.1 x q).1, (g.2.1 x q).2⟩, fun a q => ⟨(g.2.2 a q).1, (g.2.2 a q).2.trans p⟩⟩
    | (_, .count _), g => exact fun n => ⟨(g n).1, (g n).2.perm p (.refl _)⟩
    | (_, .serve ..), g => exact ⟨g.1, g.2.1, fun why => ⟨⟨(g.2.2.1 why).1.1, (g.2.2.1 why).1.2.perm p (.refl _)⟩, (g.2.2.1 why).2⟩, g.2.2.2⟩
    | (_, .finish), g => exact ⟨by have := g.1; rw [this] at p; exact List.nil_perm.1 p, g.2⟩
    | (_, .report _), g => exact ⟨g.1, p.symm.trans g.2.1, g.2.2⟩
    | (_, .apart ..), ⟨same, ⟨ha, hp⟩, held, q, g⟩ => exact ⟨same, ⟨ha, p.symm.trans hp⟩, held, p.symm.trans q, g⟩

    | (_, .openBox ..), ⟨same, g⟩ => exact ⟨same, fun box to => ⟨(g box to).1.trans (p.cons _), fun k' s => (g box to).2 k' fun fd m => s fd (p.mem_iff.1 m)⟩⟩
    | (_, .closeBox ..), g => exact ⟨g.1, p.symm.trans g.2.1, g.2.2⟩
    | (_, .post ..), ⟨same, held, q, all, ok, back⟩ =>
      exact ⟨same, held, p.symm.trans q, all, ok, fun k' s o => have b := back k' s o; ⟨⟨b.1.1, b.1.2.trans p⟩, b.2.1, b.2.2.trans p⟩⟩
    | (_, .receive ..), g => exact ⟨g.1, ⟨p.mem_iff.1 g.2.1.1, g.2.1.2⟩, fun it k' s a => have c := g.2.2.1 it k' (fun fd m => s fd (p.mem_iff.1 m)) a; ⟨c.1, c.2.trans (p.append_left _)⟩, fun x q => ⟨(g.2.2.2.1 x q).1, (g.2.2.2.1 x q).2.trans p⟩, fun a q => ⟨(g.2.2.2.2 a q).1, (g.2.2.2.2 a q).2.trans p⟩⟩
    | (_, .when_ ..), g => exact ⟨⟨g.1.1.perm p p, fun fd m => g.1.2 fd (p.mem_iff.2 m)⟩, fun d => ⟨(g.2.1 d).1, (g.2.1 d).2.trans p⟩, fun a q => ⟨(g.2.2.1 a q).1, (g.2.2.1 a q).2.trans p⟩, fun fd q => ⟨p.mem_iff.1 (g.2.2.2.1 fd q).1, (g.2.2.2.1 fd q).2⟩, fun a q => ⟨(g.2.2.2.2 a q).1, (g.2.2.2.2 a q).2.trans p⟩⟩
    | (_, .spawn ..), g => exact ⟨g.1, p.symm.trans g.2.1, g.2.2⟩
    | (_, .exit _), _ => trivial

/-- What an outcome after a rest gives is what the task had there, or values. -/
theorem Op.rested_good {W : World T} {home : String} {s : Sig} (op : Op W home s) (e : Env T s.needs) (why : Why) {d : Did T s} (r : op.rested e why = some d)
    {φ : Res → Handle → Prop} (h : e.all φ) : d.env.all φ ∧ d.env.fds = e.fds := by
  have f_ (f : When T) (d : Did T f.sig) : d.env.fds = [] ∧ d.env.all φ := by
    have p := f.plain
    simp only [Sig.plain, Bool.and_eq_true, List.all_eq_true] at p
    have := p.2 _ (List.get_mem f.sig.outs d.outcome); exact ⟨Env.fds_noRes this _, Env.all_noRes this _⟩
  have n_ (f : When T) (e : Env T f.sig.needs) : e.fds = [] := by
    have p := f.plain
    simp only [Sig.plain, Bool.and_eq_true] at p; exact Env.fds_noRes p.1 _
  cases op with
  | act a =>
    cases a
    case wait =>
      obtain ⟨c, _⟩ := e
      cases why with
      | ready | late => cases r; exact ⟨⟨h.1, trivial⟩, rfl⟩
      | failed e =>
        cases r; cases e == 1 <;> exact ⟨⟨h.1, trivial⟩, rfl⟩
      | told => cases r
    case sleepUntil => cases why <;> cases r; exact ⟨trivial, rfl⟩
    all_goals cases r
  | receiveBy i => cases why <;> cases r; exact ⟨⟨h.1, trivial⟩, rfl⟩
  | when_ f =>
    cases why with
    | late => obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 (show (f.late e).map (·.2) = some d from r); exact ⟨(f_ f x.2).2, (f_ f x.2).1.trans (n_ f e).symm⟩
    | _ => cases r
  | whenRead f _ res =>
    obtain ⟨a, e⟩ := e
    have mine : Env.fds (Γ := (Sig.orRead f.sig res).needs) ((a, e) : Env T (Sig.orRead f.sig res).needs) = [(res.thing a).fd] := congrArg ((res.thing a).fd :: ·) (n_ f e)
    cases why with
    | ready | failed => cases r; exact ⟨(Did.past_all ..).2 ⟨h.1, trivial⟩, (Did.past_fds ..).trans mine.symm⟩
    | late =>
      obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 (show (f.late e).map (fun x => f.did res a x.2) = some d from r)
      refine ⟨(Did.beside_all ..).2 ⟨h.1, (f_ f x.2).2⟩, ?_⟩
      rw [mine]; exact (Did.beside_fds ..).trans (congrArg _ (f_ f x.2).1)
    | told => cases r
  | _ => cases r
/-- **Whatever reason is given, a task that goes on has all that it had.** -/
theorem At.resume_good (why : Why) (a : At P) {k : Kernel} (h : a.all (Holds P.bases k)) : (a.resume why).all (Holds P.bases k) ∧ (a.resume why).fds.Perm a.fds := by
  match a with
  | ⟨_, .exit _, _, _⟩ => exact ⟨h, .refl _⟩
  | ⟨part, .node i, env, stack⟩ =>
    have took := ((P.body part).block i).take.all Holds.mono env h.1
    have p : ((((P.body part).block i).take.run env).1.fds ++ ((((P.body part).block i).take.run env).2.fds ++ stack.fds)).Perm (At.fds ⟨part, .node i, env, stack⟩) := by
      have := ((((P.body part).block i).take.handles env).map (·.fd)).append_right stack.fds
      rw [List.map_append, List.append_assoc] at this
      exact this
    simp only [At.resume]; split
    · next d r =>
      have g := Op.rested_good _ _ why r took.1
      exact ⟨d.go_all _ _ stack Holds.mono g.1 took.2 h.2, (d.go_fds _ _ stack).trans (by rw [g.2]; exact p)⟩
    · exact ⟨h, .refl _⟩

/-! ## The whole machine -/

/-- To whom a descriptor belongs. -/
inductive Owner | epoll | bell | current | server | parked (id : Nat) | answer (id : Nat) deriving DecidableEq

/-- What is owned is just `l`. -/
def Has (mine : UInt32 → Prop) (l : List UInt32) : Prop := l.Nodup ∧ ∀ fd, mine fd ↔ fd ∈ l
theorem Has.move {mine mine' : UInt32 → Prop} {l : List UInt32} (h : Has mine l) (to : ∀ fd, mine' fd ↔ mine fd) : Has mine' l :=
  ⟨h.1, fun fd => (to fd).trans (h.2 fd)⟩

structure Server.good (k : Kernel) (mine : UInt32 → Prop) (s : Server P) : Prop where
  owns : ∀ how, Has mine (s.after_ how).at.fds ∧ (s.after_ how).at.all (Holds P.bases k)
  listener : Holds P.bases k .listener s.listener
  known : s.listener.known = true
  mine : mine s.listener.fd
  connection : ∀ c, (s.connection c).at.fds = [c.fd] ∧ ∀ k, Holds P.bases k .connection c → (s.connection c).at.all (Holds P.bases k)

/-- The inbox is one of the things that the task has, and with whatever comes it goes on with all of them. -/
def Wanted.good (k : Kernel) (held : List UInt32) : Wanted P → Prop
  | .letter box _ got => box ∈ held ∧ k.is box (·.phase == .inbox) = true ∧ Gets Live.at k held got
  | .cells _ got => ∀ d, (got d).at.all (Holds P.bases k) ∧ (got d).at.fds.Perm held
theorem Wanted.good_same {k k' : Kernel} {held : List UInt32} {w : Wanted P} (g : w.good k held) (same : ∀ fd ∈ held, k' fd = k fd) : w.good k' held := by
  cases w with
  | letter box _ got => exact ⟨g.1, by unfold Kernel.is; rw [same _ g.1]; exact g.2.1, fun it k₂ s a => g.2.2 it k₂ (fun fd m => (s fd m).trans (same fd m)) a⟩
  | cells _ got => exact fun d => ⟨(got d).at.all_same (g d).1 fun fd n => same fd ((g d).2.mem_iff.1 n), (g d).2⟩

/-- However the wait ends, a task that waits has the same. -/
def Parked.good (k : Kernel) (mine : UInt32 → Prop) (w : Parked P) : Prop :=
  ∃ held, Has mine held ∧ (∀ how a, w.go how = some a → a.at.all (Holds P.bases k) ∧ a.at.fds.Perm held) ∧ Back Live.at k held w.back ∧
    ∀ x, w.wants = some x → x.good k held

/-- What an owner has, and in what state. -/
def Machine.part (m : Machine P) (k : Kernel) (mine : UInt32 → Prop) : Owner → Prop
  | .current => True
  | .epoll => (∀ fd, mine fd ↔ m.epoll = some fd) ∧ ∀ fd, m.epoll = some fd → ∃ e, k fd = some e ∧ e.phase = .epoll
  | .bell => (∀ fd, mine fd ↔ m.role.bell = some fd) ∧ ∀ fd, m.role.bell = some fd → ∃ e, k fd = some e ∧ e.phase = .bell
  | .server => match m.server with | some s => s.good k mine | none => ∀ fd, ¬ mine fd
  | .parked id => match m.loop.tasks[id]? with | some w => id < m.id ∧ w.task.good k mine | none => ∀ fd, ¬ mine fd
  | .answer id => match m.answers[id]? with | some r => Has mine r.did.env.fds ∧ r.did.env.all (Holds P.bases k) | _ => ∀ fd, ¬ mine fd

/-- An owner whose things are as they were still has them. -/
theorem Machine.part_same {m : Machine P} {k k' : Kernel} {mine mine' : UInt32 → Prop} (x : Owner) (p : m.part k mine x)
    (to : ∀ fd, mine' fd ↔ mine fd) (same : ∀ fd, mine fd → k' fd = k fd) : m.part k' mine' x := by
  have none_ (h : ∀ fd, ¬ mine fd) (fd) : ¬ mine' fd := mt (to fd).1 (h fd)
  cases x with
  | current => trivial
  | epoll | bell =>
    refine ⟨fun fd => (to fd).trans (p.1 fd), fun fd r => ?_⟩
    obtain ⟨e, he, ep⟩ := p.2 fd r
    exact ⟨e, (same _ ((p.1 fd).2 r)).trans he, ep⟩
  | server =>
    simp only [Machine.part] at p ⊢
    split at p
    · obtain ⟨l, hl, r⟩ := p.listener
      exact ⟨fun why => ⟨(p.owns why).1.move to, At.all_same _ (p.owns why).2 fun fd n => same fd (((p.owns why).1.2 fd).2 n)⟩,
        ⟨l, (same _ p.mine).trans hl, r⟩, p.known, (to _).2 p.mine, p.connection⟩
    · exact none_ p
  | parked id =>
    simp only [Machine.part] at p ⊢
    split at p
    · obtain ⟨lt, held, has, go, back, wants⟩ := p
      have same fd (n : fd ∈ held) := same fd ((has.2 fd).2 n)
      exact ⟨lt, held, has.move to, fun how a e => ⟨a.at.all_same (go how a e).1 fun fd n => same fd ((go how a e).2.mem_iff.1 n), (go how a e).2⟩,
        fun r a e k'' s => back r a e k'' fun fd n => (s fd n).trans (same fd n), fun x e => Wanted.good_same (wants x e) same⟩
    · exact none_ p
  | answer id =>
    simp only [Machine.part] at p ⊢
    split at p
    · exact ⟨p.1.move to, Env.all_same _ p.2 fun fd n => same fd ((p.1.2 fd).2 n)⟩
    · exact none_ p

/-- All that is open belongs to someone, and the task that runs has `l`. -/
def Machine.Rest (m : Machine P) (k : Kernel) (l : List UInt32) : Prop :=
  ∃ o : UInt32 → Option Owner, (∀ fd, k fd = none ↔ o fd = none) ∧ Has (o · = some .current) l ∧ ∀ x, m.part k (o · = some x) x

/-- What is always true between two steps. -/
def Machine.Good (m : Machine P) (k : Kernel) : Prop :=
  match m.current with
  | none => m.Rest k []
  | some t => m.Rest k t.1.at.fds ∧ t.1.at.all (Holds P.bases k)

/-- What a step may lead to. -/
def Next.good (k : Kernel) : Next P → Prop
  | .go m => m.Good k
  -- Only epoll and the bell are open.
  | .over => ∃ epoll bell, ∀ fd, some fd ≠ epoll → some fd ≠ bell → k fd = none
  | .exit _ => True

/-! ### How things go from one owner to another -/

section
variable {m m' : Machine P} {k k' : Kernel} {l l' given : List UInt32}

theorem Machine.Rest.once (h : m.Rest k l) : l.Nodup := h.elim fun _ h => h.2.1.1
theorem Machine.Rest.there (h : m.Rest k l) : ∀ fd ∈ l, k fd ≠ none := fun fd n => by
  obtain ⟨o, total, mine, _⟩ := h
  exact mt (total fd).1 (by rw [(mine.2 fd).2 n]; simp)
theorem Machine.Rest.perm (h : m.Rest k l) (p : l.Perm l') : m.Rest k l' := by
  obtain ⟨o, total, mine, parts⟩ := h
  exact ⟨o, total, ⟨p.nodup_iff.1 mine.1, fun fd => (mine.2 fd).trans p.mem_iff⟩, parts⟩
/-- What nobody but the task that runs can see has changed. -/
theorem Machine.Rest.keep (h : m.Rest k l) (f : ∀ x mine, x ≠ .current → m.part k mine x → m'.part k mine x) : m'.Rest k l := by
  obtain ⟨o, total, mine, parts⟩ := h
  refine ⟨o, total, mine, fun x => ?_⟩
  by_cases q : x = .current
  · subst q; trivial
  · exact f x _ q (parts x)
theorem Machine.Rest.kind (h : m.Rest k l) : ∀ fd, m.epoll = some fd → ∃ e, k fd = some e ∧ e.phase = .epoll := h.elim fun _ h => (h.2.2 .epoll).2
theorem Machine.Rest.rings (h : m.Rest k l) {fd : UInt32} (r : m.role.bell = some fd) : ∃ e, k fd = some e ∧ e.phase = .bell :=
  h.elim fun _ h => (h.2.2 .bell).2 fd r
theorem Machine.Rest.serves (h : m.Rest k l) {s : Server P} (f : m.server = some s) : ∃ mine, s.good k mine := by
  obtain ⟨o, _, _, parts⟩ := h
  have := parts .server; simp only [Machine.part, f] at this; exact ⟨_, this⟩

theorem Machine.Rest.later (h : m.Rest k l) : Machine.Rest { m with id := m.id + 1 } k l := h.keep fun x mine _ p => by
  cases x with
  | parked i =>
    simp only [Machine.part] at p ⊢
    split at p
    · exact ⟨Nat.lt_succ_of_lt p.1, p.2⟩
    · exact p
  | _ => exact p

/-- Numbers of the server that say nothing of what is open. -/
theorem Machine.Rest.count {m : Machine P} {k : Kernel} {l : List UInt32} (h : m.Rest k l) {s s' : Server P}
    (f : m.server = some s) (li : s'.listener = s.listener) (c : s'.connection = s.connection) (r : s'.after_ = s.after_) :
    Machine.Rest { m with server := some s' } k l := h.keep fun x mine _ p => by
  cases x with
  | server =>
    simp only [Machine.part, f] at p
    exact ⟨by rw [r]; exact p.owns, li ▸ p.listener, li ▸ p.known, by rw [li]; exact p.mine, c ▸ p.connection⟩
  | _ => exact p

/-- The task that runs has changed something. -/
theorem Machine.Rest.change (h : m.Rest k l) (c : Changed k l k' l') (there : ∀ fd ∈ l', k' fd ≠ none) : m.Rest k' l' := by
  obtain ⟨o, total, mine, parts⟩ := h
  let o' : UInt32 → Option Owner := fun fd => if fd ∈ l' then some .current else if fd ∈ l then none else o fd
  have other {x : Owner} (ne : x ≠ .current) (fd) : (o' fd = some x ↔ o fd = some x) ∧ (o fd = some x → k' fd = k fd) := by
    by_cases hx : o fd = some x
    · have n : fd ∉ l := fun n => by have : o fd = some .current := (mine.2 fd).2 n; rw [hx] at this; exact ne (Option.some.inj this)
      have n' : fd ∉ l' := fun n' => by
        have := (total fd).1 ((c.opened fd n').resolve_left n); rw [hx] at this; cases this
      simp [o', n, n', hx, c.others fd n n']
    · refine ⟨⟨fun e => ?_, fun e => absurd e hx⟩, fun e => absurd e hx⟩
      dsimp only [o'] at e
      split at e
      · exact absurd (Option.some.inj e).symm ne
      · split at e
        · cases e
        · exact e
  refine ⟨o', fun fd => ?_, ⟨c.once, fun fd => ?_⟩, fun x => ?_⟩
  · dsimp only [o']
    split
    · next n => simp [there fd n]
    · next n =>
      split
      · next n' => simp [c.closed fd n' n]
      · next n' => rw [c.others fd n' n]; exact total fd
  · dsimp only [o']
    split
    · next n => simp [n]
    · next n =>
      split
      · simp [n]
      · next n' => simp [n, mt (mine.2 fd).1 n']
  · by_cases q : x = .current
    · subst q; trivial
    · exact Machine.part_same x (parts x) (fun fd => (other q fd).1) (fun fd => (other q fd).2)

/-- It gives something to `y`. -/
theorem Machine.Rest.give (h : m.Rest k (given ++ l)) (y : Owner) (ny : y ≠ .current)
    (others : ∀ x mine, x ≠ .current → x ≠ y → m.part k mine x → m'.part k mine x)
    (to : ∀ mine mine', m.part k mine y → (∀ fd, mine' fd ↔ mine fd ∨ fd ∈ given) → (∀ fd ∈ given, ¬ mine fd) → m'.part k mine' y) : m'.Rest k l := by
  obtain ⟨o, total, mine, parts⟩ := h
  have once := List.nodup_append.1 mine.1
  have cur fd (n : fd ∈ given) : o fd = some .current := (mine.2 fd).2 (List.mem_append_left _ n)
  refine ⟨fun fd => if fd ∈ given then some y else o fd, fun fd => ?_, ⟨once.2.1, fun fd => ?_⟩, fun x => ?_⟩
  · dsimp only; split
    · next n => simp [total fd, cur fd n]
    · exact total fd
  · dsimp only; split
    · next n => simpa [ny] using fun n' => once.2.2 fd n fd n' rfl
    · next n => rw [show o fd = some .current ↔ _ from mine.2 fd]; simp [n]
  · by_cases q : x = .current
    · subst q; trivial
    by_cases r : x = y
    · subst r
      refine to _ _ (parts x) (fun fd => ?_) fun fd n => by rw [cur fd n]; simpa using Ne.symm ny
      dsimp only; split
      · next n => simp [n]
      · next n => simp [n]
    · refine others x _ q r (Machine.part_same x (parts x) (fun fd => ?_) fun _ _ => rfl)
      dsimp only; split
      · next n => simp [cur fd n, Ne.symm r, Ne.symm q]
      · rfl

/-- It gets something from `y`. -/
theorem Machine.Rest.get (h : m.Rest k l) (y : Owner) (ny : y ≠ .current) {Q : List UInt32 → Prop}
    (from_ : ∀ mine, m.part k mine y → ∃ given, given.Nodup ∧ (∀ fd ∈ given, mine fd) ∧ Q given ∧
      ∀ mine', (∀ fd, mine' fd ↔ mine fd ∧ fd ∉ given) → m'.part k mine' y)
    (others : ∀ x mine, x ≠ .current → x ≠ y → m.part k mine x → m'.part k mine x) : ∃ given, Q given ∧ m'.Rest k (given ++ l) := by
  obtain ⟨o, total, mine, parts⟩ := h
  obtain ⟨given, once, was, q, to⟩ := from_ _ (parts y)
  refine ⟨given, q, fun fd => if fd ∈ given then some .current else o fd, fun fd => ?_, ⟨List.nodup_append.2 ⟨once, mine.1, fun a n b n' e => ?_⟩, fun fd => ?_⟩, fun x => ?_⟩
  · dsimp only; split
    · next n => simp [total fd, was fd n]
    · exact total fd
  · have a := was a n; have b := (mine.2 b).2 n'; subst e; rw [a] at b; exact ny (Option.some.inj b)
  · dsimp only; split
    · next n => simp [n]
    · next n => rw [show o fd = some .current ↔ _ from mine.2 fd]; simp [n]
  · by_cases q : x = .current
    · subst q; trivial
    by_cases r : x = y
    · subst r
      refine to _ fun fd => ?_
      dsimp only; split
      · next n => simp [n, Ne.symm q]
      · next n => simp [n]
    · refine others x _ q r (Machine.part_same x (parts x) (fun fd => ?_) fun _ _ => rfl)
      dsimp only; split
      · next n => simp [was fd n, Ne.symm r, Ne.symm q]
      · rfl

/-- It waits, or leaves something to a new task. -/
theorem Machine.Rest.park (h : m.Rest k (given ++ l)) (until_ : Nat) (w : Parked P)
    (go : ∀ how a, w.go how = some a → a.at.all (Holds P.bases k) ∧ a.at.fds.Perm given) (back : Back Live.at k given w.back)
    (wants : ∀ x, w.wants = some x → x.good k given := by intro _ e; cases e) :
    Machine.Rest { m with loop := m.loop.park m.id until_ w, id := m.id + 1 } k l := by
  have once := (List.nodup_append.1 h.once).1
  refine h.give (.parked m.id) (by simp) (fun x mine _ ne p => ?_) fun mine mine' p to _ => ?_
  · cases x with
    | parked i =>
      have ne : ¬ m.id = i := fun e => ne (by rw [e])
      simp only [Machine.part, Loop.park, Std.HashMap.getElem?_insert, beq_iff_eq, ne, ite_false] at p ⊢
      split at p
      · exact ⟨Nat.lt_succ_of_lt p.1, p.2⟩
      · exact p
    | _ => exact p
  · have none_ : ∀ fd, ¬ mine fd := by
      simp only [Machine.part] at p
      split at p
      · exact absurd p.1 (Nat.lt_irrefl _)
      · exact p
    simp only [Machine.part, Loop.park, Std.HashMap.getElem?_insert_self]
    exact ⟨Nat.lt_succ_self _, given, ⟨once, fun fd => by rw [to fd]; simp [none_ fd]⟩, go, back, wants⟩

/-- It goes on, with all that it had. -/
theorem Machine.Rest.wake (h : m.Rest k l) {n : Nat} {w : Waiting (Parked P)} (f : m.loop.tasks[n]? = some w) :
    ∃ held, ((∀ how a, w.task.go how = some a → a.at.all (Holds P.bases k) ∧ a.at.fds.Perm held) ∧ Back Live.at k held w.task.back ∧ ∀ x, w.task.wants = some x → x.good k held) ∧
      Machine.Rest { m with loop := (m.loop.wake n).2 } k (held ++ l) := by
  refine h.get (.parked n) (by simp) (fun mine p => ?_) fun x mine _ ne p => ?_
  · simp only [Machine.part, f] at p
    obtain ⟨_, held, has, g⟩ := p
    refine ⟨held, has.1, fun fd => (has.2 fd).2, g, fun mine' to => ?_⟩
    simp only [Machine.part, Loop.wake, Std.HashMap.getElem?_erase_self]
    exact fun fd q => ((to fd).1 q).2 ((has.2 fd).1 ((to fd).1 q).1)
  · cases x with
    | parked i =>
      have ne : n ≠ i := fun e => ne (by rw [e])
      simp only [Machine.part] at p ⊢
      rw [m.loop.wake_other ne]; exact p
    | _ => exact p

/-- What an answer brings lies there until somebody takes it. -/
theorem Machine.settle_safe {r : Report P} (h : m.Rest k (r.did.env.fds ++ l)) (all : r.did.env.all (Holds P.bases k)) (e : m.settle r = some m') :
    m'.Rest k l ∧ m'.current = m.current ∧ m'.role = m.role := by
  have once := (List.nodup_append.1 h.once).1
  obtain ⟨epoll, role, all_, loop, id, server, current, todo, knock, ears, told, answers, came⟩ := m
  simp only [Machine.settle] at e
  split at e <;> cases e
  next new =>
  refine ⟨h.give (.answer r.id) (by simp) (fun x mine _ ne p => ?_) fun mine mine' p to _ => ?_, rfl, rfl⟩
  · cases x with
    | answer i =>
      have ne : ¬ r.id = i := fun e => ne (by rw [e])
      simp only [Machine.part, Std.HashMap.getElem?_insert, beq_iff_eq, ne, ite_false] at p ⊢; exact p
    | _ => exact p
  · simp only [Machine.part, new] at p
    simp only [Machine.part, Std.HashMap.getElem?_insert_self]
    exact ⟨⟨once, fun fd => by rw [to fd]; simp [p fd]⟩, all⟩
/-- And whoever takes it has it. -/
theorem Machine.Rest.take (h : m.Rest k l) {id : Nat} {r : Report P} (f : m.answers[id]? = some r) :
    Machine.Rest { m with answers := m.answers.erase id } k (r.did.env.fds ++ l) ∧ r.did.env.all (Holds P.bases k) := by
  have ⟨given, ⟨e, all⟩, g⟩ := h.get (m' := { m with answers := m.answers.erase id }) (.answer id) (by simp)
    (Q := fun given => given = r.did.env.fds ∧ r.did.env.all (Holds P.bases k)) (fun mine p => by
      simp only [Machine.part, f] at p
      refine ⟨_, p.1.1, fun fd => (p.1.2 fd).2, ⟨rfl, p.2⟩, fun mine' to => ?_⟩
      simp only [Machine.part, Std.HashMap.getElem?_erase_self]
      exact fun fd q => ((to fd).1 q).2 ((p.1.2 fd).1 ((to fd).1 q).1)) fun x mine _ ne p => by
    cases x with
    | answer i =>
      have ne : ¬ id = i := fun e => ne (by rw [e])
      simp only [Machine.part, Std.HashMap.getElem?_erase, beq_iff_eq, ne, ite_false] at p ⊢; exact p
    | _ => exact p
  subst e; exact ⟨g, all⟩
end

theorem At.good.perm {k k' : Kernel} {old : List UInt32} {a b : At P} (g : a.good k old k') (g' : b.good k old k') : a.fds.Perm b.fds :=
  (List.perm_ext_iff_of_nodup g.2.once g'.2.once).2 fun fd => only_one (a.all_open g.1) g.2 (b.all_open g'.1) g'.2 fd

theorem Job.start_good (j : Job P) {k : Kernel} (h : j.env.all (Holds P.bases k)) :
    j.start.all (Holds P.bases k) ∧ j.start.fds.Perm j.env.fds := by
  refine ⟨⟨Fits.all Holds.mono _ _ h, trivial⟩, ?_⟩
  show (Env.fds _ ++ []).Perm _
  rw [List.append_nil]
  exact ((P.body j.part).entry.fits.handles j.env).map Handle.fd

theorem broken_safe (what : String) (k : Kernel) : (broken what : Talk (Next P)).safe k fun n k' => n.good k' :=
  ⟨rfl, fun _ _ _ => trivial, fun _ => trivial⟩

/-- What comes out of the line between the threads belongs to whoever takes it out. -/
theorem Changed.came {k k' : Kernel} {l : List (UInt32 × Open)} (e : k.giveAll l = some k') : Changed k [] k' (l.map (·.1)) ∧ ∀ x ∈ l, k' x.1 = some x.2 := by
  obtain ⟨once, all, others⟩ := giveAll_some e
  refine ⟨⟨once, fun _ m => (nomatch m), fun fd m => ?_, fun fd _ n => others fd n⟩, fun x m => (all x m).2⟩
  obtain ⟨x, n, rfl⟩ := List.mem_map.1 m; exact .inr (all x n).1
theorem Machine.Rest.came {m : Machine P} {k k' : Kernel} {l : List UInt32} (h : m.Rest k l) {o : List (UInt32 × Open)} (e : k.giveAll o = some k') :
    m.Rest k' (o.map (·.1) ++ l) ∧ (∀ x ∈ o, k' x.1 = some x.2) ∧ ∀ fd ∈ l, k' fd = k fd := by
  have c := Changed.came e
  have same fd (n : fd ∈ l) : k' fd = k fd := c.1.others fd (fun m => nomatch m) fun m => (c.1.opened fd m).elim (fun m => nomatch m) (h.there fd n)
  refine ⟨h.change (c.1.frame (old := []) h.once h.there) fun fd n => ?_, c.2, same⟩
  rcases List.mem_append.1 n with n | n
  · obtain ⟨x, n', rfl⟩ := List.mem_map.1 n; rw [c.2 x n']; simp
  · rw [same fd n]; exact h.there fd n

/-- **What is offered was here, is as its type says, and epoll here does not know it any more. If it was taken, nobody here has it, and if not, it is still here.** `lies`: with which answers it was taken. -/
theorem offer_at {m : Machine P} {epoll : Option UInt32} (here : epoll = m.epoll ∨ epoll = none) {k : Kernel} {l fds : List UInt32} {handles : List Handle} {opens : List (UInt32 × Open)} (lv : Leaves k fds handles opens)
    (h : m.Rest k (fds ++ l)) {c : Call UInt32} (m_ : ∀ k', (∀ fd ∈ fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → k'.fitsAll opens = true → may k' c = true) {lies : UInt32 → Bool}
    (after_ : ∀ k a, after k c a = some (if lies a then k.without opens else k)) {next : Except UInt32 UInt32 → Talk (Next P)}
    (good : ∀ a k', lies a = true → (∀ fd, fd ∉ fds → k' fd = k fd) → m.Rest k' l → (next (.ok a)).safe k' fun n k' => n.good k')
    (back : ∀ n k', (∀ a, n = .ok a → lies a = false) → (∀ fd, fd ∉ fds → k' fd = k fd) → (∀ fd ∈ fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) →
      m.Rest k' (fds ++ l) → (next n).safe (match n with | .ok _ => k' | .error e => failed k' c e) fun n k' => n.good k') :
    (offer epoll handles c next).safe k fun n k' => n.good k' := by
  have once := List.nodup_append.1 h.once
  have hf := lv.same; have ho := lv.same'
  unfold offer
  rw [Talk.safe_bind]
  refine Talk.safe_mono (unwatch_safe _ (fun fd q => by rcases here with e | e <;> rw [e] at q <;> first | exact h.kind fd q | cases q) (hf ▸ once.1) lv.portable) fun good_ k₁ g => ?_
  cases good_ with
  | false => exact broken_safe _ _
  | true =>
    have g := g rfl
    rw [hf] at g
    have still : m.Rest k₁ (fds ++ l) := by
      refine h.change ⟨h.once, fun fd m n => absurd m n, fun fd m => .inl m, fun fd n _ => g.2 fd (mt (List.mem_append_left _) n)⟩ fun fd n => ?_
      by_cases q : fd ∈ fds
      · cases e : k fd with
        | none => exact absurd e (h.there fd n)
        | some o => rw [g.1 fd q o e]; simp
      · rw [g.2 fd q]; exact h.there fd n
    refine ⟨?_, fun a k₂ q => ?_, fun e => back (.error e) k₁ (fun _ q => by cases q) g.2 g.1 still⟩
    · refine m_ k₁ g.1 ?_
      simp only [Kernel.fitsAll, ho, once.1, decide_true, Bool.true_and, List.all_eq_true]
      exact fun x n => lv.fit k₁ g.1 x n
    rw [after_] at q
    cases la : lies a with
    | false => simp only [la, Bool.false_eq_true, ite_false, Option.some.injEq] at q; subst q; exact back (.ok a) k₁ (fun _ q => by cases q; exact la) g.2 g.1 still
    | true =>
      simp only [la, ite_true, Option.some.injEq] at q; subst q
      have gone fd (n : fd ∈ fds) : (k₁.without opens) fd = none := by simp only [Kernel.without, ho, n, ite_true]
      have other fd (n : fd ∉ fds) : (k₁.without opens) fd = k fd := by
        simp only [Kernel.without, ho, n, ite_false]; exact g.2 fd n
      have apart fd (n : fd ∈ l) : fd ∉ fds := fun n' => once.2.2 fd n' fd n rfl
      refine good a _ la other (h.change ⟨once.2.1, fun fd n n' => ?_, fun fd n => .inl (List.mem_append_right _ n), fun fd n _ => ?_⟩ fun fd n => ?_)
      · exact gone fd ((List.mem_append.1 n).resolve_right n')
      · exact other fd (mt (List.mem_append_left _) n)
      · rw [other fd (apart fd n)]; exact h.there fd (List.mem_append_right _ n)
/-- What is given away is always taken. -/
theorem giveAway_at {m : Machine P} {epoll : Option UInt32} (here : epoll = m.epoll ∨ epoll = none) {k : Kernel} {l fds : List UInt32} {handles : List Handle} {opens : List (UInt32 × Open)} (lv : Leaves k fds handles opens)
    (h : m.Rest k (fds ++ l)) {c : Call UInt32} (m_ : ∀ k', (∀ fd ∈ fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → k'.fitsAll opens = true → may k' c = true)
    (after_ : ∀ k a, after k c a = some (k.without opens)) {n : Next P}
    (good : ∀ k', (∀ fd, fd ∉ fds → k' fd = k fd) → m.Rest k' l → n.good k') :
    (giveAway epoll handles c n).safe k fun n k' => n.good k' :=
  offer_at here lv h m_ (lies := fun _ => true) (fun k a => by simp [after_]) (fun _ k' _ o r => good k' o r) (fun n _ no _ _ _ => by
    cases n with
    | ok a => exact absurd (no a rfl) (by simp)
    | error => exact broken_safe _ _)
/-! With the epoll of this thread. -/
theorem offer_safe {m : Machine P} {k : Kernel} {l fds : List UInt32} {handles : List Handle} {opens : List (UInt32 × Open)} (lv : Leaves k fds handles opens)
    (h : m.Rest k (fds ++ l)) {c : Call UInt32} (m_ : ∀ k', (∀ fd ∈ fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → k'.fitsAll opens = true → may k' c = true) {lies : UInt32 → Bool}
    (after_ : ∀ k a, after k c a = some (if lies a then k.without opens else k)) {next : Except UInt32 UInt32 → Talk (Next P)}
    (good : ∀ a k', lies a = true → (∀ fd, fd ∉ fds → k' fd = k fd) → m.Rest k' l → (next (.ok a)).safe k' fun n k' => n.good k')
    (back : ∀ n k', (∀ a, n = .ok a → lies a = false) → (∀ fd, fd ∉ fds → k' fd = k fd) → (∀ fd ∈ fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) →
      m.Rest k' (fds ++ l) → (next n).safe (match n with | .ok _ => k' | .error e => failed k' c e) fun n k' => n.good k') :
    (offer m.epoll handles c next).safe k fun n k' => n.good k' := offer_at (.inl rfl) lv h m_ after_ good back
theorem giveAway_safe {m : Machine P} {k : Kernel} {l fds : List UInt32} {handles : List Handle} {opens : List (UInt32 × Open)} (lv : Leaves k fds handles opens)
    (h : m.Rest k (fds ++ l)) {c : Call UInt32} (m_ : ∀ k', (∀ fd ∈ fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → k'.fitsAll opens = true → may k' c = true)
    (after_ : ∀ k a, after k c a = some (k.without opens)) {n : Next P}
    (good : ∀ k', (∀ fd, fd ∉ fds → k' fd = k fd) → m.Rest k' l → n.good k') :
    (giveAway m.epoll handles c n).safe k fun n k' => n.good k' := giveAway_at (.inl rfl) lv h m_ after_ good
theorem Live.free_eq {l : Live P} {x : { a : At P // a.goes = true }} (e : l.free = some x) : l.at = x.1 := by
  unfold Live.free at e; split at e
  · split at e <;> cases e; rfl
  · cases e
/-- **A task that rests goes with all that it has, and what it waits for is among that.** -/
theorem restNow_safe {α : Type} {m : Machine P} {k : Kernel} {old : List UInt32} (h : m.Rest k old) {self : Option (Live P)} {crew : Post P} {fd : Option (UInt32 × UInt32)} {until_ : Option Nat}
    {box : Option UInt32} {cells : Option (Common α × UInt64 × UInt64)} (gs : ∀ a, self.map Live.at = some a → a.all (Holds P.bases k) ∧ a.fds.Perm old)
    (gf : ∀ x, fd = some x → x.1 ∈ old ∧ k.is x.1 (·.phase.watchable) = true) (gb : ∀ b, box = some b → b ∈ old ∧ k.is b (·.phase == .inbox) = true)
    {n : Next P} (good : ∀ k', m.Rest k' [] → n.good k') : (restNow self crew fd until_ box cells n).safe k fun n k' => n.good k' := by
  unfold restNow; split
  case h_2 => exact broken_safe _ _
  next a goes e =>
  obtain ⟨l, el, e⟩ := Option.bind_eq_some_iff.1 e
  have ga := gs l.at (by rw [el]; rfl)
  rw [show l.at = a from Live.free_eq e] at ga
  have lv := a.leaves goes ga.1
  refine giveAway_at (.inr rfl) (l := []) lv (by rw [List.append_nil]; exact h.perm ga.2.symm) (fun k₁ off f => ?_) (fun _ _ => rfl) (fun _ _ g => good _ g)
  have still {x : UInt32} {p : Open → Bool} (np : ∀ o, p { o with watched := false } = p o) (m : x ∈ old) (is_ : k.is x p = true) : k₁.is x p = true := by
    unfold Kernel.is at is_ ⊢
    cases q : k x with
    | none => rw [q] at is_; cases is_
    | some o => rw [q] at is_; rw [off x (ga.2.mem_iff.2 m) o q]; simpa [np] using is_
  have among {x : UInt32} (m : x ∈ old) : (Carried.opens (Errand.task a goes)).any (·.1 == x) = true := by
    have m := ga.2.mem_iff.2 m; rw [← lv.same'] at m
    obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exact List.any_eq_true.2 ⟨y, m', beq_self_eq_true _⟩
  simp only [may.eq_def, Bool.and_eq_true]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · cases fd with
    | none => rfl
    | some x => have g := gf x rfl; exact Bool.and_eq_true_iff.2 ⟨still (fun _ => rfl) g.1 g.2, among g.1⟩
  · cases box with
    | none => rfl
    | some b => have g := gb b rfl; exact Bool.and_eq_true_iff.2 ⟨still (fun _ => rfl) g.1 g.2, among g.1⟩
/-- What only those can do who have others. -/
theorem Role.with_safe {role : Role P} {f : Post P → Talk (Next P)} {k : Kernel}
    (h : ∀ crew, (f crew).safe k fun n k' => n.good k') : (role.with f).safe k fun n k' => n.good k' := by
  unfold Role.with
  cases role with
  | alone => exact broken_safe _ _
  | first | other => exact h _
theorem Machine.Rest.bell_is {m : Machine P} {k : Kernel} {l : List UInt32} (h : m.Rest k l) {bell : UInt32} (e : m.role.bell = some bell) :
    k.is bell (·.phase == .bell) = true := by
  obtain ⟨o, ho, p⟩ := h.rings e; simp [Kernel.is, ho, p]
theorem Changed.opens {k : Kernel} {old : List UInt32} {fd : UInt32} {o : Open} (once : old.Nodup) (there : ∀ x ∈ old, k x ≠ none) (free : k fd = none) :
    Changed k old (k.set fd (some o)) (fd :: old) := by
  have new : fd ∉ old := fun m => there fd m free
  refine ⟨List.nodup_cons.2 ⟨new, once⟩, fun x m n => absurd (.tail _ m) n, fun x m => ?_, fun x _ n => Kernel.set_other k _ fun e => n (e ▸ .head _)⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact .inr free
  · exact .inl m
theorem Changed.closes {k : Kernel} {held : List UInt32} {fd : UInt32} (once : (fd :: held).Nodup) : Changed k (fd :: held) (k.set fd none) held := by
  have ⟨new, once⟩ := List.nodup_cons.1 once
  refine ⟨once, fun x m n => ?_, fun x m => .inl (.tail _ m), fun x n _ => Kernel.set_other k _ fun e => n (e ▸ .head _)⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact Kernel.set_same ..
  · exact absurd m n
/-- What lay in an inbox that is closed is closed, and nothing else. -/
theorem closeAll_safe {m : Machine P} {l : List UInt32} {next : Talk (Next P)} : (o : List UInt32) → {k : Kernel} → m.Rest k (o ++ l) → (∀ fd ∈ o, k.is fd (·.phase.closable) = true) →
    (∀ k', (∀ fd ∈ l, k' fd = k fd) → m.Rest k' l → next.safe k' fun n k' => n.good k') → (closeAll o next).safe k fun n k' => n.good k'
  | [], k, h, _, g => g k (fun _ _ => rfl) h
  | fd :: o, k, h, c, g => by
    have new := (List.nodup_cons.1 h.once).1
    have same x (n : x ∈ o ++ l) : (k.set fd none) x = k x := Kernel.set_other k _ fun e => new (e ▸ n)
    have go := closeAll_safe o (h.change (Changed.closes h.once) fun x n => by rw [same x n]; exact h.there x (.tail _ n))
      (fun x n => by unfold Kernel.is; rw [same x (List.mem_append_left _ n)]; exact c x (.tail _ n))
      fun k' s r => g k' (fun x n => (s x n).trans (same x (List.mem_append_right _ n))) r
    exact ⟨c fd (.head _), fun _ k₁ e => by cases e; exact go, fun _ => go⟩

/-- What the machine does after a task has done something. -/
theorem Machine.take_good (m : Machine P) (whose : Whose) {old : List UInt32} {k k' : Kernel} (h : Machine.Rest { m with current := none } k old)
    {all' : Shared P} {turn : Turn P (Live P)} (g : (turn.map Live.at).good m.server.isSome k old k') :
    (Machine.take { m with all := all', current := none } whose turn).safe k' fun n k' => n.good k' := by
  obtain ⟨epoll, role, ⟨cells, common⟩, loop, id, server, cur, todo, knock, ears, told, answers, came⟩ := m
  obtain ⟨cells', common'⟩ := all'
  simp only [Machine.take]
  dsimp only at g
  replace h : Machine.Rest ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, none, todo, knock, ears, told, answers, came⟩ k old := h.keep fun _ _ _ p => p
  -- A task that goes on.
  have on (b : Live P) (ears : Ears) (told : List Nat) (g : b.at.good k old k') :
      Next.good k' (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (b, whose), todo, knock, ears, told, answers, came⟩) :=
    ⟨(h.change g.2 (b.at.all_open g.1)).keep fun _ _ _ p => p, g.1⟩
  -- A task that waits. All ways hold the same things, since each has all that is open.
  have waits (go : How → Option (Live P)) (key : Option Nat) (until_ : Nat) (ears : Ears) (b : Live P) (gb : b.at.good k old k')
      (g : ∀ how c, go how = some c → c.at.good k old k') :
      Next.good k' (.go ⟨epoll, role, ⟨cells', common'⟩, loop.park id until_ ⟨go, fun _ => none, key, whose, none⟩, id + 1, server, none, todo, knock, ears, told, answers, came⟩) :=
    (Machine.Rest.park (l := []) (by rw [List.append_nil]; exact h.change gb.2 (b.at.all_open gb.1)) until_ ⟨go, fun _ => none, key, whose, none⟩
      (fun how c e => ⟨(g how c e).1, (g how c e).perm gb⟩) (fun _ _ e => by cases e)).keep fun _ _ _ p => p
  match turn, g with
  | .go b, g => cases role <;> exact on b _ _ g
  | .count b, g => cases role <;> exact on _ _ _ (g _)
  | .wait until_ ready timeout, g =>
    have := waits (onEvent ready timeout) none until_ ears ready g.1 fun
      | .ready, _, e => by cases e; exact g.1
      | .late, _, e => by cases e; exact g.2
      | .told, _, e => by cases e
    cases role with
    | other => exact broken_safe _ _
    | _ => exact this
  | .rest fd until_ self, ⟨same, gf, gs⟩ =>
    subst same
    cases role with
    | alone | first => exact broken_safe _ _
    | other crew =>
      exact restNow_safe (α := Unit) h gs gf (fun _ q => by cases q) fun _ g => g
  | .apart job back here, ⟨same, ⟨ha, hp⟩, held, p, ja, b⟩ =>
    subst same
    cases role with
    | alone | other => exact ⟨(h.perm hp).keep fun _ _ _ p => p, ha⟩
    | first crew bell =>
      refine giveAway_safe (Env.leaves (Bool.and_eq_true_iff.1 job.goes).1 job.env ja) (h.perm p) (by intro _ _ f; exact f) (fun _ _ => rfl) fun k₁ other g => ?_
      have b := b.live
      have apart fd (n : fd ∈ held) : fd ∉ job.env.fds := fun n' => (List.nodup_append.1 (h.perm p).once).2.2 fd n' fd n rfl
      exact (Machine.Rest.park (l := []) (by rw [List.append_nil]; exact g) never ⟨fun _ => none, Report.give job.part back, none, whose, none⟩ (fun _ _ e => by cases e)
        fun r c e k₂ s => b r c e k₂ fun fd n => (s fd n).trans (other fd (apart fd n))).keep fun _ _ _ p => p
  | .report r, ⟨same, p, all⟩ =>
    subst same
    cases role with
    | alone | first => exact broken_safe _ _
    | other crew =>
      exact giveAway_safe (m := ⟨epoll, .other crew, ⟨cells', common'⟩, loop, id, server, none, todo, knock, ears, told, answers, came⟩) (l := []) (Env.leaves (List.all_eq_true.1 (Bool.and_eq_true_iff.1 r.goes).2 _ (List.get_mem _ _)) r.did.env all)
        (by rw [List.append_nil]; exact h.perm p) (by intro _ _ f; exact f) (fun _ _ => rfl) fun _ _ g => g
  | .serve listener most connection err, ⟨free, known, errs, holds, conns⟩ =>
    -- Whatever the reason will be, the same things are open.
    have free : server = none := by simpa using free
    have h' := h.change (errs .impossible).1.2 ((err .impossible).at.all_open (errs .impossible).1.1)
    rw [← List.append_nil (err .impossible).at.fds] at h'
    suffices Next.good k' (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, some { listener, most, connection, after_ := err, whose }, none, todo, knock, ears, told, answers, came⟩) by
      cases role with
      | other => exact broken_safe _ _
      | _ => exact this
    refine h'.give .server (by simp) (fun x mine nc ne p => ?_) fun mine mine' p to _ => ?_
    · cases x <;> first | exact p | exact absurd rfl nc | exact absurd rfl ne
    · subst free
      have has why : Has mine' (err why).at.fds :=
        ⟨(errs why).1.2.once, fun fd => by rw [to fd, (At.good.perm (errs .impossible).1 (errs why).1).mem_iff]; exact or_iff_right (p fd)⟩
      exact ⟨fun why => ⟨has why, (errs why).1.1⟩, holds, known, ((has .impossible).2 _).2 (errs .impossible).2, conns⟩
  | .finish, ⟨none_, same⟩ =>
    subst same; rw [none_] at h
    suffices Talk.safe (α := Next P) (if whose == .main && !(loop.tasks.isEmpty && answers.isEmpty && server.isNone) then .done (.exit 0) else .done <|
        .go ⟨epoll, role, ⟨cells', common'⟩, loop, id, if whose == .client then server.map fun s => { s with live := s.live - 1, paused := false } else server,
        none, todo, knock, ears, told, answers, came⟩) k' fun n k' => n.good k' by cases role <;> exact this
    split
    · trivial
    refine h.keep fun x mine nc p => ?_
    cases x with
    | server =>
      split
      · cases server with
        | none => exact p
        | some s => exact ⟨p.owns, p.listener, p.known, p.mine, p.connection⟩
      · exact p
    | _ => exact p
  | .openBox queue most back, ⟨same, g⟩ =>
    subst same
    suffices Talk.safe (role.with fun crew => .call (.openBox crew most.toUInt32) fun
        | .ok (box, to) => .done (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (back { fd := box } ⟨queue, to⟩, whose), todo, knock, ears, told, answers, came⟩)
        | .error _ => broken "there is no inbox") k' fun n k' => n.good k' by cases role <;> exact this
    refine Role.with_safe fun crew => ⟨rfl, fun (box, to) k₁ e => ?_, fun _ => broken_safe _ _⟩
    obtain ⟨free, rfl⟩ := give_some e
    have g := g { fd := box } ⟨queue, to⟩
    have all := g.2 _ (fun fd m => Kernel.set_other k' _ fun e => h.there fd m (e ▸ free)) ⟨{ phase := .inbox, nonblocking := true }, Kernel.set_same .., rfl, rfl, nothing⟩
    exact ⟨(h.change ((Changed.opens h.once h.there free).perm (.refl _) g.1.symm) (At.all_open _ all)).keep fun _ _ _ p => p, all⟩
  | .closeBox box a, ⟨same, p, is_, all⟩ =>
    subst same
    suffices Talk.safe (role.with fun crew => .call (.endBox crew box.fd) fun
        | .ok l => closeAll ((l.flatMap Carried.opens).map (·.1)) <| .call (.closeBox crew box.fd) fun _ =>
          .done (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (a, whose), todo, knock, ears, told, answers, came⟩)
        | .error _ => broken "there is no inbox") k' fun n k' => n.good k' by cases role <;> exact this
    have h := h.perm p
    have new := (List.nodup_cons.1 h.once).1
    refine Role.with_safe fun crew => ⟨is_, fun l k₁ e => ?_, fun _ => broken_safe _ _⟩
    have c := h.came e
    refine closeAll_safe _ c.1 (fun fd n => ?_) fun k₂ s h => ?_
    · obtain ⟨x, n', rfl⟩ := List.mem_map.1 n
      obtain ⟨letter, _, q⟩ := List.mem_flatMap.1 n'
      unfold Kernel.is; rw [c.2.1 x n']; exact Env.opens_closable letter.lies letter.what x q
    have same fd (n : fd ∈ box.fd :: a.at.fds) : k₂ fd = k' fd := (s fd n).trans (c.2.2 fd n)
    have all := a.at.all_same (k' := k₂.set box.fd none) all fun fd m => (Kernel.set_other k₂ _ fun e => new (by rw [← e]; exact m)).trans (same fd (.tail _ m))
    have done_ : Next.good (k₂.set box.fd none) (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (a, whose), todo, knock, ears, told, answers, came⟩) :=
      ⟨(h.change (Changed.closes h.once) (At.all_open _ all)).keep fun _ _ _ p => p, all⟩
    exact ⟨by show k₂.is _ _ = true; unfold Kernel.is; rw [same _ (.head _)]; exact is_, fun _ k₁ e => by cases e; exact done_, fun _ => done_⟩
  | .post to what ok full gone, ⟨same, held, p, wa, gok, gback⟩ =>
    subst same
    suffices Talk.safe (role.with fun crew => offer epoll what.what.handles (.post crew to what) fun n =>
        .done (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (match n with | .ok 0 => ok | .ok 1 => full | _ => gone, whose), todo, knock, ears, told, answers, came⟩)) k' fun n k' => n.good k' by cases role <;> exact this
    have h := h.perm p
    have apart fd (n : fd ∈ held) : fd ∉ what.what.fds := fun n' => (List.nodup_append.1 h.once).2.2 fd n' fd n rfl
    refine Role.with_safe fun crew => offer_safe (m := ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, none, todo, knock, ears, told, answers, came⟩) (l := held)
      (Env.leaves what.goes what.what wa) h (by intro _ _ f; exact f) (lies := (· == 0)) (fun _ _ => rfl) (fun n k₁ z other r => ?_) fun n k₁ no other off r => ?_
    · have g := gok k₁ fun fd n => other fd (apart fd n)
      cases eq_of_beq z
      exact ⟨(r.perm g.2.symm).keep fun _ _ _ p => p, g.1⟩
    · have g := gback k₁ (fun fd n => other fd (apart fd n)) off
      have r := r.perm p.symm
      have full_ : Next.good k₁ (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (full, whose), todo, knock, ears, told, answers, came⟩) :=
        ⟨(r.perm g.1.2.symm).keep fun _ _ _ p => p, g.1.1⟩
      have gone_ : Next.good k₁ (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (gone, whose), todo, knock, ears, told, answers, came⟩) :=
        ⟨(r.perm g.2.2.symm).keep fun _ _ _ p => p, g.2.1⟩
      cases n with
      | error => exact gone_
      | ok a =>
        dsimp only; split
        · next q => cases q; exact absurd (no 0 rfl) (by decide)
        · exact full_
        · exact gone_
  | .receive box queue got late self, ⟨same, ⟨here, is_⟩, gg, gl, gs⟩ =>
    subst same
    let parked : Parked P := ⟨onLate (late.map (·.2)), fun _ => none, some (boxKey box.fd), whose, some (.letter box.fd queue got)⟩
    suffices Talk.safe (role.with fun crew => .call (.poll crew box.fd) fun
        | .error _ => broken "there is no inbox"
        | .ok (some letter) => match letter.give queue got with
          | some a => .done (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (a, whose), todo, knock, ears, told, answers, came⟩)
          | none => broken "a letter is for somebody else"
        | .ok none => match role.bell with
          | none => restNow (α := Unit) self crew none (late.map (·.1)) (some box.fd) none (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, none, todo, knock, ears, told, answers, came⟩)
          | some bell => .call (.expect crew box.fd bell) fun there =>
            .done (.go ⟨epoll, role, ⟨cells', common'⟩, loop.park id ((late.map (·.1)).getD never) parked, id + 1, server, none, todo, knock,
              ears.add (boxKey box.fd) id, if there matches .ok false then told else id :: told, answers, came⟩)) k' fun n k' => n.good k' by cases role <;> exact this
    refine Role.with_safe fun crew => ⟨is_, fun a k₁ e => ?_, fun _ => broken_safe _ _⟩
    cases a with
    | some letter =>
      have c := h.came e
      dsimp only; split
      · next a e =>
        obtain ⟨it, rfl, ia, fi⟩ := Letter.give_good e c.2.1
        have g := gg it k₁ c.2.2 ia
        exact ⟨(c.1.perm ((List.Perm.append_right _ (.of_eq fi.symm)).trans g.2.symm)).keep fun _ _ _ p => p, g.1⟩
      · exact broken_safe _ _
    | none =>
      cases e
      dsimp only; split
      · exact restNow_safe (α := Unit) h gs (fun _ q => by cases q) (fun _ q => by cases q; exact ⟨here, is_⟩) fun _ g => g
      · next bell rb =>
        have w (told : List Nat) : Next.good k' (.go ⟨epoll, role, ⟨cells', common'⟩, loop.park id ((late.map (·.1)).getD never) parked, id + 1, server, none, todo, knock,
              ears.add (boxKey box.fd) id, told, answers, came⟩) :=
          (Machine.Rest.park (l := []) (by rw [List.append_nil]; exact h) ((late.map (·.1)).getD never) parked
            (fun how c e => by
              cases how <;> try cases e
              obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
              exact gl (x.1, x.2.at) rfl) (fun _ _ e => by cases e)
            (fun x e => by cases e; exact ⟨here, is_, gg⟩)).keep fun _ _ _ p => p
        exact ⟨Bool.and_eq_true_iff.2 ⟨is_, h.bell_is rb⟩, fun _ k₁ e => by cases e; exact w _, fun _ => w _⟩
  | .when_ t got ready reads self, ⟨⟨changed, there⟩, gg, gr, gf, gs⟩ =>
    have h := h.change changed there
    let parked : Parked P := ⟨onLate ((t.f.late t.needs).map (got ·.2)) ready, fun _ => none, some cellsKey, whose, some (.cells t got)⟩
    suffices Talk.safe (match Shared.place common' t.slots with
        | none => broken "a cell is not where others can change it"
        | some c => role.with fun crew => .call (.attempt c t.f.writes t.once) fun
          | .error _ => broken "nobody can look into a cell"
          | .ok (some d, _) => .done (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id + 1, server, some (got d, whose), todo, knock, ears, told, answers, came⟩)
          | .ok (none, seen) => match role.bell with
            | none => restNow self crew (reads.map (·, Direction.readable.events)) ((t.f.late t.needs).map (·.1)) none (some (c, t.f.uses, seen))
              (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, none, todo, knock, ears, told, answers, came⟩)
            | some bell => .call (.watch crew c t.f.uses seen bell) fun there =>
              .done (.go ⟨epoll, role, ⟨cells', common'⟩, loop.park id (((t.f.late t.needs).map (·.1)).getD never) ⟨onLate ((t.f.late t.needs).map (got ·.2)) ready, fun _ => none, some cellsKey, whose, some (.cells t got)⟩, id + 1, server, none, todo, knock,
                ears.add cellsKey id, if there matches .ok false then told else id :: told, answers, came⟩)) k' fun n k' => n.good k' by cases role <;> exact this
    split
    · exact broken_safe _ _
    · next c _ =>
    refine Role.with_safe fun crew => ⟨rfl, fun a k₁ e => ?_, fun _ => broken_safe _ _⟩
    cases e
    obtain ⟨a, seen⟩ := a
    cases a with
    | some d => exact ⟨(h.perm (gg d).2.symm).later.keep fun _ _ _ p => p, (gg d).1⟩
    | none =>
      dsimp only; split
      · exact restNow_safe h gs (fun _ q => by obtain ⟨fd, e, rfl⟩ := Option.map_eq_some_iff.1 q; exact gf fd e) (fun _ q => by cases q) fun _ g => g
      · next bell rb =>
        have w (told : List Nat) : Next.good k' (.go ⟨epoll, role, ⟨cells', common'⟩, loop.park id (((t.f.late t.needs).map (·.1)).getD never) parked, id + 1, server, none, todo, knock,
              ears.add cellsKey id, told, answers, came⟩) :=
          (Machine.Rest.park (l := []) (by rw [List.append_nil]; exact h) (((t.f.late t.needs).map (·.1)).getD never) parked
            (fun how c e => by
              cases how with
              | late => obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact gg x.2
              | ready => exact gr c.at (by rw [show ready = some c from e]; rfl)
              | told => cases e) (fun _ _ e => by cases e)
            (fun x e => by cases e; exact gg)).keep fun _ _ _ p => p
        exact ⟨h.bell_is rb, fun _ k₁ e => by cases e; exact w _, fun _ => w _⟩
  | .spawn new a, ⟨same, p, na, aa⟩ =>
    subst same
    have h := h.perm p
    suffices Talk.safe (match if P.stays.getD new.part false then none else role.post, Live.free (.graph new) with
        | some crew, some ⟨b, goes⟩ => giveAway epoll b.handles (.hand crew (.task b goes))
          (.go ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, some (a, whose), todo, knock, ears, told, answers, came⟩)
        | _, _ => if role matches .other _ then broken "a thread cannot begin what only the first one can do" else .done <|
          .go ⟨epoll, role, ⟨cells', common'⟩, loop.park id 0 ⟨onEvent (.graph new) (.graph new), fun _ => none, none, .spawned, none⟩, id + 1, server, some (a, whose), todo, knock, ears, told, answers, came⟩)
        k' fun n k' => n.good k' by cases role <;> exact this
    split
    · next b goes _ e =>
      have e : new = b := Live.free_eq e
      subst e
      exact giveAway_safe (m := ⟨epoll, role, ⟨cells', common'⟩, loop, id, server, none, todo, knock, ears, told, answers, came⟩) (new.leaves goes na) h (by intro _ _ f; exact f) (fun _ _ => rfl) fun k₁ other g =>
        ⟨g.keep fun _ _ _ p => p, a.at.all_same aa fun fd n => other fd fun n' => (List.nodup_append.1 h.once).2.2 fd n' fd n rfl⟩
    · split
      · exact broken_safe _ _
      exact ⟨(Machine.Rest.park h 0 ⟨onEvent (.graph new) (.graph new), fun _ => none, none, .spawned, none⟩
        (fun how c e => by have : c = .graph new := by cases how <;> cases e <;> rfl
                           subst this; exact ⟨na, .refl _⟩) (fun _ _ e => by cases e)).keep fun _ _ _ p => p, aa⟩
  | .exit _, _ => cases role <;> trivial


theorem Turn.at_graph (t : Turn P (At P)) : (t.map Live.graph).map Live.at = t := by
  cases t with
  | receive _ _ _ late self => cases late <;> cases self <;> rfl
  | when_ _ _ ready _ self => cases ready <;> cases self <;> rfl
  | rest _ _ self => cases self <;> rfl
  | _ => rfl
theorem Turn.stays_good {busy : Bool} {k k' : Kernel} {old : List UInt32} {t : Turn P (At P)} (g : t.good busy k old k') : t.stays.good busy k old k' := by
  cases t with
  | receive => exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, fun _ e => by cases e⟩
  | when_ => exact ⟨g.1, g.2.1, g.2.2.1, fun _ e => (nomatch e), fun _ e => (nomatch e)⟩
  | _ => exact g
/-- What a node does to the machine. -/
theorem Machine.node_good (m : Machine P) (a : At P) {k : Kernel} (h : Machine.Rest { m with current := none } k a.fds) (all : a.all (Holds P.bases k)) :
    (a.turn m.all m.epoll m.id m.server.isSome).safe k fun out k' => out.2.good m.server.isSome k a.fds k' := by
  exact At.turn_safe h.kind m.all m.id m.server.isSome a all h.once
/-- A task that goes on at once is as it should be. -/
theorem Machine.on (m : Machine P) {a : At P} {all : Shared P} {old : List UInt32} {k k' : Kernel} (h : Machine.Rest { m with current := none } k old)
    (g : a.good k old k') : Machine.Rest { m with all, current := none } k' a.fds ∧ a.all (Holds P.bases k') := by
  have g := m.take_good .main h (all' := all) (turn := .go (.graph a)) g
  have g : Machine.Good { m with all, current := some (.graph a, .main) } k' := by
    obtain ⟨epoll, role, _, loop, id, server, cur, todo, knock, ears, told, answers, came⟩ := m
    cases role <;> exact g
  exact ⟨g.1.keep fun _ _ _ p => p, g.2⟩

/-- After each node all is as it should be, so the next one can follow at once. -/
theorem Machine.graph_safe (whose : Whose) (n : Nat) (m : Machine P) (a : At P) {k : Kernel} (h : Machine.Rest { m with current := none } k a.fds) (all : a.all (Holds P.bases k)) :
    (At.turns m.epoll m.id m.server.isSome n m.all a).safe k fun out k' => (Machine.take { m with all := out.1, current := none } whose (out.2.map .graph)).safe k' fun n k' => n.good k' := by
  have one {m : Machine P} {a : At P} {k k' : Kernel} {out : Shared P × Turn P (At P)} (h : Machine.Rest { m with current := none } k a.fds) (g : out.2.good m.server.isSome k a.fds k') :=
    m.take_good whose h (all' := out.1) (turn := out.2.map .graph) (k' := k') (by rw [Turn.at_graph]; exact g)
  induction n generalizing m a k with
  | zero => exact Talk.safe_mono (m.node_good a h all) fun _ _ g => one h g
  | succ n ih =>
    simp only [At.turns, Talk.safe_bind]
    refine Talk.safe_mono (m.node_good a h all) fun out k' g => ?_
    obtain ⟨all, turn⟩ := out
    cases turn with
    | go b => have g := m.on (all := all) h g; exact ih { m with all } b g.1 g.2
    | _ => exact one h g

/-- What a function does is what the graph says, so it is as safe. -/
def Machine.Says (m : Machine P) (u : Talk (Shared P × Turn P (At P))) (k : Kernel) : Prop :=
  ∃ k₀ old, Machine.Rest { m with current := none } k₀ old ∧ u.safe k fun out k' => out.2.good m.server.isSome k₀ old k'
theorem Machine.Says.leads {w : Around P} {u v} (l : Leads w u v) {m : Machine P} {k : Kernel} (e : m.epoll = w.epoll ∧ m.id = w.id ∧ m.server.isSome = w.busy) (h : m.Says u k) :
    ∃ all, Machine.Says { m with all } v k := by
  induction l generalizing m with
  | here => exact ⟨m.all, h⟩
  | @go all a v _ ih =>
    obtain ⟨k₀, old, h, g⟩ := h
    have g := m.on (all := all) h g
    refine ih (m := { m with all }) e ⟨k, a.fds, g.1, ?_⟩
    have := Machine.node_good { m with all } a g.1 g.2
    rw [← e.1, ← e.2.1, ← e.2.2]; exact this
theorem speak_safe (whose : Whose) : (t : Whole P) → {w : Around P} → (u : Ghost (Talk (Shared P × Turn P (At P)))) → (h : Follows w u.out t) → (m : Machine P) →
    (e : m.epoll = w.epoll ∧ m.id = w.id ∧ m.server.isSome = w.busy) → {k : Kernel} → m.Says u.out k →
    (speak t u h).safe k fun out k' => (Machine.take { m with all := out.1, current := none } whose out.2).safe k' fun n k' => n.good k'
  | .done (.ok (w', r)), w, u, h, m, e, k, s => by
    obtain ⟨a, k₀, old, rest, g⟩ := s.leads h.of_report e
    exact Machine.take_good { m with all := a } whose rest (turn := .report r) g
  | .done (.error left), w, u, h, m, e, k, s => by
    have : (Machine.take { m with all := left.all, current := none } whose (.exit 1)).safe k fun n k' => n.good k' := by
      obtain ⟨_, role, _, _, _, _, _, _, _, _, _, _, _⟩ := m; cases role <;> trivial
    exact ⟨rfl, fun _ _ e => by cases e; exact this, fun _ => this⟩
  | .call c f, w, u, h, m, e, k, s => by
    obtain ⟨a, k₀, old, rest, may_, ok, error⟩ := s.leads h.of_call.choose_spec.1 e
    refine ⟨may_, fun x k' q => ?_, fun x => ?_⟩
    · exact speak_safe whose (f (.ok x)) _ _ { m with all := a } e ⟨k₀, old, rest, by change Talk.safe (Ghost.of _).out _ _; rw [Ghost.out_of]; exact ok x k' q⟩
    · exact speak_safe whose (f (.error x)) _ _ { m with all := a } e ⟨k₀, old, rest, by change Talk.safe (Ghost.of _).out _ _; rw [Ghost.out_of]; exact error x⟩
  | .stop q left f, w, u, h, m, e, k, s => by
    obtain ⟨t, stays, l⟩ := h.of_stop.choose_spec.1
    obtain ⟨a, k₀, old, rest, g⟩ := s.leads l e
    refine Machine.take_good { m with all := a } whose rest ?_
    rw [Ask.map_turn]
    have : (fun i => Live.at (.fn (f i) (.of (h.of_stop.choose i)) (by rw [Ghost.out_of]; exact h.of_stop.choose_spec.2 i))) = h.of_stop.choose := funext fun i => Ghost.out_of _
    have g : (q.turn h.of_stop.choose).good m.server.isSome k₀ old k := by
      rw [← stays]; exact Turn.stays_good g
    rw [← this] at g; exact g

theorem Machine.run_safe (m : Machine P) (t : Live P × Whose) {k : Kernel}
    (h : Machine.Good { m with current := some t } k) : (Machine.run m t).safe k fun n k' => n.good k' := by
  obtain ⟨epoll, role, all, loop, id, server, cur, todo, knock, ears, told, answers, came⟩ := m
  obtain ⟨live, whose⟩ := t
  let m : Machine P := ⟨epoll, role, all, loop, id, server, cur, todo, knock, ears, told, answers, came⟩
  have rest : Machine.Rest { m with current := none } k live.at.fds := h.1.keep fun _ _ _ p => p
  simp only [Machine.run, Talk.safe_bind]
  cases live with
  | graph a =>
    simp only [Live.turns, Talk.safe_bind]
    exact Machine.graph_safe whose 1000 m a rest h.2
  | fn run at_ ok =>
    refine speak_safe whose _ _ _ m ⟨rfl, rfl, rfl⟩ ⟨k, at_.out.fds, rest, ?_⟩
    change Talk.safe (Ghost.of _).out _ _
    rw [Ghost.out_of]; exact m.node_good at_.out rest h.2

/-- To say again to epoll what it knows already changes nothing here. -/
theorem same_watch {k : Kernel} {fd : UInt32} {o : Open} (h : k fd = some o) (w : o.watched = true) :
    k.change fd ({ · with watched := true }) = k := by
  obtain ⟨p, n, x⟩ := o
  cases w
  funext x
  by_cases e : x = fd <;> simp [Kernel.change, Kernel.set, e, h]

/-- The listener may be looked at in another way, and this changes nothing that we know. -/
theorem Machine.listen_safe {α : Type 1} {m : Machine P} {k : Kernel} {l : List UInt32} (h : m.Rest k l) {s : Server P}
    (f : m.server = some s) (events : UInt32) {next : Talk α} {post : α → Kernel → Prop} (g : next.safe k post) : (m.listen s events next).safe k post := by
  unfold Machine.listen; split
  case h_2 => exact g
  next epoll q =>
  obtain ⟨e, he, ep⟩ := h.kind epoll q
  have g' := g
  obtain ⟨_, g⟩ := h.serves f
  obtain ⟨l, hl, tr, w⟩ := g.listener
  have w : l.watched = true := w.1.trans g.known
  refine ⟨?_, fun _ k' x => ?_, fun _ => g'⟩
  · have : l.phase = .listening ∧ l.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp [may.eq_def, Kernel.is, he, ep, hl, this, w, Phase.watchable, Phase.isSocket]
  · simp only [after.eq_def, show (Watch.change != Watch.remove) = true from rfl, same_watch hl w, Option.some.injEq] at x; subst x; exact g'

/-- The task goes on that wanted to serve, and has the listener again. -/
theorem Machine.stop_safe {m : Machine P} {k : Kernel} (h : m.Rest k []) {s : Server P} (f : m.server = some s) (why : Reason) :
    (m.stop s why).safe k fun n k' => n.good k' := by
  obtain ⟨_, g⟩ := h.serves f
  have after_ : Next.good k (.go { m with knock := 0, server := none, current := some (s.after_ why, s.whose) }) := by
    have ⟨given, q, h⟩ := h.get (m' := { m with knock := 0, server := none, current := some (s.after_ why, s.whose) }) .server (by simp)
      (Q := fun given => given = (s.after_ why).at.fds) (fun mine p => by
        simp only [Machine.part, f] at p
        exact ⟨_, (p.owns why).1.1, fun fd => ((p.owns why).1.2 fd).2, rfl, fun mine' to fd q => ((to fd).1 q).2 (((p.owns why).1.2 fd).1 ((to fd).1 q).1)⟩)
      fun x mine nc ne p => by cases x <;> first | exact p | exact absurd rfl nc | exact absurd rfl ne
    subst q; rw [List.append_nil] at h
    exact ⟨h, (g.owns _).2⟩
  exact Machine.listen_safe h f 0 after_

theorem Machine.welcome_safe {m : Machine P} {k : Kernel} (h : m.Rest k []) (none_ : m.current = none) {s : Server P} (f : m.server = some s) :
    (m.welcome s).safe k fun n k' => n.good k' := by
  obtain ⟨_, g⟩ := h.serves f
  have ⟨l, hl, tr, w⟩ := g.listener
  refine ⟨?_, fun fd k' e => ?_, fun e => ?_⟩
  · simpa [may.eq_def, Kernel.is, hl, Res.true, Thing.holds] using tr
  · obtain ⟨free, rfl⟩ := give_some e
    have conn := g.connection { fd }
    have h := h.change (l' := [fd]) (k' := k.set fd (some { phase := .connected, nonblocking := true }))
      ⟨by simp, by simp, by simp [free], fun x _ a => Kernel.set_other k _ (by simpa using a)⟩ (by simp [Kernel.set])
    exact ⟨by rw [conn.1]; exact (h.count (s' := { s with live := s.live + 1 }) f rfl rfl rfl).keep fun _ _ _ p => p,
      conn.2 _ ⟨_, Kernel.set_same .., rfl, rfl, nothing⟩⟩
  · dsimp only
    split
    · show Machine.Good _ _
      simp only [Machine.Good, none_]; exact h.keep fun _ _ _ p => p
    split
    · show Machine.Good _ _
      simp only [Machine.Good, none_]; exact (h.count (s' := { s with paused := true }) f rfl rfl rfl).keep fun _ _ _ p => p
    exact Machine.stop_safe h f _

theorem Machine.look_safe {m : Machine P} {k : Kernel} (h : m.Rest k []) (none_ : m.current = none) :
    m.look.safe k fun m' k' => k' = k ∧ m'.Rest k [] ∧ m'.current = none := by
  unfold Machine.look
  split
  · exact ⟨rfl, h, none_⟩
  · next s f =>
    dsimp only
    split
    · exact ⟨rfl, h, none_⟩
    exact Machine.listen_safe h f _ ⟨rfl, h.count f rfl rfl rfl, none_⟩

theorem Machine.settleAll_safe {m m' : Machine P} {k : Kernel} : (l : List (Report P)) → (h : m.Rest k (l.flatMap (·.did.env.fds))) →
    (∀ r ∈ l, ∀ x ∈ Carried.opens r, k x.1 = some x.2) → m.settleAll l = some m' → m'.Rest k [] ∧ m'.current = m.current ∧ m'.role = m.role
  | [], h, _, e => by cases e; exact ⟨h, rfl, rfl⟩
  | r :: l, h, all, e => by
    obtain ⟨m₁, e₁, e⟩ := Option.bind_eq_some_iff.1 e
    have ra : r.arrived.did.env.all (Holds P.bases k) :=
      Env.arrived_all (List.all_eq_true.1 (Bool.and_eq_true_iff.1 r.goes).2 _ (List.get_mem _ _)) r.did.env (all r (.head _))
    have g := Machine.settle_safe (r := r.arrived) (l := l.flatMap (·.did.env.fds))
      (by rw [show r.arrived.did.env.fds = r.did.env.fds from Env.arrived_fds _]; exact h) ra e₁
    have g' := settleAll_safe l g.1 (fun r m => all r (.tail _ m)) e
    exact ⟨g'.1, g'.2.1.trans g.2.1, g'.2.2.trans g.2.2⟩

theorem Machine.heed_good {m : Machine P} {k : Kernel} (h : m.Good k) (boxes : List UInt32) : (m.heed boxes).Good k := by
  unfold Machine.heed
  induction boxes generalizing m with
  | nil => exact h
  | cons box l ih =>
    refine ih (m := match m.ears[boxKey box]? with | none => m | some ids => _) ?_
    split
    · exact h
    · obtain ⟨_, _, _, _, _, _, current, _, _, _, _, _, _⟩ := m
      cases current with
      | none => exact Machine.Rest.keep h fun _ _ _ p => p
      | some t => exact ⟨h.1.keep fun _ _ _ p => p, h.2⟩
theorem Machine.hearNews_safe {m : Machine P} {k : Kernel} {l : List UInt32} (r : m.Rest k l) (h : m.Good k) (crew : Post P) {bell : UInt32} (e : m.role.bell = some bell) :
    (m.hearNews crew bell).safe k fun n k' => n.good k' :=
  ⟨r.bell_is e, fun _ _ e => by cases e; exact Machine.heed_good h _, fun _ => h⟩

/-- Whoever gets something to do has all that is open in it. -/
theorem Errand.at_good (e : Errand P) {k : Kernel} (h : ∀ x ∈ Carried.opens e, k x.1 = some x.2) :
    e.at.all (Holds P.bases k) ∧ e.at.fds.Perm ((Carried.opens e).map (·.1)) := by
  cases e with
  | job j =>
    have ja : j.arrived.env.all (Holds P.bases k) := Env.arrived_all (Bool.and_eq_true_iff.1 j.goes).1 j.env h
    have new := j.arrived.start_good ja
    exact ⟨new.1, new.2.trans (.of_eq ((Env.arrived_fds j.env).trans (Env.opens_fds j.env).symm))⟩
  | task a goes => have g := a.arrived_good goes h; exact ⟨g.1, .of_eq g.2⟩
theorem Machine.nextJob_safe {m : Machine P} {k : Kernel} (h : m.Rest k []) (none_ : m.current = none) {crew : Post P} :
    (m.nextJob crew).safe k fun n k' => n.good k' := by
  refine ⟨rfl, fun e k' q => ?_, fun _ => broken_safe _ _⟩
  cases e with
  | none =>
    cases q; show Machine.Good _ _
    unfold Machine.Good; rw [none_]; exact h
  | some e =>
    obtain ⟨e, why⟩ := e
    have c := Changed.came q
    have g := e.at_good c.2
    have r := At.resume_good (.of why) e.at g.1
    exact ⟨((h.change c.1 fun fd m => by obtain ⟨x, n, rfl⟩ := List.mem_map.1 m; rw [c.2 x n]; simp).perm (r.2.trans g.2).symm).keep fun _ _ _ p => p, r.1⟩

theorem Machine.fetch_safe {m : Machine P} {k : Kernel} (h : m.Rest k []) (none_ : m.current = none) (rung : Bool) :
    (m.fetch rung).safe k fun n k' => n.good k' := by
  have good {m : Machine P} {k} (h : m.Rest k []) (none_ : m.current = none) : m.Good k := by unfold Machine.Good; rw [none_]; exact h
  unfold Machine.fetch; split
  · next r =>
    refine ⟨h.bell_is (by rw [r]; rfl), fun l k' e => ?_, fun _ => Machine.hearNews_safe h (good h none_) _ (by rw [r]; rfl)⟩
    have c := Changed.came e
    have fds : (l.flatMap Carried.opens).map (·.1) = l.flatMap (·.did.env.fds) := by
      rw [List.map_flatMap]; congr 1; funext r; exact Env.opens_fds r.did.env
    dsimp only; split
    · next m' e =>
      have g := Machine.settleAll_safe l (h.change (fds ▸ c.1) fun fd n => by
          rw [← fds] at n; obtain ⟨x, n', rfl⟩ := List.mem_map.1 n; rw [c.2 x n']; simp)
        (fun r m x n => c.2 x (List.mem_flatMap.2 ⟨r, m, n⟩)) e
      exact Machine.hearNews_safe g.1 (good g.1 (g.2.1.trans none_)) _ (by rw [g.2.2, r]; rfl)
    · exact broken_safe _ _
  · exact good h none_

theorem Machine.sleep_safe {m : Machine P} {k : Kernel} (h : m.Rest k []) (none_ : m.current = none) :
    m.sleep.safe k fun n k' => n.good k' := by
  unfold Machine.sleep; split
  · exact broken_safe _ _
  next epoll q =>
  obtain ⟨e, he, ep⟩ := h.kind epoll q
  have w (ms) : may k (.epollWait epoll ms) = true := by simp [may.eq_def, Kernel.is, he, ep]
  have fin (now : Nat) (knock : Nat) (todo : List (Nat × How)) (rung : Bool) :
      (Machine.fetch { m with loop := (m.loop.late now).2, knock, told := [], todo } rung).safe k fun n k' => n.good k' :=
    Machine.fetch_safe (m := { m with loop := (m.loop.late now).2, knock, told := [], todo }) (h.keep fun x mine _ p => by
      cases x with
      | parked i => simp only [Machine.part, Loop.late_tasks] at p ⊢; exact p
      | _ => exact p) none_ rung
  refine ⟨rfl, fun _ _ e => ?_, fun _ => ?_⟩ <;> (try cases e) <;>
    refine ⟨w _, fun _ _ e => ?_, fun _ => ?_⟩ <;> (try cases e) <;>
    refine ⟨rfl, fun _ _ e => ?_, fun _ => ?_⟩ <;> (try cases e) <;> exact fin _ _ _ _

/-- It looks into the inbox while it still waits, so all is as it was if there is nothing. -/
theorem Machine.search_safe {m : Machine P} {k : Kernel} (h : m.Rest k []) (none_ : m.current = none) {n : Nat} {x : Waiting (Parked P)} (f : m.loop.tasks[n]? = some x)
    {w : Wanted P} (e : x.task.wants = some w) (key : Option Nat) (whose : Whose) : (m.search n key whose w).safe k fun n k' => n.good k' := by
  obtain ⟨held, ⟨_, _, wants⟩, g⟩ := h.wake f
  have still (ears : Ears) (told : List Nat) : Next.good k (.go { m with ears, told }) := by
    show Machine.Good _ _
    unfold Machine.Good; dsimp only; rw [none_]; exact h.keep fun _ _ _ p => p
  cases w with
  | cells t got_ =>
   have got := wants _ e
   unfold Machine.search; dsimp only; split
   case h_2 => exact broken_safe _ _
   · next crew bell _ r =>
     have rb : m.role.bell = some bell := by rw [r]; rfl
     refine ⟨rfl, fun a k₁ e => ?_, fun _ => broken_safe _ _⟩
     cases e
     obtain ⟨a, seen⟩ := a
     cases a with
     | some d =>
       rw [List.append_nil] at g
       exact ⟨(g.perm (got d).2.symm).keep fun _ _ _ p => p, (got d).1⟩
     | none => exact ⟨h.bell_is rb, fun _ k₁ e => by cases e; exact still _ _, fun _ => still _ _⟩
  | letter box queue got_ =>
  have ⟨_, is_, got⟩ := wants _ e
  unfold Machine.search; dsimp only; split
  case h_2 => exact broken_safe _ _
  next crew bell r =>
  have rb : m.role.bell = some bell := by rw [r]; rfl
  refine ⟨is_, fun a k₁ e => ?_, fun _ => broken_safe _ _⟩
  cases a with
  | some letter =>
    rw [List.append_nil] at g
    have c := g.came e
    dsimp only; split
    · next a e =>
      obtain ⟨it, rfl, ia, fi⟩ := Letter.give_good e c.2.1
      have g := got it k₁ c.2.2 ia
      exact ⟨(c.1.perm ((List.Perm.append_right _ (.of_eq fi.symm)).trans g.2.symm)).keep fun _ _ _ p => p, g.1⟩
    · exact broken_safe _ _
  | none => cases e; exact ⟨Bool.and_eq_true_iff.2 ⟨is_, h.bell_is rb⟩, fun _ k₁ e => by cases e; exact still _ _, fun _ => still _ _⟩

/-- **Each step makes only calls that it may make, whatever Linux answers, and all that is open still
belongs to someone.** -/
theorem Machine.step_safe (m : Machine P) {k : Kernel} (h : m.Good k) : m.step.safe k fun n k' => n.good k' := by
  unfold Machine.step
  split
  · exact Machine.run_safe _ _ h
  · next epoll role all loop id server n how todo knock ears told answers came =>
    split
    -- Nobody waits with this number, or for something else.
    · split
      · next f => exact Machine.search_safe (m := ⟨epoll, role, all, loop, id, server, none, todo, knock, ears, told, answers, came⟩) (Machine.Rest.keep h fun _ _ _ p => p) rfl f rfl _ _
      · exact Machine.Rest.keep h fun _ _ _ p => p
    · next a key whose found =>
      obtain ⟨w, q, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨a', at_, found⟩ := Option.map_eq_some_iff.1 found
      cases found
      obtain ⟨held, ⟨go, _⟩, g⟩ := Machine.Rest.wake h q
      rw [List.append_nil] at g
      exact ⟨(g.perm (go how a at_).2.symm).keep fun _ _ _ p => p, (go how a at_).1⟩
  · next epoll role all loop id server knock ears told answers n came =>
    split
    · next r w q f =>
      split
      · next a e =>
        have ⟨t, ra⟩ := Machine.Rest.take h q
        obtain ⟨held, ⟨_, back, _⟩, g⟩ := t.wake f
        have c := back r a e k (fun _ _ => rfl) ra
        rw [List.append_nil] at g
        exact ⟨(g.perm (List.perm_append_comm.trans c.2.symm)).keep fun _ _ _ p => p, c.1⟩
      · exact broken_safe _ _
    · exact broken_safe _ _
  · next no more yet =>
    have none_ : m.current = none := by
      cases q : m.current with
      | none => rfl
      | some t => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := m; cases q; exact absurd rfl (no _ _ _ _ _ _ _ _ _ _ _ _ _)
    replace h : m.Rest k [] := by unfold Machine.Good at h; rw [none_] at h; exact h
    have sleeps : (m.look.bind Machine.sleep).safe k fun n k' => n.good k' := by
      rw [Talk.safe_bind]
      exact Talk.safe_mono (Machine.look_safe h none_) fun m' k' g => by obtain ⟨rfl, g, n⟩ := g; exact Machine.sleep_safe g n
    split
    · next f =>
      split
      · exact Machine.welcome_safe h none_ f
      · exact sleeps
    · next free =>
      split
      · exact Machine.nextJob_safe h none_
      split
      · next over =>
        simp only [Bool.and_eq_true] at over
        have clean : Next.good (P := P) k .over := by
          obtain ⟨o, total, mine, parts⟩ := h
          refine ⟨m.epoll, m.role.bell, fun fd ne nb => (total fd).2 ?_⟩
          match q : o fd with
          | none => rfl
          | some x =>
            have p := parts x
            cases x with
            | epoll => exact absurd ((p.1 fd).1 q).symm ne
            | bell => exact absurd ((p.1 fd).1 q).symm nb
            | current => exact absurd ((mine.2 fd).1 q) (by simp)
            | server => simp only [Machine.part, free] at p; exact absurd q (p fd)
            | parked i => simp only [Machine.part, Std.HashMap.getElem?_of_isEmpty over.1] at p; exact absurd q (p fd)
            | answer i => simp only [Machine.part, Std.HashMap.getElem?_of_isEmpty over.2] at p; exact absurd q (p fd)
        exact clean
      · exact sleeps

/-- Only epoll and the bell are open, and no task holds anything. -/
theorem Machine.begins {epoll : UInt32} {role : Role P} (cells : Cells P) (current : Option (Live P × Whose)) {k : Kernel}
    (only : ∀ fd, k fd = none ↔ fd ≠ epoll ∧ role.bell ≠ some fd) (two : role.bell ≠ some epoll)
    (kind : ∃ e, k epoll = some e ∧ e.phase = .epoll) (rings : ∀ fd, role.bell = some fd → ∃ e, k fd = some e ∧ e.phase = .bell)
    (none_ : ∀ t, current = some t → t.1.at.fds = []) :
    Machine.Good { epoll := some epoll, role, all := cells.start, current } k := by
  have h : Machine.Rest { epoll := some epoll, role, all := cells.start, current } k [] := by
    refine ⟨fun x => if x = epoll then some .epoll else if role.bell = some x then some .bell else none, fun x => ?_, ⟨.nil, fun x => ?_⟩, fun x => ?_⟩
    · rw [only x]; by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]
    · by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]
    · have nobody {y : Owner} (a : y ≠ .epoll) (b : y ≠ .bell) (fd) :
          ¬ (if fd = epoll then some .epoll else if role.bell = some fd then some .bell else none) = some y := by
        split
        · simpa using Ne.symm a
        · split
          · simpa using Ne.symm b
          · simp
      cases x with
      | current => trivial
      | epoll => exact ⟨fun x => by by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b, @eq_comm _ epoll x], fun _ q => by cases q; exact kind⟩
      | bell =>
        refine ⟨fun x => ?_, rings⟩
        by_cases q : x = epoll
        · subst q; simpa using two
        · by_cases b : role.bell = some x <;> simp [q, b]
      | server => exact nobody (by simp) (by simp)
      | parked i => simp only [Machine.part, Loop.empty, Std.HashMap.getElem?_empty]; exact nobody (by simp) (by simp)
      | answer i => simp only [Machine.part, Std.HashMap.getElem?_empty]; exact nobody (by simp) (by simp)
  unfold Machine.Good
  split
  · exact h
  · next t e =>
    have fds := none_ t e
    have := List.append_eq_nil_iff.1 fds
    exact ⟨by rw [fds]; exact h, Env.all_nil _ this.1, Stack.all_nil _ this.2⟩

theorem hire_safe {α : Type u} (duty : Duty) (a : α) (n : Nat) {k : Kernel} : (hire duty a n).safe k fun x k' => k' = k ∧ ∀ y, x = some y → y = a := by
  induction n with
  | zero => exact ⟨rfl, fun _ e => by cases e; rfl⟩
  | succ n ih => exact ⟨rfl, fun _ _ e => by cases e; exact ih, fun _ => ⟨rfl, fun _ e => by cases e⟩⟩

theorem Prog.start_fds (P : Prog T) : P.start.fds = [] := by
  have nothing : ∀ {s : Sig} (e : s = mainSig P.far) (st : Stack P s), st.fds = [] := fun e st => st.empty (by rw [e]; rfl)
  have none_ (e : Env T P.world.sigs[P.main].needs) : e.fds = [] := Env.fds_noRes (by rw [P.plain]; cases P.far <;> rfl) e
  have a : P.start.env.fds.Perm (Env.fds _) := ((P.body P.main).entry.fits.handles _).map Handle.fd
  rw [none_] at a
  show P.start.env.fds ++ P.start.stack.fds = []
  rw [a.eq_nil]; exact nothing P.plain _

/-- Epoll and a bell, which epoll looks at. Then the machine is as it should be. -/
theorem Prog.bell_safe {fd bell : UInt32} (free : Kernel.empty.set fd (some { phase := .epoll }) bell = none) {next : Except UInt32 UInt32 → Talk (Option (Machine P))}
    (error : ∀ e, next (.error e) = .done none)
    (ok : ∀ {k : Kernel}, (∀ role : Role P, role.bell = some bell → ∀ (cells : Cells P) current, (∀ t, current = some t → t.1.at.fds = []) →
        Machine.Good { epoll := some fd, role, all := cells.start, current } k) →
      (next (.ok 0)).safe k fun m k => ∀ m', m = some m' → m'.Good k) (same : ∀ a, next (.ok a) = next (.ok 0) := by intro _; rfl) :
    (Talk.call (.epollCtl fd .add bell 1 1) next).safe ((Kernel.empty.set fd (some { phase := .epoll })).set bell (some { phase := .bell, nonblocking := true }))
      fun m k => ∀ m', m = some m' → m'.Good k := by
  have ne : bell ≠ fd := by rintro rfl; simp [Kernel.set_same] at free
  refine ⟨by simp [may.eq_def, Kernel.is, Kernel.set, Ne.symm ne, Phase.watchable], fun a k₃ e => ?_, fun e => by rw [error]; exact fun _ q => by cases q⟩
  simp only [after.eq_def, Option.some.injEq] at e
  subst e
  rw [same]
  refine ok fun role rb cells current start => ?_
  refine Machine.begins (role := role) cells _ (fun x => ?_) ?_ ⟨{ phase := .epoll }, ?_, rfl⟩ (fun x e => ?_) start
  · rw [rb]
    by_cases q : x = fd
    · subst q; simp [Kernel.change, Kernel.set, Ne.symm ne]
    · by_cases b : x = bell
      · subst b; simp [Kernel.change, Kernel.set]
      · simp [Kernel.change, Kernel.set, q, b, Kernel.empty, Ne.symm b]
  · rw [rb]; simpa using ne
  · simp [Kernel.change, Kernel.set, Ne.symm ne]
  · rw [rb] at e; cases e; exact ⟨_, by simp [Kernel.change, Kernel.set]; rfl, rfl⟩

/-- It begins well. -/
theorem Prog.boot_safe (P : Prog T) (start_ : Live P) (starts : start_.at = P.start) (cells : Cells P) (duty : Post P → Duty) :
    (P.boot start_ cells duty).safe .empty fun m k => ∀ m', m = some m' → m'.Good k := by
  refine ⟨rfl, fun fd k₁ e => ?_, fun _ _ q => by cases q⟩
  obtain ⟨_, rfl⟩ := give_some e
  have start : ∀ t, some (start_, Whose.main) = some t → t.1.at.fds = [] := fun _ e => by cases e; rw [starts]; exact P.start_fds
  dsimp only
  split
  · intro m' q; cases q
    exact Machine.begins (role := .alone) cells _ (fun x => by by_cases q : x = fd <;> simp [q, Kernel.set, Kernel.empty, Role.bell])
      (by simp [Role.bell]) ⟨_, Kernel.set_same .., rfl⟩ (fun _ e => by cases e) start
  · refine ⟨rfl, fun (crew, bell) k₂ e => ?_, fun _ _ q => by cases q⟩
    obtain ⟨free, rfl⟩ := give_some e
    exact Prog.bell_safe free (fun _ => rfl) fun g => Talk.safe_mono (hire_safe _ _ _) fun x k' g' m' q => by
      obtain ⟨rfl, g'⟩ := g'
      cases g' m' q
      exact g (.first crew bell) rfl cells _ start

/-- And so does each other thread. Nothing is open there. -/
theorem Prog.other_safe (P : Prog T) (cells : Cells P) (crew : Post P) :
    (P.other cells crew).safe .empty fun m k => ∀ m', m = some m' → m'.Good k := by
  intro m' q; cases q
  refine ⟨fun _ => none, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, ⟨.nil, fun _ => by simp⟩, fun x => ?_⟩
  cases x with
  | current => trivial
  | epoll | bell => exact ⟨fun _ => by simp [Role.bell], fun _ q => by cases q⟩
  | server => exact fun _ q => by cases q
  | parked i => simp only [Machine.part, Loop.empty, Std.HashMap.getElem?_empty]; exact fun _ q => by cases q
  | answer i => simp only [Machine.part, Std.HashMap.getElem?_empty]; exact fun _ q => by cases q

/-- The first `n` steps, as one talk with the kernel. -/
def Machine.steps : Nat → Machine P → Talk (Next P)
  | 0, m => .done (.go m)
  | n + 1, m => m.step.bind fun
    | .go m => steps n m
    | end_ => .done end_

/-- The whole talk of a thread that begins like this, up to its first `n` steps. -/
def talkOf (boot : Talk (Option (Machine P))) (n : Nat) : Talk (Option (Next P)) :=
  boot.bind fun
    | some m => (m.steps n).bind fun x => .done (some x)
    | none => .done none
/-- At any moment all that is open belongs to someone. -/
def allGood (x : Option (Next P)) (k : Kernel) : Prop := ∀ y, x = some y → y.good k

theorem run_safe {boot : Talk (Option (Machine P))} (h : boot.safe .empty fun m k => ∀ m', m = some m' → m'.Good k) (n : Nat) :
    (talkOf boot n).safe .empty allGood := by
  unfold talkOf
  rw [Talk.safe_bind]
  refine Talk.safe_mono h fun m k h => ?_
  match m with
  | none => exact fun _ e => by cases e
  | some m =>
    have h := h m rfl
    rw [Talk.safe_bind]
    refine Talk.safe_mono (?_ : (m.steps n).safe k fun x k' => x.good k') fun x k' g y e => by cases e; exact g
    induction n generalizing m k with
    | zero => exact h
    | succ n ih =>
      simp only [Machine.steps, Talk.safe_bind]
      refine Talk.safe_mono (m.step_safe h) fun x k' g => ?_
      match x, g with
      | .go m, g => exact ih k' m (fun _ e => by cases e; exact g) g
      | .over, g => exact g
      | .exit _, g => exact g

/-- **A whole run, however long it is**: from the start, with nothing open, every call is one that we may
make. At any moment all that is open belongs to someone, and at the end only epoll and the bell are left.
This is the first thread. -/
theorem Prog.safe (P : Prog T) (start_ : Live P) (starts : start_.at = P.start) (cells : Cells P) (duty : Post P → Duty) (n : Nat) :
    (talkOf (P.boot start_ cells duty) n).safe .empty allGood := run_safe (P.boot_safe start_ starts cells duty) n

/-- All threads at the beginning, the first one with the number 0. Each will make some number of steps. -/
def Prog.begin (P : Prog T) (start_ : Live P) (cells : Cells P) (duty : Post P → Duty) (crew : Post P) (steps : Nat → Nat) : Nat → Side
  | 0 => ⟨talkOf (P.boot start_ cells duty) (steps 0), .empty, allGood⟩
  | i + 1 => ⟨talkOf (P.other cells crew) (steps (i + 1)), .empty, allGood⟩

/-- **The same for all threads together.** However many there are, in whatever order their calls come, and whatever Linux answers: what is
next is a call that the process may make, and nothing that is open belongs to two threads. What one has given away and nobody has taken yet
lies in `line`, and nobody has it. -/
theorem Prog.threads_safe (P : Prog T) (start_ : Live P) (starts : start_.at = P.start) (cells : Cells P) (duty : Post P → Duty) (crew : Post P)
    (steps : Nat → Nat) {l : Nat → Side} {line : List (UInt32 × Open)} {g : Kernel} (runs : Runs (P.begin start_ cells duty crew steps) [] .empty l line g) :
    Apart l line g ∧ ∀ i {β : Type} (c : Call β) (next : Except UInt32 β → Talk (l i).α), (l i).talk = .call c next → may g c = true := by
  have h := runs.apart (fun i => by cases i <;> rfl) fun
    | 0 => run_safe (P.boot_safe start_ starts cells duty) _
    | i + 1 => run_safe (P.other_safe cells crew) _
  exact ⟨h, fun i _ c next q => h.may i c next q⟩

/-! ## The bytes -/

/-- `send` offers just the bytes that the program gave, and begins something new. -/
theorem perform_send (epoll : Option UInt32) (id : Nat) (busy : Bool) (h : Handle) (data : ByteArray) (u : Unit) :
    ∃ next, perform (T := T) epoll id busy .send (h, data, u) = .call (.send .socket h.fd data 0 true) next := ⟨_, rfl⟩
/-- `sendRest` offers just what is in the connection, and begins nothing new. -/
theorem perform_sendRest (epoll : Option UInt32) (id : Nat) (busy : Bool) (h : Handle) (u : Unit) :
    ∃ next, perform (T := T) epoll id busy .sendRest (h, u) = .call (.send .socket h.fd h.rest h.from_ false) next := ⟨_, rfl⟩

/-- **The bytes, for every program and every way that a run can go:** on all that is open, what Linux has
taken and then what is pending is all that we began to send. -/
theorem Prog.data (P : Prog T) (start_ : Live P) (starts : start_.at = P.start) (cells : Cells P) (duty : Post P → Duty) (n : Nat) {y : Option (Next P)} {k : Kernel} {s : Streams}
    (runs : (talkOf (P.boot start_ cells duty) n).goes .empty (fun _ => {}) y k s) : Linux.Kept k s ∧ ∀ x, y = some x → x.good k :=
  Talk.safe_kept (P.safe start_ starts cells duty n) (fun _ _ e => by cases e) runs
/-- The same for a thread that does jobs. -/
theorem Prog.data_other (P : Prog T) (cells : Cells P) (crew : Post P) (n : Nat) {y : Option (Next P)} {k : Kernel} {s : Streams}
    (runs : (talkOf (P.other cells crew) n).goes .empty (fun _ => {}) y k s) : Linux.Kept k s ∧ ∀ x, y = some x → x.good k :=
  Talk.safe_kept (run_safe (P.other_safe cells crew) n) (fun _ _ e => by cases e) runs

/-- So whoever holds a `connection` knows that Linux has taken all. -/
theorem Holds.all_taken {bases : List Res} {k : Kernel} {s : Streams} {h : Handle} (kept : Linux.Kept k s)
    (holds : Holds bases k .connection h) : (s h.fd).accepted = (s h.fd).asked := by
  obtain ⟨o, ho, tr, _⟩ := holds
  have none_ : o.pending = .empty := isEmpty_iff.1 (by simp only [Res.true, Thing.holds, Bool.and_eq_true] at tr; exact tr.2)
  have := kept _ _ ho
  rwa [none_, ByteArray.append_empty] at this
/-- And an `unsent` has just what is missing. -/
theorem Holds.rest_missing {bases : List Res} {k : Kernel} {s : Streams} {h : Handle} (kept : Linux.Kept k s)
    (holds : Holds bases k .unsent h) : (s h.fd).accepted ++ h.rest.extract h.from_ h.rest.size = (s h.fd).asked := by
  obtain ⟨o, ho, _, w⟩ := holds
  rw [← w.2]; exact kept _ _ ho


end Tsunagi.Core
