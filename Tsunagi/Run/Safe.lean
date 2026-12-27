import Tsunagi.Run.Machine
import Tsunagi.Linux.Data
import Tsunagi.Linux.Threads
/-! **What one may rely on, for every program that the checker accepts, and for every answer of Linux
that the table in `Tsunagi/Linux/Spec.lean` allows:**

- Every system call is one that we may make: never on a closed descriptor or on that of someone else,
  never in the wrong state, and never one that would stop the other tasks by waiting.
- Everything that is open belongs to exactly one task, to the server, or lies in a pool. So nothing leaks.
  When the program is over, only epoll is open, and what lies in the pools.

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
  | .later _, _ => True

section
variable {φ : Res → Handle → Prop} (mono : Mono φ)

theorem Env.all_cons {x : String} {t : Ty} {Γ : Ctx} (a : t.den T) (e : Env T Γ) :
    Env.all (Γ := (x, t) :: Γ) φ (a, e) ↔ t.all φ a ∧ e.all φ := by
  cases t <;> simp [Env.all, Ty.all]

include mono in
theorem Get.all : {Γ Γ' : Ctx} → {x : String} → {t : Ty} → (g : Get Γ x t Γ') → (e : Env T Γ) → e.all φ →
    t.all φ (g.run e).1 ∧ (g.run e).2.all φ
  | _, _, _, _, .val, (_, _), h | _, _, _, _, .later, (_, _), h => ⟨trivial, h⟩
  | _, _, _, _, .res le, (a, _), h => ⟨by simpa [Get.run, Ty.all, Res.thing_pass] using mono _ _ _ le h.1, h.2⟩
  | (_, .val _) :: _, _, _, _, .skip _ g, (_, rest), h | (_, .later _) :: _, _, _, _, .skip _ g, (_, rest), h => Get.all g rest h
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

theorem Env.all_join : {Γ Δ : Ctx} → (a : Env T Γ) → (b : Env T Δ) → a.all φ → b.all φ → (a.join b).all φ
  | [], _, _, _, _, h => h
  | (_, .val _) :: _, _, (_, rest), b, h, h' | (_, .later _) :: _, _, (_, rest), b, h, h' => all_join rest b h h'
  | (_, .res _) :: _, _, (_, rest), b, h, h' => ⟨h.1, all_join rest b h.2 h'⟩

theorem Env.all_rename (f : String → String) : {Γ : Ctx} → (a : Env T Γ) → a.all φ → (a.rename f).all φ
  | [], _, _ => trivial
  | (_, .val _) :: _, (_, rest), h | (_, .later _) :: _, (_, rest), h => all_rename f rest h
  | (_, .res _) :: _, (_, rest), h => ⟨h.1, all_rename f rest h.2⟩
end

/-- If their descriptors did not change, all is still true. -/
theorem Env.all_same {bases : List Res} {k k' : Kernel} : {Γ : Ctx} → (e : Env T Γ) → e.all (Holds bases k) →
    (∀ fd ∈ e.fds, k' fd = k fd) → e.all (Holds bases k')
  | [], _, _, _ => trivial
  | (_, .val _) :: _, (_, rest), h, s | (_, .later _) :: _, (_, rest), h, s => all_same rest h s
  | (_, .res _) :: _, (_, rest), ⟨⟨o, ho, tr, w⟩, h⟩, s =>
    ⟨⟨o, (s _ (by simp [Env.fds, Env.handles])).trans ho, tr, w⟩,
      all_same rest h fun fd m => s fd (by simp only [Env.fds, Env.handles, List.map_cons]; exact .tail _ m)⟩

theorem Env.all_open {bases : List Res} {k : Kernel} : {Γ : Ctx} → (e : Env T Γ) → e.all (Holds bases k) →
    ∀ fd ∈ e.fds, k fd ≠ none
  | [], _, _, _, m => by cases m
  | (_, .val _) :: _, (_, rest), h, fd, m | (_, .later _) :: _, (_, rest), h, fd, m => all_open rest h fd m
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
  | (_, .res _) :: _, h, _ | (_, .later _) :: _, h, _ => by simp [Ctx.noRes, Ty.isOpen] at h

theorem Env.all_nil {φ : Res → Handle → Prop} : {Γ : Ctx} → (e : Env T Γ) → e.fds = [] → e.all φ
  | [], _, _ => trivial
  | (_, .val _) :: _, (_, rest), h | (_, .later _) :: _, (_, rest), h => all_nil rest h
  | (_, .res _) :: _, _, h => by simp [Env.fds, Env.handles] at h

/-! ## Pools -/

def Store.fds : {ps : List Pool} → Store T ps → List UInt32
  | [], _ => []
  | p :: _, (l, rest) => l.map (fun x => (p.res.thing x.2).fd) ++ fds rest
def Store.all (φ : Res → Handle → Prop) : {ps : List Pool} → Store T ps → Prop
  | [], _ => True
  | p :: _, (l, rest) => (∀ x ∈ l, φ p.res (p.res.thing x.2)) ∧ all φ rest

theorem Store.all_same {bases : List Res} {k k' : Kernel} : {ps : List Pool} → (s : Store T ps) → s.all (Holds bases k) →
    (∀ fd ∈ s.fds, k' fd = k fd) → s.all (Holds bases k')
  | [], _, _, _ => trivial
  | _ :: _, (_, rest), h, e =>
    ⟨fun x m => have ⟨o, ho, r⟩ := h.1 x m; ⟨o, (e _ (List.mem_append_left _ (List.mem_map_of_mem m))).trans ho, r⟩,
      all_same rest h.2 fun fd m => e fd (List.mem_append_right _ m)⟩

theorem Store.empty_fds : (ps : List Pool) → (Store.empty (T := T) ps).fds = []
  | [] => rfl
  | _ :: ps => empty_fds ps
theorem Store.empty_all {φ : Res → Handle → Prop} : (ps : List Pool) → (Store.empty (T := T) ps).all φ
  | [] => trivial
  | _ :: ps => ⟨fun _ m => (nomatch m), empty_all ps⟩

theorem Store.put_fds : {ps : List Pool} → {p : Pool} → (at_ : Seat ps p) → (key : Nat) → (a : p.res.den T) → (s : Store T ps) →
    (s.put at_ key a).fds.Perm ((p.res.thing a).fd :: s.fds)
  | _, _, .here, _, _, (_, _) => .refl _
  | _, _, .skip at_, key, a, (_, rest) => ((put_fds at_ key a rest).append_left _).trans List.perm_middle
theorem Store.put_all {φ : Res → Handle → Prop} : {ps : List Pool} → {p : Pool} → (at_ : Seat ps p) → (key : Nat) →
    (a : p.res.den T) → (s : Store T ps) → φ p.res (p.res.thing a) → s.all φ → (s.put at_ key a).all φ
  | _, _, .here, _, _, (_, _), h, hs => ⟨fun x m => by rcases List.mem_cons.1 m with rfl | m
                                                       · exact h
                                                       · exact hs.1 x m, hs.2⟩
  | _, _, .skip at_, key, a, (_, rest), h, hs => ⟨hs.1, put_all at_ key a rest h hs.2⟩

theorem pull_perm {α : Type} (key : Nat) : (l : List (Nat × α)) → {a : α} → {l' : List (Nat × α)} → pull key l = some (a, l') →
    ∃ k, l.Perm ((k, a) :: l')
  | [], _, _, h => by cases h
  | (k, b) :: l, a, l', h => by
    unfold pull at h
    split at h
    · cases h; exact ⟨k, .refl _⟩
    · obtain ⟨⟨c, l''⟩, q, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      obtain ⟨k', p⟩ := pull_perm key l q
      exact ⟨k', (p.cons _).trans (.swap ..)⟩

theorem Store.take_fds : {ps : List Pool} → {p : Pool} → (at_ : Seat ps p) → (key : Nat) → (s : Store T ps) →
    {a : p.res.den T} → {s' : Store T ps} → s.take at_ key = some (a, s') → s.fds.Perm ((p.res.thing a).fd :: s'.fds)
  | _, _, .here, key, (l, rest), a, s', h => by
    obtain ⟨⟨c, l''⟩, q, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨k, p⟩ := pull_perm key l q
    exact (p.map _).append_right _
  | _, _, .skip at_, key, (l, rest), a, s', h => by
    obtain ⟨⟨c, l''⟩, q, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    exact ((take_fds at_ key rest q).append_left _).trans List.perm_middle
theorem Store.take_all {φ : Res → Handle → Prop} : {ps : List Pool} → {p : Pool} → (at_ : Seat ps p) → (key : Nat) → (s : Store T ps) →
    {a : p.res.den T} → {s' : Store T ps} → s.take at_ key = some (a, s') → s.all φ → φ p.res (p.res.thing a) ∧ s'.all φ
  | _, _, .here, key, (l, rest), a, s', h, hs => by
    obtain ⟨⟨c, l''⟩, q, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨k, p⟩ := pull_perm key l q
    exact ⟨hs.1 (k, a) (p.mem_iff.2 (.head _)), fun x m => hs.1 x (p.mem_iff.2 (.tail _ m)), hs.2⟩
  | _, _, .skip at_, key, (l, rest), a, s', h, hs => by
    obtain ⟨⟨c, l''⟩, q, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have := take_all at_ key rest q hs.2
    exact ⟨this.1, hs.1, this.2⟩

/-- **To put something into a pool, or to take it out, neither loses nor doubles anything open.** -/
theorem Pool.put_safe {φ : Res → Handle → Prop} {ps : List Pool} (p : Pool) (at_ : Seat ps p) (e : Env T p.putting.needs)
    (s : Store T ps) (h : e.all φ) (hs : s.all φ) :
    ((p.put at_ e s).1.env.fds ++ (p.put at_ e s).2.fds).Perm (e.fds ++ s.fds) ∧
      (p.put at_ e s).1.env.all φ ∧ (p.put at_ e s).2.all φ := by
  obtain ⟨a, key, u⟩ := e
  by_cases room : s.count at_ < p.most
  · have q : p.put at_ (a, key, u) s = (⟨(0 : Fin 2), ()⟩, s.put at_ key a) := ite_eq_left room
    rw [q]; exact ⟨s.put_fds at_ key a, trivial, s.put_all at_ key a h.1 hs⟩
  · have q : p.put at_ (a, key, u) s = (⟨(1 : Fin 2), a, ()⟩, s) := ite_eq_right room
    rw [q]; exact ⟨.refl _, ⟨h.1, trivial⟩, hs⟩
theorem Pool.take_safe {φ : Res → Handle → Prop} {ps : List Pool} (p : Pool) (at_ : Seat ps p) (e : Env T p.taking.needs)
    (s : Store T ps) (hs : s.all φ) :
    ((p.take at_ e s).1.env.fds ++ (p.take at_ e s).2.fds).Perm (e.fds ++ s.fds) ∧
      (p.take at_ e s).1.env.all φ ∧ (p.take at_ e s).2.all φ := by
  obtain ⟨key, _⟩ := e
  unfold Pool.take
  dsimp only
  split
  · next a s' q =>
    have := s.take_all at_ key q hs
    exact ⟨(s.take_fds at_ key q).symm, ⟨this.1, trivial⟩, this.2⟩
  · exact ⟨.refl _, trivial, hs⟩

/-! ## Tasks -/
variable {P : Prog T}

def Stack.fds : {s : Sig} → Stack P s → List UInt32
  | _, .bottom | _, .job .. => []
  | _, .push _ _ rest _ _ below => rest.fds ++ below.fds
def Stack.all (φ : Res → Handle → Prop) : {s : Sig} → Stack P s → Prop
  | _, .bottom | _, .job .. => True
  | _, .push _ _ rest _ _ below => rest.all φ ∧ below.all φ

def At.fds (a : At P) : List UInt32 := a.env.fds ++ a.stack.fds
def At.all (φ : Res → Handle → Prop) (a : At P) : Prop := a.env.all φ ∧ a.stack.all φ

/-- Whoever called a part without exits, and all their callers, left nothing open. -/
theorem Stack.empty : {s : Sig} → (st : Stack P s) → s.outs.isEmpty = true → st.fds = []
  | _, .bottom, _ | _, .job .., _ => rfl
  | _, .push _ block rest same whole below, h => by
    simp only [Stack.fds, List.append_eq_nil_iff]
    exact ⟨Env.fds_noRes (block.closed (Bool.or_eq_true_iff.2 (.inl (same ▸ h)))) rest, below.empty (whole h)⟩

theorem Stack.all_same {bases : List Res} {k k' : Kernel} : {s : Sig} → (st : Stack P s) → st.all (Holds bases k) →
    (∀ fd ∈ st.fds, k' fd = k fd) → st.all (Holds bases k')
  | _, .bottom, _, _ | _, .job .., _, _ => trivial
  | _, .push _ _ rest _ _ below, h, s =>
    ⟨rest.all_same h.1 fun fd m => s fd (List.mem_append_left _ m), below.all_same h.2 fun fd m => s fd (List.mem_append_right _ m)⟩
theorem Stack.all_open {bases : List Res} {k : Kernel} : {s : Sig} → (st : Stack P s) → st.all (Holds bases k) →
    ∀ fd ∈ st.fds, k fd ≠ none
  | _, .bottom, _, _, m | _, .job .., _, _, m => by cases m
  | _, .push _ _ rest _ _ below, h, fd, m => by
    rcases List.mem_append.1 m with m | m
    · exact rest.all_open h.1 fd m
    · exact below.all_open h.2 fd m

theorem Stack.all_nil {φ : Res → Handle → Prop} : {s : Sig} → (st : Stack P s) → st.fds = [] → st.all φ
  | _, .bottom, _ | _, .job .., _ => trivial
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
  rw [Env.handles_join, Env.handles_rename] at this
  have := (this.map (·.fd)).append_right stack.fds
  rw [List.map_append, List.append_assoc] at this
  exact this

theorem Did.go_all {φ : Res → Handle → Prop} (mono : Mono φ) (h : d.env.all φ) (r : rest.all φ) (s : stack.all φ) :
    (d.go block rest stack).all φ :=
  ⟨Fits.all mono _ _ (Env.all_join _ _ (Env.all_rename _ _ h) r), s⟩
end

/-- Whoever comes back holds what it gives and what was left. A thread that is done with its job holds nothing. -/
theorem Stack.leave_good {φ : Res → Handle → Prop} (mono : Mono φ) : {s : Sig} → (st : Stack P s) → (d : Did T s) →
    d.env.all φ → st.all φ → match st.leave d with
      | .inl a => a.fds.Perm (d.env.fds ++ st.fds) ∧ a.all φ
      | .inr _ => d.env.fds ++ st.fds = []
  | _, .bottom, d, _, _ => d.outcome.elim0
  | _, .job _ part plain _, d, _, _ => by
    simp only [Sig.plain, Bool.and_eq_true, List.all_eq_true] at plain
    simp only [Stack.leave, Stack.fds, List.append_nil]
    exact Env.fds_noRes (plain.2 _ (List.get_mem _ d.outcome)) _
  | _, .push _ block rest same _ below, d, h, h' => by
    subst same; exact ⟨d.go_fds block rest below, d.go_all block rest below mono h h'.1 h'.2⟩

/-! ## One node -/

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

def Turn.good (busy : Bool) (k : Kernel) (old : List UInt32) (k' : Kernel) : Turn P → Prop
  | .go a => a.good k old k'
  | .wait _ ready timeout => ready.good k old k' ∧ timeout.good k old k'
  | .listen _ _ ready told timeout => ready.good k old k' ∧ told.good k old k' ∧ timeout.good k old k'
  | .tell _ a => a.good k old k'
  | .serve listener _ connection err => busy = false ∧ listener.known = true ∧
      (∀ why, (err why).good k old k' ∧ listener.fd ∈ (err why).fds) ∧
      Holds P.bases k' .listener listener ∧
      ∀ c, (connection c).fds = [c.fd] ∧ ∀ k, Holds P.bases k .connection c → (connection c).all (Holds P.bases k)
  | .split here new => old = [] ∧ k' = k ∧ (here.fds = [] ∧ here.all (Holds P.bases k)) ∧ new.fds = [] ∧ new.all (Holds P.bases k)
  | .finish | .report _ => old = [] ∧ k' = k
  -- Whatever the other thread says, the task has what it had.
  | .begin _ a | .forget _ a => a.good k old k'
  | .await _ back => k' = k ∧ old.Nodup ∧ (∀ fd ∈ old, k fd ≠ none) ∧ ∀ r a, back r = some a → a.good k old k'
  | .apart _ back here => here.good k old k' ∧ ∀ r a, back r = some a → a.good k old k'
  | .exit _ => True

/-- Either the pools are as they were, or something went from one to the other and the kernel does not know. -/
def Out.good (busy : Bool) (k : Kernel) (old : List UInt32) (pools : Store T P.world.pools) (k' : Kernel) (out : Shared P × Turn P) : Prop :=
  (out.1.pools = pools ∧ out.2.good busy k old k') ∨
  ∃ a, out.2 = .go a ∧ k' = k ∧ a.all (Holds P.bases k) ∧ out.1.pools.all (Holds P.bases k) ∧
    (a.fds ++ out.1.pools.fds).Perm (old ++ pools.fds)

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

theorem At.node_safe {k : Kernel} {epoll : UInt32} {eo : Open} (he : k epoll = some eo) (ep : eo.phase = .epoll)
    (all : Shared P) (id : Nat) (busy : Bool) {part : Fin P.world.sigs.size} {Γ : Ctx}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs P.world.sigs[part].outs Γ) (rest : Env T block.rest)
    (stack : Stack P P.world.sigs[part]) {s : Sig} (op : Op P.world (P.world.homes part) s) (e : Env T s.needs)
    (same : s = block.sig) (whole : op.wholeTask = true → P.world.sigs[part].outs.isEmpty = true)
    (closed : (s.outs.isEmpty || op.forks) = true → block.rest.noRes = true)
    (h : e.all (Holds P.bases k)) (r : rest.all (Holds P.bases k)) (st : stack.all (Holds P.bases k))
    (once : (e.fds ++ (rest.fds ++ stack.fds)).Nodup) (hp : all.pools.all (Holds P.bases k)) :
    (At.turn.node epoll id busy all block rest stack op e same whole).safe k
      fun out k' => Out.good busy k (e.fds ++ (rest.fds ++ stack.fds)) all.pools k' out := by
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
  -- What goes into a pool or comes out.
  have moves (d : Did T s) (pools : Store T P.world.pools) (g : (d.env.fds ++ pools.fds).Perm (e.fds ++ all.pools.fds) ∧
      d.env.all (Holds P.bases k) ∧ pools.all (Holds P.bases k)) :
      Out.good busy k (e.fds ++ (rest.fds ++ stack.fds)) all.pools k
        (({ all with pools } : Shared P), .go ((same ▸ d : Did T block.sig).go block rest stack)) := by
    subst same
    refine .inr ⟨_, rfl, rfl, d.go_all block rest stack Holds.mono g.2.1 r st, g.2.2, ?_⟩
    have a := d.go_fds block rest stack
    have b := g.1
    rw [List.perm_iff_count] at a b ⊢
    intro x
    have a := a x; have b := b x
    simp only [List.count_append] at a b ⊢
    omega
  have fine := (List.nodup_append.1 once).1
  have nothing (o : (s.outs.isEmpty || op.forks) = true) (w : op.wholeTask = true) : rest.fds = [] ∧ stack.fds = [] :=
    ⟨Env.fds_noRes (closed o) rest, stack.empty (whole w)⟩
  have base (i : Fin P.world.states.length) : P.bases[(i : Nat)]? = some P.world.states[i].base := by simp [Prog.bases]
  cases op with
  | act a =>
    simp only [At.turn.node, Talk.safe_bind]
    refine Talk.safe_mono (perform_safe he ep id busy a e h fine) fun step k' g => .inl ⟨rfl, ?_⟩
    cases step with
    | did d => exact goes d g
    | wait _ ready timeout => exact ⟨goes ready g.1, goes timeout g.2⟩
    | listen _ _ ready told timeout => exact ⟨goes ready g.1, goes told g.2.1, goes timeout g.2.2⟩
    | tell _ d => exact goes d g
    | exit _ => trivial
    | split here new =>
      obtain ⟨⟨f, w⟩, none, rfl, ⟨hf, ha⟩, nf, na⟩ := g
      have clean := nothing (Bool.or_eq_true_iff.2 (.inr f)) w
      have go (d : Did T s) (fds : d.env.fds = []) (all : d.env.all (Holds P.bases k')) :
          ((same ▸ d : Did T block.sig).go block rest stack).fds = [] ∧ ((same ▸ d : Did T block.sig).go block rest stack).all (Holds P.bases k') := by
        subst same
        refine ⟨?_, d.go_all block rest stack Holds.mono all r st⟩
        have := d.go_fds block rest stack
        rw [fds, clean.1, clean.2] at this
        exact List.perm_nil.1 this
      exact ⟨by rw [none, clean.1, clean.2]; rfl, rfl, go here hf ha, go new nf na⟩
    | finish =>
      obtain ⟨⟨o, w⟩, none, rfl⟩ := g
      have := nothing (by simp [o]) w
      exact ⟨by rw [none, this.1, this.2]; rfl, rfl⟩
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
    exact .inl ⟨rfl, goes _ (still _)⟩
  | call callee =>
    refine .inl ⟨rfl, ⟨Fits.all Holds.mono _ _ h, r, st⟩, ?_⟩
    exact (Changed.same k once).perm (.refl _)
      (((P.body callee).entry.fits.handles e).map (·.fd) |>.symm.append_right _)
  | apart callee plain ends =>
    refine .inl ⟨rfl, ⟨⟨Fits.all Holds.mono _ _ h, r, st⟩, ?_⟩, fun x a got => ?_⟩
    · exact (Changed.same k once).perm (.refl _)
        (((P.body callee).entry.fits.handles e).map (·.fd) |>.symm.append_right _)
    · dsimp only at got
      split at got <;> cases got
      simp only [Sig.plain, Bool.and_eq_true, List.all_eq_true] at plain
      refine goes _ ⟨Env.all_noRes (plain.2 _ (List.get_mem _ _)) _, ?_⟩
      rw [Env.fds_noRes (plain.2 _ (List.get_mem _ _)), Env.fds_noRes plain.1]; exact Changed.same k .nil
  | begin callee plain ends =>
    simp only [Sig.plain, Bool.and_eq_true] at plain
    have none_ : e.fds = [] := Env.fds_noRes plain.1 e
    refine .inl ⟨rfl, goes _ ⟨trivial, ?_⟩⟩
    show Changed k e.fds k []
    rw [none_]; exact Changed.same k .nil
  | await callee plain ends =>
    refine .inl ⟨rfl, rfl, once, fun fd m => (List.mem_append.1 m).elim (e.all_open h fd) (there fd), fun x a got => ?_⟩
    dsimp only at got
    split at got <;> cases got
    simp only [Sig.plain, Bool.and_eq_true, List.all_eq_true] at plain
    exact goes _ ⟨Env.all_noRes (plain.2 _ (List.get_mem _ _)) _, by
      rw [show (Did.awaited _ _).env.fds = [] from Env.fds_noRes (plain.2 _ (List.get_mem _ _)) _]; exact Changed.same k .nil⟩
  | forget callee => exact .inl ⟨rfl, goes _ ⟨trivial, Changed.same k .nil⟩⟩
  | make i mine =>
    exact .inl ⟨rfl, goes _ ⟨State.make_all k _ i (base i) e h, by
      have : (P.world.states[i].make i e).env.fds = e.fds := congrArg (List.map Handle.fd) (State.make_handles P.world.states[i] i e)
      rw [this]; exact Changed.same k fine⟩⟩
  | open_ i mine =>
    exact .inl ⟨rfl, goes _ ⟨State.open_all k _ i (base i) e h, by
      have : (P.world.states[i].open i e).env.fds = e.fds := congrArg (List.map Handle.fd) (State.open_handles P.world.states[i] i e)
      rw [this]; exact Changed.same k fine⟩⟩
  | put seat mine => exact moves _ _ (Pool.put_safe _ seat e all.pools h hp)
  | take seat mine => exact moves _ _ (Pool.take_safe _ seat e all.pools hp)

theorem At.turn_safe {k : Kernel} {epoll : UInt32} {eo : Open} (he : k epoll = some eo) (ep : eo.phase = .epoll)
    (all : Shared P) (id : Nat) (busy : Bool) (a : At P) (h : a.all (Holds P.bases k)) (once : a.fds.Nodup)
    (hp : all.pools.all (Holds P.bases k)) :
    (a.turn all epoll id busy).safe k fun out k' => Out.good busy k a.fds all.pools k' out := by
  match a with
  | ⟨part, .exit e, env, stack⟩ =>
    have g := stack.leave_good Holds.mono ⟨e, env⟩ h.1 h.2
    refine .inl ⟨rfl, ?_⟩
    dsimp only
    split at g <;> rename_i q <;> simp only [q]
    · exact ⟨g.2, (Changed.same k once).perm (.refl _) g.1.symm⟩
    · exact ⟨g, rfl⟩
  | ⟨part, .node i, env, stack⟩ =>
    let block := (P.body part).block i
    have took := block.take.all Holds.mono env h.1
    have p : ((block.take.run env).1.fds ++ ((block.take.run env).2.fds ++ stack.fds)).Perm (At.fds ⟨part, .node i, env, stack⟩) := by
      have := ((block.take.handles env).map (·.fd)).append_right stack.fds
      rw [List.map_append, List.append_assoc] at this
      exact this
    refine Talk.safe_mono (At.node_safe he ep all id busy block _ stack block.op _ rfl block.whole block.closed
      took.1 took.2 h.2 (p.nodup_iff.2 once) hp) fun out k' g => ?_
    rcases g with ⟨e, g⟩ | ⟨a, e, e', h, h', q⟩
    case inr => exact .inr ⟨a, e, e', h, h', q.trans (p.append_right _)⟩
    refine .inl ⟨e, ?_⟩
    clear e
    match out, g with
    | (_, .go _), g => exact ⟨g.1, g.2.perm p (.refl _)⟩
    | (_, .wait ..), g => exact ⟨⟨g.1.1, g.1.2.perm p (.refl _)⟩, ⟨g.2.1, g.2.2.perm p (.refl _)⟩⟩
    | (_, .listen ..), g => exact ⟨⟨g.1.1, g.1.2.perm p (.refl _)⟩, ⟨g.2.1.1, g.2.1.2.perm p (.refl _)⟩, ⟨g.2.2.1, g.2.2.2.perm p (.refl _)⟩⟩
    | (_, .tell ..), g => exact ⟨g.1, g.2.perm p (.refl _)⟩
    | (_, .serve ..), g => exact ⟨g.1, g.2.1, fun why => ⟨⟨(g.2.2.1 why).1.1, (g.2.2.1 why).1.2.perm p (.refl _)⟩, (g.2.2.1 why).2⟩, g.2.2.2⟩
    | (_, .split ..), g => exact ⟨by have := g.1; rw [this] at p; exact List.nil_perm.1 p, g.2⟩
    | (_, .finish), g => exact ⟨by have := g.1; rw [this] at p; exact List.nil_perm.1 p, g.2⟩
    | (_, .report _), g => exact ⟨by have := g.1; rw [this] at p; exact List.nil_perm.1 p, g.2⟩
    | (_, .apart ..), g => exact ⟨⟨g.1.1, g.1.2.perm p (.refl _)⟩, fun x a q => have g := g.2 x a q; ⟨g.1, g.2.perm p (.refl _)⟩⟩
    | (_, .begin ..), g | (_, .forget ..), g => exact ⟨g.1, g.2.perm p (.refl _)⟩
    | (_, .await ..), ⟨same, once, there, g⟩ =>
      exact ⟨same, p.nodup_iff.1 once, fun fd m => there fd (p.mem_iff.2 m), fun x a q => have g := g x a q; ⟨g.1, g.2.perm p (.refl _)⟩⟩
    | (_, .exit _), _ => trivial

/-! ## The whole machine -/

/-- To whom a descriptor belongs. -/
inductive Owner | epoll | bell | current | server | pool | parked (id : Nat) deriving DecidableEq

/-- A task owns exactly what it holds. -/
structure Owns (k : Kernel) (o : UInt32 → Option Owner) (x : Owner) (a : At P) : Prop where
  all : a.all (Holds P.bases k)
  once : a.fds.Nodup
  mine : ∀ fd, o fd = some x ↔ fd ∈ a.fds

theorem Owns.move {k k' : Kernel} {o o' : UInt32 → Option Owner} {x y : Owner} {a : At P} (h : Owns k o x a)
    (to : ∀ fd, o' fd = some y ↔ o fd = some x) (same : ∀ fd, o fd = some x → k' fd = k fd) : Owns k' o' y a :=
  ⟨a.all_same h.all fun fd m => same fd ((h.mine fd).2 m), h.once, fun fd => (to fd).trans (h.mine fd)⟩

/-- The pools own exactly what lies in them. -/
structure Kept (k : Kernel) (o : UInt32 → Option Owner) (s : Store T P.world.pools) : Prop where
  all : s.all (Holds P.bases k)
  once : s.fds.Nodup
  mine : ∀ fd, o fd = some .pool ↔ fd ∈ s.fds

theorem Kept.move {k k' : Kernel} {o o' : UInt32 → Option Owner} {s : Store T P.world.pools} (h : Kept k o s)
    (to : ∀ fd, o' fd = some .pool ↔ o fd = some .pool) (same : ∀ fd, o fd = some .pool → k' fd = k fd) : Kept k' o' s :=
  ⟨s.all_same h.all fun fd m => same fd ((h.mine fd).2 m), h.once, fun fd => (to fd).trans (h.mine fd)⟩

structure Server.good (k : Kernel) (o : UInt32 → Option Owner) (s : Server P) : Prop where
  owns : ∀ why, Owns k o .server (s.err why)
  listener : Holds P.bases k .listener s.listener
  known : s.listener.known = true
  mine : ∀ why, s.listener.fd ∈ (s.err why).fds
  connection : ∀ c, (s.connection c).fds = [c.fd] ∧ ∀ k, Holds P.bases k .connection c → (s.connection c).all (Holds P.bases k)

/-- What is always true between two steps. -/
structure Machine.Good (m : Machine P) (k : Kernel) (o : UInt32 → Option Owner) : Prop where
  /-- All that is open belongs to someone. -/
  total : ∀ fd, k fd = none ↔ o fd = none
  epoll : ∀ fd, o fd = some .epoll ↔ fd = m.epoll
  kind : ∃ e, k m.epoll = some e ∧ e.phase = .epoll
  bell : ∀ fd, o fd = some .bell ↔ m.role.bell = some fd
  rings : ∀ fd, m.role.bell = some fd → ∃ e, k fd = some e ∧ e.phase = .bell
  current : ∀ t, m.current = some t → Owns k o .current t.1
  idle : m.current = none → ∀ fd, o fd ≠ some .current
  server : ∀ s, m.server = some s → s.good k o
  alone : m.server = none → ∀ fd, o fd ≠ some .server
  parked : ∀ id w, m.loop.tasks[id]? = some w → id < m.id ∧ ∀ how a, w.task.go how = some a → Owns k o (.parked id) a
  real : ∀ fd id, o fd = some (.parked id) → m.loop.tasks[id]? ≠ none
  pools : Kept k o m.all.pools

/-- What a step may lead to. -/
def Next.good (k : Kernel) : Next P → Prop
  | .go m => ∃ o, m.Good k o
  -- Only epoll and the bell are open, and what lies in the pools.
  | .over left => ∃ epoll bell, ∀ fd, fd ≠ epoll → some fd ≠ bell → fd ∉ left.fds → k fd = none
  | .exit _ => True

/-- The owners after a task has changed what it holds, and got the name `y`. -/
def handOver (o : UInt32 → Option Owner) (old new : List UInt32) (y : Owner) : UInt32 → Option Owner :=
  fun fd => if fd ∈ new then some y else if fd ∈ old then none else o fd

section
variable {k k' : Kernel} {o : UInt32 → Option Owner} {a b : At P} {y : Owner}

theorem handOver_other (h : Owns k o .current a) (total : ∀ fd, k fd = none ↔ o fd = none) {new : List UInt32}
    (c : Changed k a.fds k' new) {x : Owner} (nc : x ≠ .current) (ny : x ≠ y) (fd : UInt32) :
    (handOver o a.fds new y fd = some x ↔ o fd = some x) ∧ (o fd = some x → k' fd = k fd) := by
  by_cases hx : o fd = some x
  · have m : fd ∉ a.fds := fun m => by have := (h.mine fd).2 m; rw [hx] at this; exact nc (Option.some.inj this)
    have n : fd ∉ new := fun n => by
      have := (total fd).1 ((c.opened fd n).resolve_left m); rw [hx] at this; cases this
    simp [handOver, m, n, hx, c.others fd m n]
  · refine ⟨⟨fun e => ?_, fun e => absurd e hx⟩, fun e => absurd e hx⟩
    unfold handOver at e
    split at e
    · exact absurd (Option.some.inj e).symm ny
    · split at e
      · cases e
      · exact absurd e hx

theorem handOver_total (total : ∀ fd, k fd = none ↔ o fd = none) {new : List UInt32}
    (c : Changed k a.fds k' new) (there : ∀ fd ∈ new, k' fd ≠ none) (fd : UInt32) :
    k' fd = none ↔ handOver o a.fds new y fd = none := by
  unfold handOver
  split
  · next n => simp [there fd n]
  · next n =>
    split
    · next m => simp [c.closed fd m n]
    · next m => rw [c.others fd m n]; exact total fd

theorem handOver_mine (none_ : ∀ fd, fd ∉ a.fds → o fd ≠ some y) {new : List UInt32} (fd : UInt32) :
    handOver o a.fds new y fd = some y ↔ fd ∈ new := by
  unfold handOver
  split
  · next n => simp [n]
  · next n =>
    split
    · simp [n]
    · next m => simp [n, none_ fd m]
end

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

/-- What does a job begins with nothing open. -/
theorem Job.start_fds (j : Job P) (here : Bool) : (j.start here).fds = [] := by
  have p := j.plain
  simp only [Sig.plain, Bool.and_eq_true] at p
  have a := ((P.body j.part).entry.fits.handles j.env).map Handle.fd
  have none_ : j.env.fds = [] := Env.fds_noRes p.1 _
  show Env.fds _ ++ [] = []
  rw [List.append_nil]
  exact List.perm_nil.1 (a.trans (by show Env.fds _ |>.Perm []; rw [none_]))

/-- A new task that holds nothing changes nothing for the others. -/
theorem Machine.Good.join {m : Machine P} {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o) (new : At P) (none_ : new.fds = []) :
    Machine.Good { m with loop := m.loop.park m.id 0 ⟨onEvent new new new, none, false⟩, id := m.id + 1 } k o :=
  have free (fd) : o fd ≠ some (.parked m.id) := fun f => by
    match q : m.loop.tasks[m.id]? with
    | none => exact h.real fd m.id f q
    | some w => exact Nat.lt_irrefl _ (h.parked m.id w q).1
  { h with
    parked := fun i w f => by
      simp only [Loop.park, Std.HashMap.getElem?_insert] at f
      split at f
      · next e =>
        cases f; have e : m.id = i := by simpa using e
        subst e
        refine ⟨Nat.lt_succ_self _, fun how b e => ?_⟩
        have : b = new := by cases how <;> cases e <;> rfl
        have n := List.append_eq_nil_iff.1 none_
        rw [this]; exact ⟨⟨Env.all_nil _ n.1, Stack.all_nil _ n.2⟩, by rw [none_]; exact .nil, fun fd => by rw [none_]; simpa using free fd⟩
      · exact ⟨Nat.lt_succ_of_lt (h.parked i w f).1, (h.parked i w f).2⟩
    real := fun fd i f => by
      simp only [Loop.park, Std.HashMap.getElem?_insert]
      split
      · simp
      · exact h.real fd i f }

theorem Machine.run_safe (m : Machine P) (t : At P × Bool) {k : Kernel} {o : UInt32 → Option Owner}
    (h : Machine.Good { m with current := some t } k o) : (Machine.run m t).safe k fun n k' => n.good k' := by
  obtain ⟨epoll, role, all, loop, id, server, cur, todo, knock, ears, told, futures⟩ := m
  obtain ⟨a, counts⟩ := t
  obtain ⟨e, he, ep⟩ := h.kind
  have own := h.current _ rfl
  dsimp only at own he
  simp only [Machine.run, Talk.safe_bind]
  refine Talk.safe_mono (At.turn_safe he ep all id server.isSome a own.all own.once h.pools.all) fun out k' g => ?_
  have only (fd) (n : fd ∉ a.fds) : o fd ≠ some .current := fun x => n ((own.mine fd).1 x)
  have ep' {y : Owner} {new} (c : Changed k a.fds k' new) (ny : Owner.epoll ≠ y) :
      (∀ fd, handOver o a.fds new y fd = some .epoll ↔ fd = epoll) ∧ ∃ e, k' epoll = some e ∧ e.phase = .epoll := by
    have x := handOver_other own h.total c (x := .epoll) (by simp) ny
    exact ⟨fun fd => (x fd).1.trans (h.epoll fd), e, ((x epoll).2 ((h.epoll epoll).2 rfl)).trans he, ep⟩
  have bell' {y : Owner} {new} (c : Changed k a.fds k' new) (ny : Owner.bell ≠ y) :
      (∀ fd, handOver o a.fds new y fd = some .bell ↔ role.bell = some fd) ∧ ∀ fd, role.bell = some fd → ∃ e, k' fd = some e ∧ e.phase = .bell := by
    have x := handOver_other own h.total c (x := .bell) (by simp) ny
    refine ⟨fun fd => (x fd).1.trans (h.bell fd), fun fd r => ?_⟩
    obtain ⟨e, he, ep⟩ := h.rings fd r
    exact ⟨e, ((x fd).2 ((h.bell fd).2 r)).trans he, ep⟩
  have parked' {y : Owner} {new} (c : Changed k a.fds k' new) (i : Nat) (ny : Owner.parked i ≠ y) (w) (f : loop.tasks[i]? = some w) :
      ∀ how b, w.task.go how = some b → Owns k' (handOver o a.fds new y) (.parked i) b :=
    have x := handOver_other own h.total c (x := .parked i) (by simp) ny
    have p := h.parked i w f
    fun how b e => (p.2 how b e).move (fun fd => (x fd).1) (fun fd => (x fd).2)
  have server' {y : Owner} {new} (c : Changed k a.fds k' new) (ny : Owner.server ≠ y) (s) (f : server = some s) :
      s.good k' (handOver o a.fds new y) :=
    have x := handOver_other own h.total c (x := .server) (by simp) ny
    have p := h.server s f
    have ⟨q, hq, r⟩ := p.listener
    ⟨fun why => (p.owns why).move (fun fd => (x fd).1) (fun fd => (x fd).2),
      ⟨q, ((x _).2 (((p.owns default).mine _).2 (p.mine default))).trans hq, r⟩, p.known, p.mine, p.connection⟩
  have gone {y : Owner} {new} (ny : Owner.current ≠ y) (fd) : handOver o a.fds new y fd ≠ some .current := by
    unfold handOver
    split
    · simpa using Ne.symm ny
    · split
      · simp
      · next m => exact only fd m
  have pools' {y : Owner} {new} (c : Changed k a.fds k' new) (ny : Owner.pool ≠ y) : Kept k' (handOver o a.fds new y) all.pools :=
    have x := handOver_other own h.total c (x := .pool) (by simp) ny
    h.pools.move (fun fd => (x fd).1) (fun fd => (x fd).2)
  obtain ⟨all', turn⟩ := out
  -- To say something to other threads touches nothing that is open.
  have says {c : Call UInt32} {n : Next P} (m : may k' c = true) (a : ∀ x, after k' c x = some k') (f : ∀ e, failed k' c e = k') (g : n.good k') :
      (Talk.call c fun _ => .done n).safe k' fun n k' => n.good k' :=
    ⟨m, fun x k₂ e => by rw [a x] at e; cases e; exact g, fun e => by rw [f e]; exact g⟩
  rcases g with ⟨e, g⟩ | ⟨b, e, e', all, hp, p⟩
  case inr =>
    -- Something went between the task and a pool.
    dsimp only at e hp p; subst e; subst e'
    suffices Next.good k' (.go ⟨epoll, role, all', loop, id, server, some (b, counts), todo, knock, ears, told, futures⟩) by cases role <;> exact this
    have pool := h.pools.mine; dsimp only at pool
    have was (fd) : fd ∈ b.fds ∨ fd ∈ all'.pools.fds ↔ o fd = some .current ∨ o fd = some .pool := by
      rw [own.mine, pool, ← List.mem_append, ← List.mem_append]; exact p.mem_iff
    have once := p.nodup_iff.2 (List.nodup_append.2 ⟨own.once, h.pools.once, fun x m y n e => by
      have a := (own.mine x).2 m; have b := (pool y).2 n; rw [← e, a] at b; cases b⟩)
    have ⟨once, once', apart⟩ := List.nodup_append.1 once
    let o' : UInt32 → Option Owner := fun fd => if fd ∈ b.fds then some .current else if fd ∈ all'.pools.fds then some .pool else o fd
    have keep {x : Owner} (nc : x ≠ .current) (np : x ≠ .pool) (fd) : o' fd = some x ↔ o fd = some x := by
      have w := was fd
      by_cases m : fd ∈ b.fds
      · rcases w.1 (.inl m) with w | w <;> simp [o', m, w, Ne.symm nc, Ne.symm np]
      · by_cases n : fd ∈ all'.pools.fds
        · rcases w.1 (.inr n) with w | w <;> simp [o', m, n, w, Ne.symm nc, Ne.symm np]
        · simp [o', m, n]
    exact ⟨o', {
      total := fun fd => by
        have w := was fd
        rw [h.total fd]
        by_cases m : fd ∈ b.fds
        · rcases w.1 (.inl m) with w | w <;> simp [o', m, w]
        · by_cases n : fd ∈ all'.pools.fds
          · rcases w.1 (.inr n) with w | w <;> simp [o', m, n, w]
          · simp [o', m, n]
      epoll := fun fd => (keep (by simp) (by simp) fd).trans (h.epoll fd)
      kind := h.kind
      bell := fun fd => (keep (by simp) (by simp) fd).trans (h.bell fd)
      rings := h.rings
      current := fun _ e => by
        cases e
        refine ⟨all, once, fun fd => ?_⟩
        have w := was fd
        by_cases m : fd ∈ b.fds
        · simp [o', m]
        · by_cases n : fd ∈ all'.pools.fds
          · simp [o', m, n]
          · simp only [m, n, false_or, false_iff, not_or] at w
            simp [o', m, n, w.1]
      idle := fun e => by cases e
      server := fun s e => have g := h.server s e
        ⟨fun why => (g.owns why).move (keep (by simp) (by simp)) (fun _ _ => rfl), g.listener, g.known, g.mine, g.connection⟩
      alone := fun e y => mt (keep (by simp) (by simp) y).1 (h.alone e y)
      parked := fun i w f => have p := h.parked i w f
        ⟨p.1, fun how b e => (p.2 how b e).move (keep (by simp) (by simp)) (fun _ _ => rfl)⟩
      real := fun fd i f => h.real fd i ((keep (by simp) (by simp) fd).1 f)
      pools := ⟨hp, once', fun fd => by
        have w := was fd
        by_cases m : fd ∈ b.fds
        · have : fd ∉ all'.pools.fds := fun n => apart fd m fd n rfl
          simp [o', m, this]
        · by_cases n : fd ∈ all'.pools.fds
          · simp [o', m, n]
          · simp only [m, n, false_or, false_iff, not_or] at w
            simp [o', m, n, w.2]⟩ }⟩
  obtain ⟨cells', pools⟩ := all'
  dsimp only at e; subst e
  -- A task that waits.
  have waits (p : Parked P) (until_ : Nat) (ears : Ears) (futures : Futures P) (new : List UInt32) (open_ : ∀ fd ∈ new, k' fd ≠ none)
      (c : Changed k a.fds k' new) (g : ∀ how b, p.go how = some b → b.good k a.fds k') :
      Next.good k' (.go ⟨epoll, role, ⟨cells', all.pools⟩, loop.park id until_ p, id + 1, server, none, todo, knock, ears, told, futures⟩) := by
    -- All ways hold the same things, since each has all that is open.
    have free (fd) : o fd ≠ some (.parked id) := fun f => by
      match q : loop.tasks[id]? with
      | none => exact h.real fd id f q
      | some w => exact Nat.lt_irrefl _ (h.parked id w q).1
    have mine := handOver_mine (o := o) (a := a) (y := .parked id) (fun fd _ => free fd) (new := new)
    exact ⟨handOver o a.fds new (.parked id), {
      total := handOver_total h.total c open_
      epoll := (ep' c (by simp)).1
      kind := (ep' (y := (.parked id)) c (by simp)).2
      bell := (bell' c (by simp)).1
      rings := (bell' (y := (.parked id)) c (by simp)).2
      current := fun _ e => by cases e
      idle := fun _ => gone (by simp)
      server := server' c (by simp)
      alone := fun e fd => mt ((handOver_other own h.total c (by simp) (by simp)) fd).1.1 (h.alone e fd)
      pools := pools' c (by simp)
      parked := fun i w f => by
        simp only [Loop.park, Std.HashMap.getElem?_insert] at f
        split at f
        · next e =>
          cases f; have e : id = i := by simpa using e
          subst e
          exact ⟨Nat.lt_succ_self _, fun how b e => have g := g how b e
            ⟨g.1, g.2.once, fun fd => (mine fd).trans (only_one open_ c (b.all_open g.1) g.2 fd)⟩⟩
        · next e =>
          have e : i ≠ id := fun x => e (by simp [x])
          exact ⟨Nat.lt_succ_of_lt (h.parked i w f).1, parked' c i (by simpa using e) w f⟩
      real := fun fd i f => by
        simp only [Loop.park, Std.HashMap.getElem?_insert]
        split
        · simp
        · next e =>
          have e : i ≠ id := fun x => e (by simp [x])
          exact h.real fd i (((handOver_other own h.total c (by simp) (by simpa using e)) fd).1.1 f) }⟩
  -- A task that goes on.
  have on (b : At P) (id' : Nat) (le : id ≤ id') (ears : Ears) (told : List Nat) (futures : Futures P) (g : b.good k a.fds k') :
      Next.good k' (.go ⟨epoll, role, ⟨cells', all.pools⟩, loop, id', server, some (b, counts), todo, knock, ears, told, futures⟩) := by
    obtain ⟨ball, c⟩ := g
    have x {i} := handOver_other own h.total c (y := .current) (x := .parked i) (by simp) (by simp)
    exact ⟨handOver o a.fds b.fds .current, {
      total := handOver_total h.total c (b.all_open ball)
      epoll := (ep' c (by simp)).1
      kind := (ep' (y := .current) c (by simp)).2
      bell := (bell' c (by simp)).1
      rings := (bell' (y := .current) c (by simp)).2
      current := fun _ e => by cases e; exact ⟨ball, c.once, handOver_mine only⟩
      idle := fun e => by cases e
      server := server' c (by simp)
      alone := fun e fd => mt ((handOver_other own h.total c (by simp) (by simp)) fd).1.1 (h.alone e fd)
      parked := fun i w f => ⟨Nat.lt_of_lt_of_le (h.parked i w f).1 le, parked' c i (by simp) w f⟩
      real := fun fd i f => h.real fd i ((x fd).1.1 f)
      pools := pools' c (by simp) }⟩
  -- A task that is over, and held nothing.
  have ends (server' : Option (Server P)) (todo : List (Nat × How P)) (same : k' = k) (none_ : a.fds = []) (sg : ∀ s, server' = some s → s.good k o) (sn : server' = none → server = none) :
      Next.good k' (.go ⟨epoll, role, ⟨cells', all.pools⟩, loop, id, server', none, todo, knock, ears, told, futures⟩) := by
    subst same
    exact ⟨o, {
      total := h.total, epoll := h.epoll, kind := h.kind, bell := h.bell, rings := h.rings
      current := fun _ e => by cases e
      idle := fun _ fd => only fd (by simp [none_])
      server := sg
      alone := fun e => h.alone (sn e)
      parked := h.parked, real := h.real, pools := h.pools }⟩
  match turn, g with
  | .go b, g => cases role <;> exact on b _ (Nat.le_refl _) _ _ _ g
  | .tell key b, g => cases role <;> (dsimp only; split <;> exact on b _ (Nat.le_refl _) _ _ _ g)
  | .wait until_ ready timeout, g =>
    have := waits ⟨onEvent ready timeout timeout, none, counts⟩ until_ ears futures _ (ready.all_open g.1.1) g.1.2 fun
      | .ready, _, e => by cases e; exact g.1
      | .late, _, e | .told, _, e => by cases e; exact g.2
      | .answered _, _, e => by cases e
    cases role <;> exact this
  | .listen until_ key ready heard timeout, g =>
    have := waits ⟨onEvent ready timeout heard, some key, counts⟩ until_ (ears.add key id) futures _ (ready.all_open g.1.1) g.1.2 fun
      | .ready, _, e => by cases e; exact g.1
      | .late, _, e => by cases e; exact g.2.2
      | .told, _, e => by cases e; exact g.2.1
      | .answered _, _, e => by cases e
    cases role <;> exact this
  | .apart job back here, g =>
    cases role with
    | alone | other => exact on here _ (Nat.le_refl _) _ _ _ g.1
    | first crew bell =>
      exact says rfl (fun _ => rfl) (fun _ => rfl) (waits ⟨onAnswer back, none, counts⟩ never ears futures _ (here.all_open g.1.1) g.1.2 fun
        | .answered r, b, e => g.2 r b e
        | .ready, _, e | .late, _, e | .told, _, e => by cases e)
  | .report r, ⟨none_, same⟩ =>
    have g todo := ends server todo same none_ h.server fun e => e
    cases role with
    | alone | first => exact g _
    | other crew =>
      dsimp only; split
      · exact g _
      · exact says rfl (fun _ => rfl) (fun _ => rfl) (g _)
  | .begin job b, g =>
    cases role with
    | first crew bell => exact says rfl (fun _ => rfl) (fun _ => rfl) (on b _ (Nat.le_succ _) _ _ _ g)
    | alone | other =>
      obtain ⟨o, g⟩ := on b _ (Nat.le_succ _) ears told (futures.insert id .running) g
      exact ⟨o, g.join (job.start true) (job.start_fds true)⟩
  | .forget future b, g => cases role <;> exact on b _ (Nat.le_refl _) _ _ _ g
  | .await future back, ⟨same, once, there, g⟩ =>
    subst same
    have wait := waits ⟨onAnswer back, none, counts⟩ never ears (futures.insert future (.awaited id)) a.fds there (Changed.same _ once) fun
      | .answered r, b, e => g r b e
      | .ready, _, e | .late, _, e | .told, _, e => by cases e
    suffices Next.good k' (match (futures.ready future).bind back with
        | some b => .go ⟨epoll, role, ⟨cells', all.pools⟩, loop, id, server, some (b, counts), todo, knock, ears, told, futures.erase future⟩
        | none => .go ⟨epoll, role, ⟨cells', all.pools⟩, loop.park id never ⟨onAnswer back, none, counts⟩, id + 1, server, none, todo, knock, ears, told, futures.insert future (.awaited id)⟩) by
      cases role <;> exact this
    split
    · next b q =>
      obtain ⟨r, _, q⟩ := Option.bind_eq_some_iff.1 q
      exact on b _ (Nat.le_refl _) _ _ _ (g r b q)
    · exact wait
  | .serve listener most connection err, ⟨free, known, errs, holds, conns⟩ =>
    -- Whatever the reason will be, the same things are open.
    have ⟨⟨eall, c⟩, _⟩ := errs default
    have same why := only_one ((err default).all_open eall) c ((err why).all_open (errs why).1.1) (errs why).1.2
    have free : server = none := by simpa using free
    suffices Next.good k' (.go ⟨epoll, role, ⟨cells', all.pools⟩, loop, id, some { listener, most, connection, err }, none, todo, knock, ears, told, futures⟩) by cases role <;> exact this
    exact ⟨handOver o a.fds (err default).fds .server, {
      total := handOver_total h.total c ((err default).all_open eall)
      epoll := (ep' c (by simp)).1
      kind := (ep' (y := .server) c (by simp)).2
      bell := (bell' c (by simp)).1
      rings := (bell' (y := .server) c (by simp)).2
      current := fun _ e => by cases e
      idle := fun _ => gone (by simp)
      server := fun s e => by
        cases e
        exact ⟨fun why => ⟨(errs why).1.1, (errs why).1.2.once, fun fd => (handOver_mine (fun fd _ => h.alone free fd) fd).trans (same why fd)⟩,
          holds, known, fun why => (errs why).2, conns⟩
      alone := fun e => by cases e
      parked := fun i w f => ⟨(h.parked i w f).1, parked' c i (by simp) w f⟩
      real := fun fd i f => h.real fd i (((handOver_other own h.total c (by simp) (by simp)) fd).1.1 f)
      pools := pools' c (by simp) }⟩
  | .split here new, ⟨none_, same, ⟨hf, ha⟩, nf, _⟩ =>
    subst same
    suffices Next.good k' (.go ⟨epoll, role, ⟨cells', all.pools⟩, loop.park id 0 ⟨onEvent new new new, none, false⟩, id + 1, server, some (here, counts), todo, knock, ears, told, futures⟩) by cases role <;> exact this
    -- Neither holds anything, so nobody gets a new owner.
    have here_ : Machine.Good ⟨epoll, role, ⟨cells', all.pools⟩, loop, id, server, some (here, counts), todo, knock, ears, told, futures⟩ k' o := {
      total := h.total, epoll := h.epoll, kind := h.kind, bell := h.bell, rings := h.rings
      current := fun _ e => by
        cases e
        exact ⟨ha, by rw [hf]; exact .nil, fun fd => by rw [hf]; simpa using only fd (by simp [none_])⟩
      idle := fun e => by cases e
      server := h.server, alone := h.alone, pools := h.pools, parked := h.parked, real := h.real }
    exact ⟨o, here_.join new nf⟩
  | .finish, ⟨none_, same⟩ =>
    have := ends (if counts then server.map fun s => { s with live := s.live - 1, paused := false } else server) todo same none_
      (fun s e => by
        split at e
        · obtain ⟨s', f, rfl⟩ := Option.map_eq_some_iff.1 e
          have := h.server s' f
          exact ⟨this.owns, this.listener, this.known, this.mine, this.connection⟩
        · exact h.server s e)
      (fun e => by split at e <;> simpa using e)
    cases role <;> exact this
  | .exit _, _ => cases role <;> trivial

/-- To say again to epoll what it knows already changes nothing here. -/
theorem same_watch {k : Kernel} {fd : UInt32} {o : Open} (h : k fd = some o) (w : o.watched = true) :
    k.change fd ({ · with watched := true }) = k := by
  obtain ⟨p, n, x⟩ := o
  cases w
  funext x
  by_cases e : x = fd <;> simp [Kernel.change, Kernel.set, e, h]

/-- The listener may be looked at in another way, and this changes nothing that we know. -/
theorem Server.look_safe {m : Machine P} {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o) {s : Server P}
    (f : m.server = some s) (events : UInt32) (id : UInt64) :
    may k (.epollCtl m.epoll .change s.listener.fd events id) = true ∧
    (∀ a k', after k (.epollCtl m.epoll .change s.listener.fd events id) a = some k' → k' = k) := by
  obtain ⟨e, he, ep⟩ := h.kind
  have g := h.server s f
  obtain ⟨l, hl, tr, w⟩ := g.listener
  have w : l.watched = true := w.1.trans g.known
  refine ⟨?_, fun _ _ x => ?_⟩
  · have : l.phase = .listening ∧ l.nonblocking = true := by simpa [Res.true, Thing.holds] using tr
    simp [may.eq_def, Kernel.is, he, ep, hl, this, w, Phase.watchable, Phase.isSocket]
  · simp only [after.eq_def, same_watch hl w, Option.some.injEq] at x; exact x.symm

/-- `Good` does not speak of the rest. -/
theorem Machine.Good.keep {m m' : Machine P} {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o)
    (e : m'.epoll = m.epoll) (b : m'.role = m.role) (c : m'.current = m.current) (s : m'.server = m.server) (i : m'.id = m.id)
    (t : m'.loop.tasks = m.loop.tasks) (p : m'.all.pools = m.all.pools) : m'.Good k o where
  total := h.total
  epoll := by rw [e]; exact h.epoll
  kind := by rw [e]; exact h.kind
  bell := by rw [b]; exact h.bell
  rings := by rw [b]; exact h.rings
  current := by rw [c]; exact h.current
  idle := by rw [c]; exact h.idle
  server := by rw [s]; exact h.server
  alone := by rw [s]; exact h.alone
  parked := by rw [t, i]; exact h.parked
  real := by rw [t]; exact h.real
  pools := by rw [p]; exact h.pools

/-- Numbers of the server that say nothing of what is open. -/
theorem Machine.Good.count {m : Machine P} {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o) {s s' : Server P}
    (f : m.server = some s) (l : s'.listener = s.listener) (c : s'.connection = s.connection) (r : s'.err = s.err) :
    Machine.Good { m with server := some s' } k o :=
  { h with
    server := fun x e => by
      cases e
      have g := h.server s f
      exact ⟨by rw [r]; exact g.owns, l ▸ g.listener, l ▸ g.known, by rw [l, r]; exact g.mine, c ▸ g.connection⟩
    alone := fun e => by cases e }

theorem Machine.welcome_safe {m : Machine P} {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o)
    (idle : m.current = none) {s : Server P} (f : m.server = some s) :
    (m.welcome s).safe k fun n k' => n.good k' := by
  have g := h.server s f
  obtain ⟨l, hl, tr, w⟩ := g.listener
  refine ⟨?_, fun fd k' e => ?_, fun e => ?_⟩
  · simpa [may.eq_def, Kernel.is, hl, Res.true, Thing.holds] using tr
  · obtain ⟨free, rfl⟩ := give_some e
    have nobody := (h.total fd).1 free
    have conn := g.connection { fd }
    let o' : UInt32 → Option Owner := fun x => if x = fd then some .current else o x
    have keep {x : Owner} (nc : x ≠ .current) (y) : (o' y = some x ↔ o y = some x) ∧
        (o y = some x → (k.set fd (some { phase := .connected, nonblocking := true })) y = k y) := by
      by_cases q : y = fd
      · subst q; simp [o', nobody, Ne.symm nc]
      · simp [o', q, Kernel.set]
    have move {x : Owner} (nc : x ≠ .current) {a : At P} (q : Owns k o x a) : Owns _ o' x a :=
      q.move (fun y => (keep nc y).1) (fun y => (keep nc y).2)
    obtain ⟨e, he, ep⟩ := h.kind
    have eo : o m.epoll = some .epoll := (h.epoll _).2 rfl
    refine ⟨o', {
      total := fun y => by by_cases q : y = fd <;> simp [o', q, Kernel.set, h.total y]
      epoll := fun y => (keep (by simp) y).1.trans (h.epoll y)
      kind := ⟨e, ((keep (by simp) _).2 eo).trans he, ep⟩
      bell := fun y => (keep (by simp) y).1.trans (h.bell y)
      rings := fun y r => have ⟨e, he, ep⟩ := h.rings y r; ⟨e, ((keep (by simp) y).2 ((h.bell y).2 r)).trans he, ep⟩
      current := fun t e => by
        cases e
        refine ⟨conn.2 _ ⟨_, Kernel.set_same .., rfl, rfl, nothing⟩, by rw [conn.1]; simp, fun y => ?_⟩
        rw [conn.1]
        by_cases q : y = fd
        · simp [o', q]
        · simp [o', q, h.idle idle y]
      idle := fun e => by cases e
      server := fun x e => by
        cases e
        exact ⟨fun why => move (by simp) (g.owns why), ⟨l, ((keep (by simp) _).2 (((g.owns default).mine _).2 (g.mine default))).trans hl, tr, w⟩, g.known, g.mine, g.connection⟩
      alone := fun e => by cases e
      parked := fun i w q => have p := h.parked i w q; ⟨p.1, fun how b e => move (by simp) (p.2 how b e)⟩
      real := fun y i q => h.real y i ((keep (by simp) y).1.1 q)
      pools := h.pools.move (fun y => (keep (by simp) y).1) (fun y => (keep (by simp) y).2) }⟩
  · dsimp only
    split
    · exact ⟨o, h.keep rfl rfl rfl rfl rfl rfl rfl⟩
    split
    · exact ⟨o, (h.count (s' := { s with paused := true }) f rfl rfl rfl).keep rfl rfl rfl rfl rfl rfl rfl⟩
    -- The task goes on that wanted to serve, and has the listener again.
    let o' : UInt32 → Option Owner := fun x => if o x = some .server then some .current else o x
    have after_ : Next.good k (.go { m with knock := false, server := none, current := some (s.err (.of e), false) }) := by
      have keep {x : Owner} (nc : x ≠ .current) (ns : x ≠ .server) (y) : o' y = some x ↔ o y = some x := by
        by_cases q : o y = some .server
        · simp [o', q, Ne.symm nc, Ne.symm ns]
        · simp [o', q]
      exact ⟨o', {
        total := fun y => by by_cases q : o y = some .server <;> simp [o', q, h.total y]
        epoll := fun y => (keep (by simp) (by simp) y).trans (h.epoll y)
        kind := h.kind
        bell := fun y => (keep (by simp) (by simp) y).trans (h.bell y)
        rings := h.rings
        current := fun t e => by
          cases e
          refine (g.owns _).move (fun y => ?_) (fun _ _ => rfl)
          by_cases q : o y = some .server
          · simp [o', q]
          · simp [o', q, h.idle idle y]
        idle := fun e => by cases e
        server := fun x e => by cases e
        alone := fun _ y => by by_cases q : o y = some .server <;> simp [o', q]
        parked := fun i w q => have p := h.parked i w q
          ⟨p.1, fun how b e => (p.2 how b e).move (keep (by simp) (by simp)) (fun _ _ => rfl)⟩
        real := fun y i q => h.real y i ((keep (by simp) (by simp) y).1 q)
        pools := h.pools.move (keep (by simp) (by simp)) (fun _ _ => rfl) }⟩
    have l := Server.look_safe h f 0 0
    exact ⟨l.1, fun a k' e => by rw [l.2 a k' e]; exact after_, fun _ => after_⟩

theorem Machine.look_safe {m : Machine P} {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o)
    (idle : m.current = none) : m.look.safe k fun m' k' => k' = k ∧ m'.Good k o ∧ m'.current = none := by
  unfold Machine.look
  split
  · exact ⟨rfl, h, idle⟩
  · next s f =>
    dsimp only
    split
    · exact ⟨rfl, h, idle⟩
    have l := Server.look_safe h f (if !s.paused && decide (s.live < s.most) then 1 else 0) 0
    exact ⟨l.1, fun a k' e => ⟨l.2 a k' e, h.count f rfl rfl rfl, idle⟩, fun _ => ⟨rfl, h.count f rfl rfl rfl, idle⟩⟩

theorem Machine.sleep_safe {m : Machine P} {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o) :
    m.sleep.safe k fun n k' => n.good k' := by
  obtain ⟨e, he, ep⟩ := h.kind
  have w (ms) : may k (.epollWait m.epoll ms) = true := by simp [may.eq_def, Kernel.is, he, ep]
  have fin (now : Nat) (knock : Bool) (todo : List (Nat × How P)) : Next.good k (.go { m with
      loop := (m.loop.late now).2, knock, told := [], todo }) :=
    ⟨o, h.keep rfl rfl rfl rfl rfl (Loop.late_tasks _ _) rfl⟩
  have hear (rung : Bool) (next : List (Report P) → Next P) (g : ∀ r, (next r).good k) :
      (m.role.hear rung next).safe k fun n k' => n.good k' := by
    unfold Role.hear; split
    · next r =>
      obtain ⟨b, hb, bp⟩ := h.rings _ (by rw [r]; rfl)
      exact ⟨by simp [may.eq_def, Kernel.is, hb, bp], fun _ _ e => by cases e; exact g _, fun _ => g _⟩
    · exact g _
  refine ⟨rfl, fun _ _ e => ?_, fun _ => ?_⟩ <;> (try cases e) <;>
    refine ⟨w _, fun _ _ e => ?_, fun _ => ?_⟩ <;> (try cases e) <;>
    refine ⟨rfl, fun _ _ e => ?_, fun _ => ?_⟩ <;> (try cases e) <;> exact hear _ _ fun _ => fin _ _ _

/-- **Each step makes only calls that it may make, whatever Linux answers, and all that is open still
belongs to someone.** -/
theorem Machine.step_safe (m : Machine P) {k : Kernel} {o : UInt32 → Option Owner} (h : m.Good k o) :
    m.step.safe k fun n k' => n.good k' := by
  unfold Machine.step
  split
  · exact Machine.run_safe _ _ h
  · next epoll role all loop id server n how todo knock ears told futures =>
    split
    -- An answer that somebody waits for, or will wait for.
    · exact ⟨o, { h with }⟩
    split
    -- Nobody waits with this number, or for something else.
    · exact ⟨o, { h with }⟩
    · next a key counts found =>
      obtain ⟨w, q, found⟩ := Option.bind_eq_some_iff.1 found
      obtain ⟨a', at_, found⟩ := Option.map_eq_some_iff.1 found
      cases found
      have own := h.parked n w q
      let o' : UInt32 → Option Owner := fun x => if o x = some (.parked n) then some .current else o x
      have keep {x : Owner} (nc : x ≠ .current) (ns : x ≠ .parked n) (y) : o' y = some x ↔ o y = some x := by
        by_cases q : o y = some (.parked n)
        · simp [o', q, Ne.symm nc, Ne.symm ns]
        · simp [o', q]
      have cur {a : At P} (g : Owns k o (.parked n) a) : Owns k o' .current a := by
        refine g.move (fun y => ?_) (fun _ _ => rfl)
        by_cases q : o y = some (.parked n)
        · simp [o', q]
        · simp [o', q, h.idle rfl y]
      have gone (i : Nat) (w') (f : (loop.wake n).2.tasks[i]? = some w') : i ≠ n ∧ loop.tasks[i]? = some w' := by
        by_cases x : n = i
        · subst x; simp [Loop.wake] at f
        · exact ⟨Ne.symm x, (loop.wake_other x).symm.trans f⟩
      exact ⟨o', {
        total := fun y => by by_cases q : o y = some (.parked n) <;> simp [o', q, h.total y]
        epoll := fun y => (keep (by simp) (by simp) y).trans (h.epoll y)
        kind := h.kind
        bell := fun y => (keep (by simp) (by simp) y).trans (h.bell y)
        rings := h.rings
        current := fun t e => by
          cases e
          exact cur (own.2 how _ at_)
        idle := fun e => by cases e
        server := fun s e => have g := h.server s e
          ⟨fun why => (g.owns why).move (keep (by simp) (by simp)) (fun _ _ => rfl), g.listener, g.known, g.mine, g.connection⟩
        alone := fun e y => mt (keep (by simp) (by simp) y).1 (h.alone e y)
        parked := fun i w' f => by
          obtain ⟨ne, f⟩ := gone i w' f
          have p := h.parked i w' f
          exact ⟨p.1, fun how b e => (p.2 how b e).move (keep (by simp) (by simpa using ne)) (fun _ _ => rfl)⟩
        pools := h.pools.move (keep (by simp) (by simp)) (fun _ _ => rfl)
        real := fun y i f => by
          have ne : i ≠ n := by
            rintro rfl
            by_cases q : o y = some (.parked i) <;> simp [o', q] at f
          have := h.real y i ((keep (by simp) (by simpa using ne) y).1 f)
          dsimp only; rw [loop.wake_other (Ne.symm ne)]; exact this }⟩
  · next no more =>
    have idle : m.current = none := by
      cases q : m.current with
      | none => rfl
      | some t => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := m; cases q; exact absurd rfl (no _ _ _ _ _ _ _ _ _ _ _ _)
    split
    · next f => exact Machine.welcome_safe h idle f
    · split
      · next over =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at over
        have nobody (x : Owner) (ne : x ≠ .epoll) (nb : x ≠ .bell) (np : x ≠ .pool) (fd) : o fd ≠ some x := fun q => by
          match x, q with
          | .epoll, _ => exact ne rfl
          | .bell, _ => exact nb rfl
          | .pool, _ => exact np rfl
          | .current, q => exact h.idle idle fd q
          | .server, q => exact h.alone over.1.1 fd q
          | .parked i, q => exact h.real fd i q (Std.HashMap.getElem?_of_isEmpty over.1.2)
        have clean : Next.good k (.over m.all.pools) := ⟨m.epoll, m.role.bell, fun fd ne nb np => (h.total fd).2 <| by
          match q : o fd with
          | none => rfl
          | some x =>
            exact absurd q (nobody x (fun e => ne ((h.epoll fd).1 (e ▸ q))) (fun e => nb ((h.bell fd).1 (e ▸ q)).symm)
              (fun e => np ((h.pools.mine fd).1 (e ▸ q))) fd)⟩
        unfold Machine.step.idle
        split
        · refine ⟨rfl, fun job _ e => ?_, fun _ => clean⟩
          cases e
          have fds := job.start_fds false
          exact ⟨o, { h with
            current := fun t e => by
              cases e
              exact ⟨⟨Env.all_nil _ (List.append_eq_nil_iff.1 fds).1, trivial⟩, by rw [fds]; exact .nil,
                fun fd => by rw [fds]; simpa using h.idle idle fd⟩
            idle := fun e => by cases e }⟩
        · exact clean
      · rw [Talk.safe_bind]
        exact Talk.safe_mono (Machine.look_safe h idle) fun m' k' g => by obtain ⟨rfl, g, _⟩ := g; exact Machine.sleep_safe g

/-- Only epoll and the bell are open, and no task holds anything. -/
theorem Machine.begins {epoll : UInt32} {role : Role P} (cells : Env T P.world.cells) (current : Option (At P × Bool)) {k : Kernel}
    (only : ∀ fd, k fd = none ↔ fd ≠ epoll ∧ role.bell ≠ some fd) (two : role.bell ≠ some epoll)
    (kind : ∃ e, k epoll = some e ∧ e.phase = .epoll) (rings : ∀ fd, role.bell = some fd → ∃ e, k fd = some e ∧ e.phase = .bell)
    (none_ : ∀ t, current = some t → t.1.fds = []) :
    ∃ o, Machine.Good { epoll, role, all := { cells, pools := .empty _ }, current } k o := by
  refine ⟨fun x => if x = epoll then some .epoll else if role.bell = some x then some .bell else none, {
    total := fun x => by
      rw [only x]; by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]
    epoll := fun x => by by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]
    kind, rings
    bell := fun x => by
      by_cases q : x = epoll
      · subst q; simpa using two
      · by_cases b : role.bell = some x <;> simp [q, b]
    current := fun t e => by
      have fds := none_ t e
      have := List.append_eq_nil_iff.1 fds
      exact ⟨⟨Env.all_nil _ this.1, Stack.all_nil _ this.2⟩, by rw [fds]; exact .nil,
        fun x => by rw [fds]; by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]⟩
    idle := fun _ x => by by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]
    server := fun _ e => by cases e
    alone := fun _ x => by by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]
    parked := fun i w f => by simp [Loop.empty] at f
    real := fun x i f => by by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b] at f
    pools := ⟨Store.empty_all _, by rw [Store.empty_fds]; exact .nil,
      fun x => by rw [Store.empty_fds]; by_cases q : x = epoll <;> by_cases b : role.bell = some x <;> simp [q, b]⟩ }⟩

theorem hire_safe {α : Type} (duty : Duty) (a : α) (n : Nat) {k : Kernel} : (hire duty a n).safe k fun x k' => k' = k ∧ ∀ y, x = some y → y = a := by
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

/-- It begins well. -/
theorem Prog.boot_safe (P : Prog T) (cells : Env T P.world.cells) (duty : Crew (Job P) (Report P) → Duty) :
    (P.boot cells duty).safe .empty fun m k => ∀ m', m = some m' → ∃ o, m'.Good k o := by
  refine ⟨rfl, fun fd k₁ e => ?_, fun _ _ q => by cases q⟩
  obtain ⟨_, rfl⟩ := give_some e
  have start : ∀ t, some (P.start, false) = some t → t.1.fds = [] := fun _ e => by cases e; exact P.start_fds
  dsimp only
  split
  · intro m' q; cases q
    exact Machine.begins (role := .alone) cells _ (fun x => by by_cases q : x = fd <;> simp [q, Kernel.set, Kernel.empty, Role.bell])
      (by simp [Role.bell]) ⟨_, Kernel.set_same .., rfl⟩ (fun _ e => by cases e) start
  · refine ⟨rfl, fun (crew, bell) k₂ e => ?_, fun _ _ q => by cases q⟩
    obtain ⟨free, rfl⟩ := give_some e
    have ne : bell ≠ fd := by rintro rfl; simp [Kernel.set_same] at free
    refine ⟨by simp [may.eq_def, Kernel.is, Kernel.set, Ne.symm ne, Phase.watchable], fun _ k₃ e => ?_, fun _ _ q => by cases q⟩
    simp only [after.eq_def, Option.some.injEq] at e
    subst e
    refine Talk.safe_mono (hire_safe _ _ _) fun x k' g m' q => ?_
    obtain ⟨rfl, g⟩ := g
    cases g m' q
    refine Machine.begins (role := .first crew bell) cells _ (fun x => ?_) ?_ ⟨{ phase := .epoll }, ?_, rfl⟩ (fun x e => ?_) start
    · by_cases q : x = fd
      · subst q; simp [Kernel.change, Kernel.set, Ne.symm ne]
      · by_cases b : x = bell
        · subst b; simp [Kernel.change, Kernel.set, Role.bell]
        · simp [Kernel.change, Kernel.set, q, b, Kernel.empty, Role.bell, Ne.symm b]
    · simpa [Role.bell] using ne
    · simp [Kernel.change, Kernel.set, Ne.symm ne]
    · cases e; exact ⟨_, by simp [Kernel.change, Kernel.set]; rfl, rfl⟩

/-- And so does each other thread. -/
theorem Prog.other_safe (P : Prog T) (cells : Env T P.world.cells) (crew : Crew (Job P) (Report P)) :
    (P.other cells crew).safe .empty fun m k => ∀ m', m = some m' → ∃ o, m'.Good k o := by
  refine ⟨rfl, fun fd k₁ e m' q => ?_, fun _ _ q => by cases q⟩
  obtain ⟨_, rfl⟩ := give_some e
  cases q
  exact Machine.begins (role := .other crew) cells _ (fun x => by by_cases q : x = fd <;> simp [q, Kernel.set, Kernel.empty, Role.bell])
    (by simp [Role.bell]) ⟨_, Kernel.set_same .., rfl⟩ (fun _ e => by cases e) (fun _ e => by cases e)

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

theorem run_safe {boot : Talk (Option (Machine P))} (h : boot.safe .empty fun m k => ∀ m', m = some m' → ∃ o, m'.Good k o) (n : Nat) :
    (talkOf boot n).safe .empty allGood := by
  unfold talkOf
  rw [Talk.safe_bind]
  refine Talk.safe_mono h fun m k h => ?_
  match m with
  | none => exact fun _ e => by cases e
  | some m =>
    obtain ⟨o, h⟩ := h m rfl
    rw [Talk.safe_bind]
    refine Talk.safe_mono (?_ : (m.steps n).safe k fun x k' => x.good k') fun x k' g y e => by cases e; exact g
    induction n generalizing m k o with
    | zero => exact ⟨o, h⟩
    | succ n ih =>
      simp only [Machine.steps, Talk.safe_bind]
      refine Talk.safe_mono (m.step_safe h) fun x k' g => ?_
      match x, g with
      | .go m, ⟨o, g⟩ => exact ih k' m (fun _ e => by cases e; exact ⟨o, g⟩) o g
      | .over _, g => exact g
      | .exit _, g => exact g

/-- **A whole run, however long it is**: from the start, with nothing open, every call is one that we may
make. At any moment all that is open belongs to someone, and at the end only epoll and the bell are left, and what lies in
the pools. This is the first thread. -/
theorem Prog.safe (P : Prog T) (cells : Env T P.world.cells) (duty : Crew (Job P) (Report P) → Duty) (n : Nat) :
    (talkOf (P.boot cells duty) n).safe .empty allGood := run_safe (P.boot_safe cells duty) n

/-- All threads at the beginning, the first one with the number 0. Each will make some number of steps. -/
def Prog.begin (P : Prog T) (cells : Env T P.world.cells) (duty : Crew (Job P) (Report P) → Duty) (crew : Crew (Job P) (Report P)) (steps : Nat → Nat) : Nat → Side
  | 0 => ⟨talkOf (P.boot cells duty) (steps 0), .empty, allGood⟩
  | i + 1 => ⟨talkOf (P.other cells crew) (steps (i + 1)), .empty, allGood⟩

/-- **The same for all threads together.** However many there are, in whatever order their calls come, and whatever Linux answers: what is
next is a call that the process may make, and nothing that is open belongs to two threads. -/
theorem Prog.threads_safe (P : Prog T) (cells : Env T P.world.cells) (duty : Crew (Job P) (Report P) → Duty) (crew : Crew (Job P) (Report P))
    (steps : Nat → Nat) {l : Nat → Side} {g : Kernel} (runs : Runs (P.begin cells duty crew steps) .empty l g) :
    Apart l g ∧ ∀ i {β : Type} (c : Call β) (next : Except UInt32 β → Talk (l i).α), (l i).talk = .call c next → may g c = true := by
  have h := runs.apart (fun i => by cases i <;> rfl) fun
    | 0 => run_safe (P.boot_safe cells duty) _
    | i + 1 => run_safe (P.other_safe cells crew) _
  exact ⟨h, fun i _ c next q => h.may i c next q⟩

/-! ## The bytes -/

/-- `send` offers just the bytes that the program gave, and begins something new. -/
theorem perform_send (epoll : UInt32) (id : Nat) (busy : Bool) (h : Handle) (data : ByteArray) (u : Unit) :
    ∃ next, perform (T := T) epoll id busy .send (h, data, u) = .call (.send .socket h.fd data 0 true) next := ⟨_, rfl⟩
/-- `sendRest` offers just what is in the connection, and begins nothing new. -/
theorem perform_sendRest (epoll : UInt32) (id : Nat) (busy : Bool) (h : Handle) (u : Unit) :
    ∃ next, perform (T := T) epoll id busy .sendRest (h, u) = .call (.send .socket h.fd h.rest h.from_ false) next := ⟨_, rfl⟩

/-- **The bytes, for every program and every way that a run can go:** on all that is open, what Linux has
taken and then what is pending is all that we began to send. -/
theorem Prog.data (P : Prog T) (cells : Env T P.world.cells) (duty : Crew (Job P) (Report P) → Duty) (n : Nat) {y : Option (Next P)} {k : Kernel} {s : Streams}
    (runs : (talkOf (P.boot cells duty) n).goes .empty (fun _ => {}) y k s) : Linux.Kept k s ∧ ∀ x, y = some x → x.good k :=
  Talk.safe_kept (P.safe cells duty n) (fun _ _ e => by cases e) runs
/-- The same for a thread that does jobs. -/
theorem Prog.data_other (P : Prog T) (cells : Env T P.world.cells) (crew : Crew (Job P) (Report P)) (n : Nat) {y : Option (Next P)} {k : Kernel} {s : Streams}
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
