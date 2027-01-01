module
public import Tsunagi.Run.Perform
import all Tsunagi.Run.Perform
/-! What is open goes to another thread. Where a task has an epoll of its own, that epoll forgets it first (`unwatch`). Whoever gets it knows how it is by its type alone (`Res.now`), and the proof is that it is so. -/

@[expose] public section
namespace Tsunagi.Core

variable {T : Types}
open Linux

/-- Whether its type says that nothing is pending. -/
def Thing.quiet : Thing → Bool | .connecting | .connection | .secure _ | .output => true | _ => false
def Thing.phase : Thing → Phase
  | .socket => .fresh | .bound => .bound | .listener => .listening
  | .connecting => .connecting
  | .connection | .unsent | .securing _ | .secure _ | .unsentSecure _ => .connected
  | .receiving => .receiving | .file => .file | .data => .data | .input => .pipeIn | .output | .unsentOutput => .pipeOut
  | .child => .child | .udp => .udp | .notices => .notices | .inbox _ => .inbox
  | .signals => .signals | .terminal => .terminal | .screen => .rawTerminal
  | _ => .epoll
/-- What the kernel knows of it when it comes. -/
def Thing.now (t : Thing) (h : Handle) : Open where
  phase := t.phase
  nonblocking := match t with | .socket | .bound | .file | .data | .child => false | _ => true
  pending := if t.quiet then .empty else h.rest.extract h.from_ h.rest.size
/-- And what we know. -/
def Handle.arrived (h : Handle) (quiet : Bool) : Handle := { (if quiet then h.sent else h) with known := false }

def Res.now (bases : List Res) (r : Res) (h : Handle) : Open := match r.core bases with | some t => t.now h | none => { phase := .epoll }
def Res.arrived (bases : List Res) : (r : Res) → r.den T → r.den T
  | r@(.own _ (some _)), (h, v) => (h.arrived ((r.core bases).any (·.quiet)), v)
  | r@(.own _ none), h | r@(.base _), h => Handle.arrived h ((r.core bases).any (·.quiet))

/-- All that is open in it, and how. -/
def Env.opens (bases : List Res) : {Γ : Ctx} → Env T Γ → List (UInt32 × Open)
  | [], _ => []
  | (_, .val _) :: _, (_, rest) | (_, .duty _ _) :: _, (_, rest) => opens bases rest
  | (_, .res r) :: _, (a, rest) => ((r.thing a).fd, r.now bases (r.thing a)) :: opens bases rest
def Env.arrived (bases : List Res) : {Γ : Ctx} → Env T Γ → Env T Γ
  | [], _ => ()
  | (_, .val _) :: _, (a, rest) | (_, .duty _ _) :: _, (a, rest) => (a, arrived bases rest)
  | (_, .res r) :: _, (a, rest) => (r.arrived bases a, arrived bases rest)

/-- The same, and epoll does not know it any more. -/
def Res.unknown : (r : Res) → r.den T → r.den T
  | .own _ (some _), (h, v) => ({ h with known := false }, v)
  | .own _ none, h | .base _, h => ({ h with known := false } : Handle)
def Env.unknown : {Γ : Ctx} → Env T Γ → Env T Γ
  | [], _ => ()
  | (_, .val _) :: _, (a, rest) | (_, .duty _ _) :: _, (a, rest) => (a, unknown rest)
  | (_, .res r) :: _, (a, rest) => (r.unknown a, unknown rest)

/-- The epoll of this thread forgets them. Without one, none of them can be known. -/
def unwatch (epoll : Option UInt32) : List Handle → Talk Bool
  | [] => .done true
  | h :: l => if h.known then match epoll with
      | some fd => .call (.epollCtl fd .remove h.fd 0 0) fun | .ok _ => unwatch epoll l | .error _ => .done false
      | none => .done false
    else unwatch epoll l

/-! ## The proof -/

theorem Ctx.goes_cons {bases : List Res} {x : String} {t : Ty} {Γ : Ctx} : Ctx.goes bases ((x, t) :: Γ) = true ↔ t.goes bases = true ∧ Γ.goes bases = true := by
  simp [Ctx.goes]
theorem true_core {bases : List Res} {r : Res} {o : Open} : r.true bases o = true ↔ ∃ t, r.core bases = some t ∧ t.holds o = true := by
  cases r with
  | base t => simp [Res.true, Res.core]
  | own i v =>
    simp only [Res.true, Res.core]
    split <;> simp_all

theorem Thing.now_holds {t : Thing} (g : t.goes = true) (h : Handle) : t.holds (t.now h) = true := by
  cases t <;> simp_all [Thing.goes, Thing.holds, Thing.now, Thing.phase, Thing.quiet, ByteArray.isEmpty]
theorem Thing.now_fits {t : Thing} (g : t.goes = true) {o : Open} (tr : t.holds o = true) (w : o.watched = false) {h : Handle}
    (p : o.pending = h.rest.extract h.from_ h.rest.size) : o.fits (t.now h) = true := by
  cases t <;> simp_all [Thing.goes, Thing.holds, Thing.now, Thing.phase, Thing.quiet, Open.fits, Phase.portable, isEmpty_iff]
theorem Thing.portable_of {t : Thing} (g : t.goes = true) {o : Open} (tr : t.holds o = true) : o.phase.portable = true := by
  cases t <;> simp_all [Thing.goes, Thing.holds, Phase.portable]

theorem Res.thing_arrived (bases : List Res) (r : Res) (a : r.den T) :
    r.thing (r.arrived bases a) = (r.thing a).arrived ((r.core bases).any (·.quiet)) := by
  cases r with
  | base t => rfl
  | own i v => cases v <;> rfl
theorem Handle.arrived_fd (h : Handle) (q : Bool) : (h.arrived q).fd = h.fd := by cases q <;> rfl

theorem Env.opens_fds {bases : List Res} : {Γ : Ctx} → (e : Env T Γ) → (e.opens bases).map (·.1) = e.fds
  | [], _ => rfl
  | (_, .val _) :: _, (_, rest) | (_, .duty _ _) :: _, (_, rest) => opens_fds rest
  | (_, .res r) :: _, (a, rest) => congrArg ((r.thing a).fd :: ·) (opens_fds rest)
theorem Env.arrived_fds {bases : List Res} : {Γ : Ctx} → (e : Env T Γ) → (e.arrived bases).fds = e.fds
  | [], _ => rfl
  | (_, .val _) :: _, (_, rest) | (_, .duty _ _) :: _, (_, rest) => arrived_fds rest
  | (_, .res r) :: _, (a, rest) => by
    show (r.thing (r.arrived bases a)).fd :: _ = (r.thing a).fd :: _
    rw [Res.thing_arrived, Handle.arrived_fd]; exact congrArg _ (arrived_fds rest)

/-- **Whoever gets something has what its type promises.** -/
theorem Env.arrived_all {bases : List Res} {k : Kernel} : {Γ : Ctx} → (g : Γ.goes bases = true) → (e : Env T Γ) →
    (∀ x ∈ e.opens bases, k x.1 = some x.2) → (e.arrived bases).all (Holds bases k)
  | [], _, _, _ => trivial
  | (_, .val _) :: _, g, (_, rest), h => arrived_all (Ctx.goes_cons.1 g).2 rest h
  | (_, .duty _ _) :: _, g, (_, rest), h => arrived_all (Ctx.goes_cons.1 g).2 rest h
  | (_, .res r) :: _, g, (a, rest), h => by
    have ⟨g, g'⟩ := Ctx.goes_cons.1 g
    refine ⟨?_, arrived_all g' rest fun x m => h x (.tail _ m)⟩
    have here := h _ (.head _)
    simp only [Ty.goes] at g
    split at g
    · next t c =>
      rw [Res.thing_arrived]
      simp only [Res.now, c] at here
      simp only [c, Option.any_some]
      refine ⟨_, by rw [Handle.arrived_fd]; exact here, true_core.2 ⟨t, c, Thing.now_holds g _⟩, ?_, ?_⟩
      · cases t.quiet <;> rfl
      · cases q : t.quiet <;> simp [Thing.now, q, Handle.arrived, Handle.sent]
    · cases g

theorem Res.thing_unknown (r : Res) (a : r.den T) : r.thing (r.unknown a) = { r.thing a with known := false } := by
  cases r with
  | base t => rfl
  | own i v => cases v <;> rfl
theorem Env.unknown_fds : {Γ : Ctx} → (e : Env T Γ) → e.unknown.fds = e.fds
  | [], _ => rfl
  | (_, .val _) :: _, (_, rest) | (_, .duty _ _) :: _, (_, rest) => unknown_fds rest
  | (_, .res r) :: _, (a, rest) => by
    show (r.thing (r.unknown a)).fd :: _ = (r.thing a).fd :: _
    rw [Res.thing_unknown]; exact congrArg _ (unknown_fds rest)
/-- Who wanted to give it away, and did not, has it as it was. -/
theorem Env.unknown_all {bases : List Res} {k k' : Kernel} : {Γ : Ctx} → (e : Env T Γ) → e.all (Holds bases k) →
    (∀ fd ∈ e.fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → e.unknown.all (Holds bases k')
  | [], _, _, _ => trivial
  | (_, .val _) :: _, (_, rest), h, s | (_, .duty _ _) :: _, (_, rest), h, s => unknown_all rest h s
  | (_, .res r) :: _, (a, rest), ⟨⟨o, ho, tr, w, p⟩, h⟩, s => by
    refine ⟨?_, unknown_all rest h fun fd m => s fd (.tail _ m)⟩
    rw [Res.thing_unknown]
    obtain ⟨t, c, tr⟩ := true_core.1 tr
    exact ⟨_, s _ (.head _) o ho, true_core.2 ⟨t, c, by cases t <;> exact tr⟩, rfl, p⟩
theorem Ty.goes_of_lies {bases : List Res} {t : Ty} (h : t.lies bases = true) : t.goes bases = true := by
  cases t with
  | val => rfl
  | duty => cases h
  | res r => simp only [Ty.lies, Ty.goes] at h ⊢; split at h <;> simp_all
/-- What lies in an inbox can be closed. -/
theorem Env.opens_closable {bases : List Res} {x : String} {t : Ty} (h : t.lies bases = true) (e : Env T [(x, t)]) : ∀ o ∈ e.opens bases, o.2.phase.closable = true := by
  intro o m
  cases t with
  | val | duty => cases m
  | res r =>
    obtain ⟨a, _⟩ := e
    cases m with
    | tail _ m => cases m
    | head =>
      simp only [Ty.lies] at h; split at h
      · next t c =>
        simp only [Res.now, c, Thing.now]
        cases t <;> simp_all [Thing.goes, Thing.closable, Thing.phase, Phase.closable]
      · cases h

/-- What epoll does not know any more is what its type says, so it can go. -/
theorem Env.opens_fit {bases : List Res} {k k' : Kernel} : {Γ : Ctx} → (g : Γ.goes bases = true) → (e : Env T Γ) → e.all (Holds bases k) →
    (∀ fd ∈ e.fds, ∀ o, k fd = some o → k' fd = some { o with watched := false }) → ∀ x ∈ e.opens bases, k'.is x.1 (·.fits x.2) = true
  | [], _, _, _, _, _, m => nomatch m
  | (_, .val _) :: _, g, (_, rest), h, s, x, m => opens_fit (Ctx.goes_cons.1 g).2 rest h s x m
  | (_, .duty _ _) :: _, g, (_, rest), h, s, x, m => opens_fit (Ctx.goes_cons.1 g).2 rest h s x m
  | (_, .res r) :: _, g, (a, rest), ⟨⟨o, ho, tr, w, p⟩, h⟩, s, x, m => by
    have ⟨g, g'⟩ := Ctx.goes_cons.1 g
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨t, c, tr⟩ := true_core.1 tr
      simp only [Ty.goes, c] at g
      simp only [Kernel.is, s _ (.head _) o ho, Option.any_some, Res.now, c]
      exact Thing.now_fits g (by cases t <;> exact tr) rfl p
    · exact opens_fit g' rest h (fun fd m => s fd (.tail _ m)) x m

theorem Env.portable {bases : List Res} {k : Kernel} : {Γ : Ctx} → (g : Γ.goes bases = true) → (e : Env T Γ) → e.all (Holds bases k) →
    ∀ h ∈ e.handles, ∃ o, k h.fd = some o ∧ o.watched = h.known ∧ o.phase.portable = true
  | [], _, _, _, _, m => nomatch m
  | (_, .val _) :: _, g, (_, rest), h, x, m => portable (Ctx.goes_cons.1 g).2 rest h x m
  | (_, .duty _ _) :: _, g, (_, rest), h, x, m => portable (Ctx.goes_cons.1 g).2 rest h x m
  | (_, .res r) :: _, g, (a, rest), ⟨⟨o, ho, tr, w, p⟩, h⟩, x, m => by
    have ⟨g, g'⟩ := Ctx.goes_cons.1 g
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨t, c, tr⟩ := true_core.1 tr
      simp only [Ty.goes, c] at g
      exact ⟨o, ho, w, Thing.portable_of g tr⟩
    · exact portable g' rest h x m

theorem unwatch_safe {epoll : Option UInt32} : (l : List Handle) → {k : Kernel} → (∀ fd, epoll = some fd → ∃ e, k fd = some e ∧ e.phase = .epoll) → (l.map (·.fd)).Nodup →
    (∀ h ∈ l, ∃ o, k h.fd = some o ∧ o.watched = h.known ∧ o.phase.portable = true) →
    (unwatch epoll l).safe k fun good k' => good = true →
      (∀ fd ∈ l.map (·.fd), ∀ o, k fd = some o → k' fd = some { o with watched := false }) ∧ ∀ fd, fd ∉ l.map (·.fd) → k' fd = k fd
  | [], _, _, _, _ => fun _ => ⟨fun _ m => (nomatch m), fun _ _ => rfl⟩
  | h :: l, k, kind, once, all => by
    obtain ⟨o, ho, w, p⟩ := all h (.head _)
    simp only [List.map_cons, List.nodup_cons] at once
    have others {h'} (m : h' ∈ l) : h'.fd ≠ h.fd := fun q => once.1 (q ▸ List.mem_map_of_mem m)
    unfold unwatch
    split
    · next known =>
      split
      case h_2 => exact fun e => by cases e
      next epoll =>
      obtain ⟨e, he, ep⟩ := kind epoll rfl
      have ne : epoll ≠ h.fd := by rintro rfl; rw [he] at ho; cases ho; simp [ep, Phase.portable] at p
      refine ⟨by simp [may.eq_def, Kernel.is, he, ep, ho, w, known], fun _ k₁ q => ?_, fun _ q => by cases q⟩
      simp only [after.eq_def, Option.some.injEq] at q
      have same {fd} (n : fd ≠ h.fd) : k₁ fd = k fd := by subst q; simp [Kernel.change, Kernel.set, n]
      have mine : k₁ h.fd = some { o with watched := false } := by subst q; simp [Kernel.change, Kernel.set, ho]
      refine Talk.safe_mono (unwatch_safe l (fun _ q => by cases q; exact ⟨e, (same ne).trans he, ep⟩) once.2 fun h' m => by rw [same (others m)]; exact all h' (.tail _ m)) fun good k' g good_ => ?_
      have g := g good_
      refine ⟨fun fd m o' ho' => ?_, fun fd n => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · rw [ho] at ho'; cases ho'; rw [g.2 _ once.1]; exact mine
        · obtain ⟨h', m', rfl⟩ := List.mem_map.1 m
          exact g.1 _ m _ ((same (others m')).trans ho')
      · simp only [List.map_cons, List.mem_cons, not_or] at n
        rw [g.2 _ n.2, same n.1]
    · next known =>
      refine Talk.safe_mono (unwatch_safe l kind once.2 fun h' m => all h' (.tail _ m)) fun good k' g good_ => ?_
      have g := g good_
      refine ⟨fun fd m o' ho' => ?_, fun fd n => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · rw [ho] at ho'; cases ho'
          have : o.watched = false := by rw [w]; simpa using known
          rw [g.2 _ once.1, ho, ← this]
        · exact g.1 _ m _ ho'
      · simp only [List.map_cons, List.mem_cons, not_or] at n
        exact g.2 _ n.2

end Tsunagi.Core
