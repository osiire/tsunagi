module
public import Tsunagi.Linux.Spec
/-! **What the other side gets.** For each connection we write down two things: all that we began to send,
one after the other (`asked`), and all that Linux has taken (`accepted`). As long as every call is one that
we may make, nothing is lost, doubled or mixed up: `accepted`, and then what is pending, is `asked`. -/

@[expose] public section
namespace Tsunagi.Linux

structure Stream where
  asked : ByteArray := .empty
  accepted : ByteArray := .empty
abbrev Streams := UInt32 → Stream
def Streams.at (s : Streams) (fd : UInt32) (new : Stream) : Streams := fun x => if x = fd then new else s x

/-- What comes from another thread. Here we count from then on: only what is pending was asked for. -/
def Streams.come (s : Streams) : List (UInt32 × Open) → Streams
  | [] => s
  | (fd, o) :: l => (s.at fd { asked := o.pending }).come l

/-- After an answer. A new descriptor begins with nothing. -/
def Streams.after (s : Streams) : {α : Type} → Call α → α → Streams
  | _, .send _ fd bytes sent fresh, n => s.at fd {
      asked := if fresh then (s fd).asked ++ bytes else (s fd).asked
      accepted := (s fd).accepted ++ bytes.extract sent (sent + n.toNat) }
  | _, .socket .., fd | _, .accept _, fd | _, .epollCreate, fd | _, .openFile .., fd | _, .create _, fd
  | _, .openDir .., fd | _, .openData .., fd | _, .createIn .., fd | _, .openInput, fd | _, .signals, fd | _, .spawn .., fd
  | _, .udp _, fd | _, .localSocket, fd | _, .openTerminal, fd | _, .notices, fd | _, .crew .., (_, fd) | _, .enlist _, fd | _, .openBox .., (fd, _) => s.at fd {}
  | _, .pipe, (read, write) => (s.at read {}).at write {}
  | _, @Call.nextJob _ _ _ _ _ _ _, job => s.come (Carried.opens job)
  | _, @Call.reports .., l | _, @Call.endBox .., l => s.come (l.flatMap Carried.opens)
  | _, @Call.poll .., letter => s.come (Carried.opens letter)
  | _, _, _ => s
/-- After an error. If it only says "later", we have begun to send, and Linux has taken nothing. -/
def Streams.failed (s : Streams) : {α : Type} → Call α → UInt32 → Streams
  | _, .send _ fd bytes _ fresh, e =>
    if passing e && fresh then s.at fd { s fd with asked := (s fd).asked ++ bytes } else s
  | _, _, _ => s

/-- One way that a talk can go: Linux gives answers that the table allows, and at the end there is `b`. -/
def Talk.goes {β : Type u} : Talk β → Kernel → Streams → β → Kernel → Streams → Prop
  | .done a, k, s, b, k', s' => a = b ∧ k = k' ∧ s = s'
  | .call c next, k, s, b, k', s' =>
    (∃ a k₁, after k c a = some k₁ ∧ (next (.ok a)).goes k₁ (s.after c a) b k' s') ∨
    (∃ e, (next (.error e)).goes (failed k c e) (s.failed c e) b k' s')

/-- Linux has taken all that we began to send, in this order, but for what is pending. -/
def Kept (k : Kernel) (s : Streams) : Prop :=
  ∀ fd o, k fd = some o → (s fd).accepted ++ o.pending = (s fd).asked

variable {k k' : Kernel} {s : Streams}

theorem Kept.set (h : Kept k s) (fd : UInt32) (o : Option Open) (new : Stream)
    (good : ∀ o', o = some o' → new.accepted ++ o'.pending = new.asked) : Kept (k.set fd o) (s.at fd new) := by
  intro x o' e
  by_cases q : x = fd
  · subst q; simp only [Kernel.set, ite_true] at e; simpa [Streams.at] using good o' e
  · simp only [Kernel.set, q, ite_false] at e; simpa [Streams.at, q] using h x o' e

theorem Streams.at_same (s : Streams) (fd : UInt32) : s.at fd (s fd) = s := by
  funext x; by_cases q : x = fd <;> simp [Streams.at, q]

/-- A change that leaves alone what is pending. -/
theorem Kept.change (h : Kept k s) (fd : UInt32) (f : Open → Open) (same : ∀ o, (f o).pending = o.pending) :
    Kept (k.change fd f) s := by
  have := h.set fd ((k fd).map f) (s fd) fun o' e => by
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [same]; exact h fd o ho
  rwa [Streams.at_same] at this

theorem Kept.close (h : Kept k s) (fd : UInt32) : Kept (k.set fd none) s := by
  have := h.set fd none (s fd) fun _ e => by cases e
  rwa [Streams.at_same] at this

theorem Kept.give (h : Kept k s) {fd : UInt32} {o : Open} (none_ : o.pending = .empty) (e : k.give fd o = some k') :
    Kept k' (s.at fd {}) := by
  unfold Kernel.give at e; split at e <;> cases e
  exact h.set fd _ _ fun o' q => by cases q; simp [none_]

theorem Kept.come {l : List (UInt32 × Open)} (h : Kept k s) (e : k.giveAll l = some k') : Kept k' (s.come l) := by
  induction l generalizing k s with
  | nil => cases e; exact h
  | cons x l ih =>
    obtain ⟨k₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    refine ih ?_ e₂
    unfold Kernel.give at e₁; split at e₁ <;> cases e₁
    exact h.set _ _ _ fun o' q => by cases q; simp
theorem Kept.without (h : Kept k s) (l : List (UInt32 × Open)) : Kept (k.without l) s := fun fd o e => by
  unfold Kernel.without at e; split at e
  · cases e
  · exact h fd o e

theorem pieces (b : ByteArray) {i n : Nat} (h : i + n ≤ b.size) :
    b.extract i (i + n) ++ b.extract (i + n) b.size = b.extract i b.size := by
  rw [ByteArray.extract_append_extract]; congr 1 <;> omega

/-- What a call to send does to the stream. -/
theorem Kept.sends (h : Kept k s) {way : Way} {fd : UInt32} {bytes : ByteArray} {sent : Nat} {fresh : Bool}
    (allowed : may k (.send way fd bytes sent fresh) = true) (n : Nat) (few : n ≤ bytes.size - sent) :
    Kept (k.change fd ({ · with pending := bytes.extract (sent + n) bytes.size })) (s.at fd {
      asked := if fresh then (s fd).asked ++ bytes else (s fd).asked
      accepted := (s fd).accepted ++ bytes.extract sent (sent + n) }) := by
  refine h.set fd _ _ fun o' e => ?_
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 e
  have was := h fd o ho
  simp only [may.eq_def, Kernel.is, ho, Option.any_some, Bool.and_eq_true] at allowed
  have rest := allowed.2
  have all : bytes.extract sent (sent + n) ++ bytes.extract (sent + n) bytes.size = bytes.extract sent bytes.size := by
    by_cases q : sent ≤ bytes.size
    · exact pieces bytes (by omega)
    · have : n = 0 := by omega
      subst this; simp
  dsimp only
  rw [ByteArray.append_assoc, all]
  cases fresh
  · have rest : o.pending = bytes.extract sent bytes.size := by simpa using rest
    simp only [Bool.false_eq_true, ite_false]; rw [← rest]; exact was
  · have rest : o.pending.isEmpty = true ∧ sent = 0 := by simpa using rest
    have none_ : o.pending = .empty := by simpa [ByteArray.isEmpty, ByteArray.size_eq_zero_iff] using rest.1
    rw [none_, ByteArray.append_empty] at was
    simp only [ite_true, rest.2, ByteArray.extract_zero_size, was]

theorem Kept.after {α : Type} (h : Kept k s) (c : Call α) (allowed : may k c = true) {a : α}
    (e : Linux.after k c a = some k') : Kept k' (s.after c a) := by
  -- `eq_def`, and the answer in its parts first: else Lean makes, and compiles, a function for each match.
  cases c
  case pipe =>
    obtain ⟨read, write⟩ := a
    simp only [Linux.after.eq_def] at e
    obtain ⟨k₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    exact (h.give rfl e₁).give rfl e₂
  case outcome =>
    cases a <;> cases e
    · exact h
    · exact h.change _ _ fun _ => rfl
  all_goals simp only [Linux.after.eq_def, Option.some.injEq] at e
  case socket | accept | epollCreate | openFile | create | createIn | openDir | openData | openInput | signals | spawn | udp | localSocket | openTerminal | notices | crew | enlist | openBox => exact h.give rfl e
  case send way fd bytes sent fresh =>
    split at e <;> cases e
    next few => exact h.sends allowed _ few
  case close | closeBox => subst e; exact h.close _
  case hand | report | park | parkAt => subst e; exact h.without _
  case nextJob | reports | endBox | poll => exact h.come e
  case post => subst e; split
               · exact h.without _
               · exact h
  case recv | read | write | readAt | writeAt | output | random | sendTo | receiveFrom => split at e <;> cases e; exact h
  all_goals first
    | (subst e; exact h)
    | (subst e; exact h.change _ _ fun _ => rfl)

theorem Kept.failed {α : Type} (h : Kept k s) (c : Call α) (allowed : may k c = true) (e : UInt32) :
    Kept (Linux.failed k c e) (s.failed c e) := by
  cases c <;> simp only [Linux.failed, Streams.failed]
  case send way fd bytes sent fresh =>
    by_cases p : passing e = true
    · have := h.sends allowed 0 (Nat.zero_le _)
      simp only [Nat.add_zero, ByteArray.extract_same, ByteArray.append_empty] at this
      cases fresh
      · simpa [p, Streams.at_same] using this
      · simpa [p] using this
    · simp only [p]; exact h.change _ _ fun _ => rfl
  case close | closeBox => exact h.close _
  case connect | recv => split <;> first | exact h | exact h.change _ _ fun _ => rfl
  case endSending | outcome | rawOff => exact h.change _ _ fun _ => rfl
  all_goals exact h

/-- **Whatever Linux answers: if all calls are allowed, the other side gets what we asked for.** -/
theorem Talk.safe_kept {β : Type u} {t : Talk β} {post : β → Kernel → Prop} (safe : t.safe k post) (h : Kept k s)
    {b : β} {s' : Streams} (g : t.goes k s b k' s') : Kept k' s' ∧ post b k' := by
  induction t generalizing k s with
  | done a => obtain ⟨rfl, rfl, rfl⟩ := g; exact ⟨h, safe⟩
  | call c next ih =>
    rcases g with ⟨a, k₁, e, g⟩ | ⟨e, g⟩
    · exact ih _ (safe.2.1 a k₁ e) (h.after c safe.1 e) g
    · exact ih _ (safe.2.2 e) (h.failed c safe.1 e) g
end Tsunagi.Linux
