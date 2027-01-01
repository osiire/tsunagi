module
public import Tsunagi.Run.Node
/-! A task as the machine has it: as a place in the graph, or as a function that does the same. What the function does at each moment is what the graph says,
and the proof of that goes with it. So `Tsunagi/Run/Safe.lean` need not know which of the two it is. -/

@[expose] public section
namespace Tsunagi.Core
open Linux
variable {T : Types}

/-- A value that is there for proofs only. Nothing of it is left when the program runs. -/
structure Ghost (α : Type u) : Type u where
  is : α → Prop
  one : ∃ a, ∀ b, is b ↔ b = a
def Ghost.of {α : Type u} (a : α) : Ghost α := ⟨(· = a), a, fun _ => .rfl⟩
noncomputable def Ghost.out {α : Type u} (g : Ghost α) : α := Classical.choose g.one
@[simp] theorem Ghost.out_of {α : Type u} (a : α) : (Ghost.of a).out = a := (((Classical.choose_spec (Ghost.of a).one) a).1 rfl).symm

/-- How a wait ended. -/
inductive How | ready | late | told

/-- What a task can want of the machine, and what it hears when it goes on. -/
inductive Ask (P : Prog T) : Type → Type
  | wait (until_ : Nat) : Ask P Bool
  | listen (until_ key : Nat) : Ask P How
  | tell (key : Nat) : Ask P Unit
  | count : Ask P Nat
  | serve (listener : Handle) (most : Nat) (key : Option Nat) : Ask P (Handle ⊕ Ending)
  /-- `()`: there are no other threads, so it has to do it itself. -/
  | apart (job : Job P) : Ask P (Did T P.world.sigs[job.part] ⊕ Unit)
  | begin (job : Job P) : Ask P Unit
  | await (id : Nat) (part : Fin P.world.sigs.size) : Ask P (Did T P.world.sigs[part])
  | forget (id : Nat) : Ask P Unit
  | openBox (queue most : Nat) : Ask P (Handle × To)
  | closeBox (box : Handle) : Ask P Unit
  /-- 0: ok, 1: full, 2: gone. -/
  | post (to : Nat) (what : Letter P) : Ask P (Fin 3)
  | receive (box : Handle) (queue : Fin P.world.queues.length) : Ask P (P.world.queues[queue].val.den T)
  /-- `none`: it is late. -/
  | receiveBy (box : Handle) (queue : Fin P.world.queues.length) (until_ : Nat) : Ask P (Option (P.world.queues[queue].val.den T))
  | when_ (t : Tries P) : Ask P (Did T t.f.sig)
  /-- `none`: something can be read. -/
  | whenRead (t : Tries P) : Ask P (Option (Did T t.f.sig))
  | spawn (new : At P) : Ask P Unit
  | finish : Ask P Empty
  | exit (status : UInt8) : Ask P Empty
def Ask.turn {P : Prog T} {A : Type u} : {ι : Type} → Ask P ι → (ι → A) → Turn P A
  | _, .wait u, g => .wait u (g true) (g false)
  | _, .listen u key, g => .listen u key (g .ready) (g .told) (g .late)
  | _, .tell key, g => .tell key (g ())
  | _, .count, g => .count g
  | _, .serve listener most key, g => .serve listener most key (fun c => g (.inl c)) (fun how => g (.inr how))
  | _, .apart job, g => .apart job (fun d => g (.inl d)) (g (.inr ()))
  | _, .begin job, g => .begin job (g ())
  | _, .await id part, g => .await id part g
  | _, .forget id, g => .forget id (g ())
  | _, .openBox q most, g => .openBox q most fun box to => g (box, to)
  | _, .closeBox box, g => .closeBox box (g ())
  | _, .post to what, g => .post to what (g 0) (g 1) (g 2)
  | _, .receive box q, g => .receive box q g none none
  | _, .receiveBy box q until_, g => .receive box q (fun a => g (some a)) (some (until_, g none)) none
  | _, .when_ t, g => .when_ t g none none
  | _, .whenRead t, g => .when_ t (fun d => g (some d)) (some (g none)) none
  | _, .spawn new, g => .spawn new (g ())
  | _, .finish, _ => .finish
  | _, .exit status, _ => .exit status
def Turn.map {P : Prog T} {A : Type u} {B : Type v} (f : A → B) : Turn P A → Turn P B
  | .go a => .go (f a)
  | .wait u a b => .wait u (f a) (f b)
  | .listen u key a b c => .listen u key (f a) (f b) (f c)
  | .tell key a => .tell key (f a)
  | .serve listener most key c e => .serve listener most key (fun x => f (c x)) (fun x => f (e x))
  | .count a => .count fun n => f (a n)
  | .apart job back here => .apart job (fun d => f (back d)) (f here)
  | .report r => .report r
  | .begin job a => .begin job (f a)
  | .await id part back => .await id part fun d => f (back d)
  | .forget id a => .forget id (f a)
  | .openBox q most back => .openBox q most fun box to => f (back box to)
  | .closeBox box a => .closeBox box (f a)
  | .post to what a b c => .post to what (f a) (f b) (f c)
  | .receive box q got late self => .receive box q (fun a => f (got a)) (late.map fun x => (x.1, f x.2)) (self.map f)
  | .when_ t got ready self => .when_ t (fun d => f (got d)) (ready.map f) (self.map f)
  | .spawn new a => .spawn new (f a)
  | .finish => .finish
  | .exit status => .exit status
theorem Ask.map_turn {P : Prog T} {A : Type u} {B : Type v} (f : A → B) {ι : Type} (q : Ask P ι) (g : ι → A) : (q.turn g).map f = q.turn fun i => f (g i) := by
  cases q <;> rfl

/-- What a function knows of it. -/
def Turn.stays {P : Prog T} {A : Type u} : Turn P A → Turn P A
  | .receive box q got late _ => .receive box q got late none
  | .when_ t got ready _ => .when_ t got ready none
  | t => t

/-- What there is around a task that runs. `id` is the number under which it would wait. -/
structure Around (P : Prog T) where
  epoll : UInt32
  all : Shared P
  id : Nat
  busy : Bool

end Tsunagi.Core
namespace Tsunagi.Fun
/-- A talk with the kernel, and with the machine: when it stops, others may run, and `σ` is what they may have changed. -/
inductive Task (Q : Type → Type) (σ α : Type) : Type 1
  | done (a : α)
  | call {β : Type} (c : Linux.Call β) (next : Except UInt32 β → Task Q σ α)
  /-- `left` is what the others find. -/
  | stop {ι : Type} (q : Q ι) (left : σ) (next : ι → σ → Task Q σ α)
end Tsunagi.Fun
namespace Tsunagi.Core
open Linux
variable {T : Types} {P : Prog T}

/-- A whole task. `error`: the function has given up, since it counts how often it goes round, and this is what it leaves. -/
abbrev Whole (P : Prog T) := Fun.Task (Ask P) (Around P) (Except (Around P) (Around P × Report P))
abbrev Around.turn (w : Around P) (a : At P) : Talk (Shared P × Turn P (At P)) := a.turn w.all w.epoll w.id w.busy

/-- The function does what `u` says, then what the graph says. Nodes that ask nobody are gone through at once. -/
inductive Follows : Around P → Talk (Shared P × Turn P (At P)) → Whole P → Prop
  | none (w u left) : Follows w u (.done (.error left))
  | go {w : Around P} {all a t} (h : Follows w (Around.turn { w with all } a) t) : Follows w (.done (all, .go a)) t
  | call {w : Around P} {β : Type} (c : Call β) {g f} (h : ∀ r, Follows w (g r) (f r)) : Follows w (.call c g) (.call c f)
  | stop {w : Around P} {ι : Type} (q : Ask P ι) (left : Around P) (g : ι → At P) {t : Turn P (At P)} (e : t.stays = q.turn g) {f} (h : ∀ i w', Follows w' (w'.turn (g i)) (f i w')) :
      Follows w (.done (left.all, t)) (.stop q left f)
  | report {w : Around P} (w' : Around P) (r : Report P) : Follows w (.done (w'.all, .report r)) (.done (.ok (w', r)))
/-- Going through nodes that ask nobody. -/
inductive Leads (w : Around P) : Talk (Shared P × Turn P (At P)) → Talk (Shared P × Turn P (At P)) → Prop
  | here (u) : Leads w u u
  | go {all a v} (h : Leads w (Around.turn { w with all } a) v) : Leads w (.done (all, .go a)) v

theorem Follows.of_call {w : Around P} {u} {β : Type} {c : Call β} {f} (h : Follows w u (.call c f)) :
    ∃ g, Leads w u (.call c g) ∧ ∀ r, Follows w (g r) (f r) := by
  generalize e : Fun.Task.call c f = t at h
  induction h with
  | go _ ih => obtain ⟨g, l, h⟩ := ih e; exact ⟨g, .go l, h⟩
  | call c h => cases e; exact ⟨_, .here _, h⟩
  | _ => cases e
theorem Follows.of_stop {w : Around P} {u} {ι : Type} {q : Ask P ι} {left} {f} (h : Follows w u (.stop q left f)) :
    ∃ g : ι → At P, (∃ t : Turn P (At P), t.stays = q.turn g ∧ Leads w u (.done (left.all, t))) ∧ ∀ i w', Follows w' (w'.turn (g i)) (f i w') := by
  generalize e : Fun.Task.stop q left f = t at h
  induction h with
  | go _ ih => obtain ⟨g, ⟨t, s, l⟩, h⟩ := ih e; exact ⟨g, ⟨t, s, .go l⟩, h⟩
  | stop q left g s h => cases e; exact ⟨g, ⟨_, s, .here _⟩, h⟩
  | _ => cases e
theorem Follows.of_report {w : Around P} {u} {w' : Around P} {r : Report P} (h : Follows w u (.done (.ok (w', r)))) : Leads w u (.done (w'.all, .report r)) := by
  generalize e : (Fun.Task.done (.ok (w', r)) : Whole P) = t at h
  induction h with
  | go _ ih => exact .go (ih e)
  | report => cases e; exact .here _
  | _ => cases e

/-- A task that waits, or that runs. -/
inductive Live (P : Prog T) : Type 1
  | graph (a : At P)
  | fn (run : Around P → Whole P) (at_ : Ghost (At P)) (ok : ∀ w, Follows w (w.turn at_.out) (run w))
/-- Where it is in the graph. -/
noncomputable def Live.at : Live P → At P
  | .graph a => a
  | .fn _ at_ _ => at_.out

/-- What a function does until it stops. What the tasks share is only in `t`: if it were kept here too, a table in a cell would be copied when it is changed. The last two arguments are only for the proof. -/
def speak : (t : Whole P) → {w : Around P} → (u : Ghost (Talk (Shared P × Turn P (At P)))) → Follows w u.out t → Talk (Shared P × Turn P (Live P))
  | .done (.ok (w, r)), _, _, _ => .done (w.all, .report r)
  -- After so many rounds that nobody will see it. There is no way back into the graph from here.
  | .done (.error w), _, _, _ => .call (.print "Tsunagi: a task has gone round too often.\n".toUTF8) fun _ => .done (w.all, .exit 1)
  | .call c f, w, _, h => .call c fun r => speak (f r) (w := w) ⟨(· = h.of_call.choose r), _, fun _ => .rfl⟩ (by change Follows _ (Ghost.of (h.of_call.choose r)).out _; rw [Ghost.out_of]; exact h.of_call.choose_spec.2 r)
  | .stop q left f, _, _, h => .done (left.all, q.turn fun i => .fn (f i) ⟨(· = h.of_stop.choose i), _, fun _ => .rfl⟩ (by change ∀ w, Follows w (w.turn (Ghost.of (h.of_stop.choose i)).out) _; rw [Ghost.out_of]; exact h.of_stop.choose_spec.2 i))

/-- Goes on until the task waits or ends, or, in the graph, for 1000 nodes. -/
def Live.turns (epoll : UInt32) (id : Nat) (busy : Bool) (all : Shared P) : Live P → Talk (Shared P × Turn P (Live P))
  | .graph a => (At.turns epoll id busy 1000 all a).bind fun (all, turn) => .done (all, turn.map .graph)
  | .fn run at_ ok => speak (run ⟨epoll, all, id, busy⟩) (w := ⟨epoll, all, id, busy⟩) ⟨(· = At.turn all epoll id busy at_.out), _, fun _ => .rfl⟩ (by change Follows _ (Ghost.of (At.turn all epoll id busy at_.out)).out _; rw [Ghost.out_of]; exact ok ⟨epoll, all, id, busy⟩)

end Tsunagi.Core
