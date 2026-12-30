module
public import Tsunagi.Run.Functions
@[expose] public section
namespace Tsunagi.Fun
open Tsunagi.Core Tsunagi.Linux
variable {T : Types} {P : Prog T}
/-! What a library proves once: a function does what the graph of a part says, whatever numbers the program gives to its types, cells and parts. -/

def fallsIn {home : String} {sig : Sig} (b : Body P.world home sig) (head : Nat → Bool) (rank : Nat → Nat) : Bool :=
  (List.finRange b.ctxs.size).all fun i => (List.finRange (b.block i).sig.outs.length).all fun o =>
    match ((b.block i).next o).target with
    | .exit _ => true
    | .node t => head t || decide (rank t < rank i)
theorem falls_in (p : Fin P.world.sigs.size) (head : Nat → Bool) (rank : Nat → Nat) : falls p head rank = fallsIn (P.body p) head rank := by
  unfold falls fallsIn; congr; funext i; congr; funext o; generalize (((P.body p).block i).next o).target = t; cases t <;> rfl
/-- `f` goes the way of the graph `b`, if the other parts do what `C` says. Nothing here knows which part of the program it is. -/
def Does {home : String} {sig : Sig} (b : Body P.world home sig) (C : Nat → Calls P) (f : Nat → Env T sig.needs → Around P → Run P sig) : Prop :=
  ∃ (fs : Nat → (i : Fin b.ctxs.size) → Nat → Env T (there b.ctxs sig.outs (.node i)) → Around P → Run P sig) (head : Nat → Bool) (rank : Nat → Nat),
    (∀ c (i : Fin b.ctxs.size), head i = true → ∀ env w, fs c i 0 env w = .done (.error w)) ∧
    (∀ c i j env w, fs c i (j + (head i).toNat) env w = nodeOf (C c) (b.block i) (goOf (fs c) j) env w) ∧
    fallsIn b head rank = true ∧ ∀ n e w, f n e w = goOf (fs n) n b.entry.target (b.entry.fits.run e) w
theorem Does.same {p : Fin P.world.sigs.size} {C : Nat → Calls P} {f} (h : Does (P.body p) C f) (calls : ∀ p', Same p' fun n => C n p') : Same p f := by
  obtain ⟨fs, head, rank, zero, step, fall, eq⟩ := h
  have := same_of C calls fs head rank zero step ((falls_in p head rank).trans fall)
  rwa [show f = _ from funext fun n => funext fun e => funext fun w => eq n e w]

/-- Another part, under a number that is not known here. Its type is. -/
def callAt (call : Calls P) (p : Fin P.world.sigs.size) {s : Sig} (h : P.world.sigs[p] = s) : Env T s.needs → Around P → Run P s := h ▸ call p
def opCall {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) : Op W home s := h ▸ .call p
def opApart {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes : s.goes W.bases = true) (ends : s.outs.isEmpty = false) : Op W home s :=
  h ▸ .apart p (by rw [h]; exact goes) (by rw [h]; exact ends)
@[inline] def apartAt (p : Fin P.world.sigs.size) {s : Sig} (h : P.world.sigs[p] = s) (goes : s.goes P.world.bases = true) (e : Env T s.needs) (here : Around P → Run P s) (w : Around P) : Run P s :=
  cast (by rw [h]) (apart (P := P) p (by rw [h]; exact goes) (cast (by rw [h]) e) (fun w => cast (by rw [h]) (here w)) w)
theorem does_call (call : Calls P) {home : String} (p) {s : Sig} (h : P.world.sigs[p] = s) (e w) : does call (opCall (home := home) p h) e w = callAt call p h e w := by subst h; rfl
theorem does_apart (call : Calls P) {home : String} (p) {s : Sig} (h : P.world.sigs[p] = s) (goes ends) (e w) :
    does call (opApart (home := home) p h goes ends) e w = apartAt p h goes e (callAt call p h e) w := by
  subst h; rfl
theorem forks_apart {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes ends) : (s.outs.isEmpty || (opApart (W := W) (home := home) p h goes ends).forks) = false := by subst h; change (_ || false) = false; rw [ends]; rfl
theorem whole_apart {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes ends) : (opApart (W := W) (home := home) p h goes ends).wholeTask = false := by subst h; change (_ || false) = false; rw [ends]; rfl
theorem forks_call {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) : (opCall (W := W) (home := home) p h).forks = false := by subst h; rfl
theorem whole_call {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (ends : s.outs.isEmpty = false) : (opCall (W := W) (home := home) p h).wholeTask = false := by subst h; change (_ || false) = false; rw [ends]; rfl

theorem le_refl (r : Res) : r.le r = true := by simp [Res.le]
/-- To make a state of the library, and to open it, under a number that is not known here. -/
def opMake {W : World T} (i : Fin W.states.length) {S : State} (h : W.states[i] = S) : Op W S.home (S.making i) := h ▸ .make i rfl
def opOpen {W : World T} (i : Fin W.states.length) {S : State} (h : W.states[i] = S) : Op W S.home (S.opening i) := h ▸ .open_ i rfl
@[inline] def makeAt (i : Fin P.world.states.length) (S : State) (e : Env T (S.making i).needs) (w : Around P) : Run P (S.making i) := .done (.ok (w, S.make i e))
@[inline] def openAt (i : Fin P.world.states.length) (S : State) (e : Env T (S.opening i).needs) (w : Around P) : Run P (S.opening i) := .done (.ok (w, S.open i e))
theorem does_make (call : Calls P) (i) {S : State} (h : P.world.states[i] = S) (e w) : does call (opMake i h) e w = makeAt i S e w := by subst h; rfl
theorem does_open (call : Calls P) (i) {S : State} (h : P.world.states[i] = S) (e w) : does call (opOpen i h) e w = openAt i S e w := by subst h; rfl
theorem forks_make {W : World T} (i : Fin W.states.length) {S : State} (h : W.states[i] = S) : ((S.making i).outs.isEmpty || (opMake i h).forks) = false := by subst h; rfl
theorem whole_make {W : World T} (i : Fin W.states.length) {S : State} (h : W.states[i] = S) : (opMake i h).wholeTask = false := by subst h; rfl
theorem forks_open {W : World T} (i : Fin W.states.length) {S : State} (h : W.states[i] = S) : ((S.opening i).outs.isEmpty || (opOpen i h).forks) = false := by subst h; rfl
theorem whole_open {W : World T} (i : Fin W.states.length) {S : State} (h : W.states[i] = S) : (opOpen i h).wholeTask = false := by subst h; rfl

/-- The same for what one has to do. -/
def opOwe {W : World T} (i : Fin W.duties.length) {S : Owed} (h : W.duties[i] = S) : Op W S.home (S.making i) := h ▸ .owe i rfl
def opSettle {W : World T} (i : Fin W.duties.length) {S : Owed} (h : W.duties[i] = S) : Op W S.home (S.opening i) := h ▸ .settle i rfl
@[inline] def oweAt (i : Fin P.world.duties.length) (S : Owed) (e : Env T (S.making i).needs) (w : Around P) : Run P (S.making i) := .done (.ok (w, S.make i e))
@[inline] def settleAt (i : Fin P.world.duties.length) (S : Owed) (e : Env T (S.opening i).needs) (w : Around P) : Run P (S.opening i) := .done (.ok (w, S.open i e))
theorem does_owe (call : Calls P) (i) {S : Owed} (h : P.world.duties[i] = S) (e w) : does call (opOwe i h) e w = oweAt i S e w := by subst h; rfl
theorem does_settle (call : Calls P) (i) {S : Owed} (h : P.world.duties[i] = S) (e w) : does call (opSettle i h) e w = settleAt i S e w := by subst h; rfl
theorem forks_owe {W : World T} (i : Fin W.duties.length) {S : Owed} (h : W.duties[i] = S) : ((S.making i).outs.isEmpty || (opOwe i h).forks) = false := by subst h; rfl
theorem whole_owe {W : World T} (i : Fin W.duties.length) {S : Owed} (h : W.duties[i] = S) : (opOwe i h).wholeTask = false := by subst h; rfl
theorem forks_settle {W : World T} (i : Fin W.duties.length) {S : Owed} (h : W.duties[i] = S) : ((S.opening i).outs.isEmpty || (opSettle i h).forks) = false := by subst h; rfl
theorem whole_settle {W : World T} (i : Fin W.duties.length) {S : Owed} (h : W.duties[i] = S) : (opSettle i h).wholeTask = false := by subst h; rfl

/-- What another thread does while the task goes on. -/
def opBegin {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes : s.goes W.bases = true) (ends : s.outs.isEmpty = false) : Op W home (s.beginning p) :=
  h ▸ .begin p (by rw [h]; exact goes) (by rw [h]; exact ends)
def opAwait {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes : s.goes W.bases = true) (ends : s.outs.isEmpty = false) : Op W home (s.awaiting p) :=
  h ▸ .await p (by rw [h]; exact goes) (by rw [h]; exact ends)
def opForget {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (plain : s.outs.all (·.2.noRes) = true) : Op W home (forgetting p) :=
  .forget p (by rw [h]; exact plain)
def beginAt (p : Fin P.world.sigs.size) {s : Sig} (h : P.world.sigs[p] = s) (goes : s.goes P.world.bases = true) (e : Env T (s.beginning p).needs) (w : Around P) : Run P (s.beginning p) :=
  .stop (.begin ⟨w.id, p, (by rw [h]; exact goes), cast (by rw [h]; rfl) e⟩) w fun _ w' => .done (.ok (w', (⟨(0 : Fin 1), w.id, ()⟩ : Did T (s.beginning p))))
def awaitAt (p : Fin P.world.sigs.size) {s : Sig} (h : P.world.sigs[p] = s) (e : Env T (s.awaiting p).needs) (w : Around P) : Run P (s.awaiting p) :=
  .stop (.await e.1 p) w fun d w => .done (.ok (w, cast (by rw [h]) (d.awaited p)))
def forgetAt (p : Fin P.world.sigs.size) (e : Env T (forgetting p).needs) (w : Around P) : Run P (forgetting p) :=
  .stop (.forget e.1) w fun _ w => .done (.ok (w, (⟨(0 : Fin 1), ()⟩ : Did T (forgetting p))))
theorem does_begin (call : Calls P) {home : String} (p) {s : Sig} (h : P.world.sigs[p] = s) (goes ends) (e w) : does call (opBegin (home := home) p h goes ends) e w = beginAt p h goes e w := by subst h; rfl
theorem does_await (call : Calls P) {home : String} (p) {s : Sig} (h : P.world.sigs[p] = s) (goes ends) (e w) : does call (opAwait (home := home) p h goes ends) e w = awaitAt p h e w := by subst h; rfl
theorem does_forget (call : Calls P) {home : String} (p) {s : Sig} (h : P.world.sigs[p] = s) (plain) (e w) : does call (opForget (home := home) p h plain) e w = forgetAt p e w := rfl
theorem forks_begin {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes ends) : ((s.beginning p).outs.isEmpty || (opBegin (W := W) (home := home) p h goes ends).forks) = false := by subst h; rfl
theorem whole_begin {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes ends) : (opBegin (W := W) (home := home) p h goes ends).wholeTask = false := by subst h; rfl
theorem forks_await {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes ends) : ((s.awaiting p).outs.isEmpty || (opAwait (W := W) (home := home) p h goes ends).forks) = false := by subst h; change (_ || false) = false; rw [show (Sig.awaiting _ _).outs.isEmpty = _ from ends]; rfl
theorem whole_await {W : World T} {home : String} (p : Fin W.sigs.size) {s : Sig} (h : W.sigs[p] = s) (goes ends) : (opAwait (W := W) (home := home) p h goes ends).wholeTask = false := by subst h; change (_ || false) = false; rw [show (Sig.awaiting _ _).outs.isEmpty = _ from ends]; rfl
end Tsunagi.Fun
