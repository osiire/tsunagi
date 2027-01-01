module
public import Tsunagi.Run.Machine
/-! Parts as functions. All here is proved once, for every program. -/
@[expose] public section
namespace Tsunagi.Fun
open Tsunagi.Core Tsunagi.Linux
set_option linter.unusedVariables false

namespace Task
variable {Q : Type → Type} {σ α β γ : Type}
def bind : Task Q σ α → (α → Task Q σ β) → Task Q σ β
  | .done a, f => f a
  | .call c next, f => .call c fun r => (next r).bind f
  | .stop q l next, f => .stop q l fun i s => (next i s).bind f
def ask : Talk α → Task Q σ α
  | .done a => .done a
  | .call c next => .call c fun r => ask (next r)
/-- If the first one has given up, that is all. It says what it leaves, so that nobody else has to keep that. -/
def andThen (t : Task Q σ (Except σ α)) (f : α → Task Q σ (Except σ β)) : Task Q σ (Except σ β) := t.bind fun | .ok a => f a | .error left => .done (.error left)

theorem bind_assoc (t : Task Q σ α) (f : α → Task Q σ β) (g : β → Task Q σ γ) : (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | done => rfl
  | call c _ ih => exact congrArg (Task.call c) (funext ih)
  | stop q l _ ih => exact congrArg (Task.stop q l) (funext fun b => funext fun s => ih b s)
theorem ask_bind (t : Talk α) (f : α → Talk β) : (ask (t.bind f) : Task Q σ β) = (ask t).bind fun a => ask (f a) := by
  induction t with
  | done => rfl
  | call c _ ih => exact congrArg (Task.call c) (funext ih)
theorem andThen_assoc (t : Task Q σ (Except σ α)) (f : α → Task Q σ (Except σ β)) (g : β → Task Q σ (Except σ γ)) :
    (t.andThen f).andThen g = t.andThen fun a => (f a).andThen g := by
  simp only [andThen, bind_assoc]; congr; funext a; cases a <;> rfl
theorem andThen_congr {t : Task Q σ (Except σ α)} {f g : α → Task Q σ (Except σ β)} (h : ∀ a, f a = g a) : t.andThen f = t.andThen g := by rw [funext h]

/-- What was done so far is the same, but the first may not have come so far. -/
inductive Le : Task Q σ (Except σ α) → Task Q σ (Except σ α) → Prop
  | none (left t) : Le (.done (.error left)) t
  | same (a) : Le (.done a) (.done a)
  | call {β : Type} (c : Call β) {f g} (h : ∀ r, Le (f r) (g r)) : Le (.call c f) (.call c g)
  | stop {ι : Type} (q : Q ι) (l : σ) {f g} (h : ∀ b s, Le (f b s) (g b s)) : Le (.stop q l f) (.stop q l g)
theorem Le.refl (t : Task Q σ (Except σ α)) : Le t t := by
  induction t with
  | done => exact .same _
  | call c _ ih => exact .call c ih
  | stop q l _ ih => exact .stop q l ih
theorem Le.trans {s t u : Task Q σ (Except σ α)} (a : Le s t) (b : Le t u) : Le s u := by
  induction a generalizing u with
  | none => exact .none _ _
  | same => exact b
  | call c _ ih => cases b with | call _ h => exact .call c fun r => ih r (h r)
  | stop q l _ ih => cases b with | stop _ _ h => exact .stop q l fun b s => ih b s (h b s)
theorem Le.of_bind (t : Task Q σ β) {f g : β → Task Q σ (Except σ α)} (h : ∀ b, Le (f b) (g b)) : Le (t.bind f) (t.bind g) := by
  induction t with
  | done b => exact h b
  | call c _ ih => exact .call c ih
  | stop q l _ ih => exact .stop q l ih
theorem Le.andThen {s t : Task Q σ (Except σ β)} {f g : β → Task Q σ (Except σ α)} (a : Le s t) (h : ∀ b, Le (f b) (g b)) : Le (s.andThen f) (t.andThen g) := by
  induction a with
  | none => exact .none _ _
  | same b => cases b with | error => exact .none _ _ | ok b => exact h b
  | call c _ ih => exact .call c ih
  | stop q l _ ih => exact .stop q l ih
end Task
open Tsunagi.Fun.Task

variable {T : Types} {P : Prog T}
/-- What becomes of a part. `error`: it has given up. -/
abbrev Run (P : Prog T) (s : Sig) := Task (Ask P) (Around P) (Except (Around P) (Around P × Did T s))

/-- An operation of Linux, or something of the machine. -/
def act {s : Sig} (a : Act s) (e : Env T s.needs) (w : Around P) : Run P s :=
  (ask (perform w.epoll w.id w.busy a e)).bind fun
    | .did d => .done (.ok (w, d))
    | .wait u ready timeout => .stop (.wait u) w fun b w => .done (.ok (w, if b then ready else timeout))
    | .listen u key ready told timeout => .stop (.listen u key) w fun how w => .done (.ok (w, match how with | .ready => ready | .late => timeout | .told => told))
    | .tell key d => .stop (.tell key) w fun _ w => .done (.ok (w, d))
    | .count d => .stop .count w fun n w => .done (.ok (w, d n))
    | .serve listener most key c e => .stop (.serve listener most key) w fun x w => .done (.ok (w, match x with | .inl x => c x | .inr x => e x))
    | .finish => .stop .finish w fun x => x.elim
    | .exit status => .stop (.exit status) w fun x => x.elim
/-- Another thread does it, or `here` if there is none. -/
def apart (part : Fin P.world.sigs.size) (goes : P.world.sigs[part].goes P.world.bases = true) (e : Env T P.world.sigs[part].needs) (here : Around P → Run P P.world.sigs[part])
    (w : Around P) : Run P P.world.sigs[part] :=
  .stop (.apart ⟨w.id, part, goes, e⟩) w fun x w => match x with | .inl d => .done (.ok (w, d)) | .inr () => here w
/-- A function that uses cells. -/
def owns (f : Fn T) (slots : Slots P.world.cells f.cells) (e : Env T f.sig.needs) (w : Around P) : Run P f.sig :=
  (ask (w.all.run f slots e)).bind fun x => .done (.ok ({ w with all := x.2 }, x.1))
/-- The same, and what comes then. All that holds the cells is taken apart first, so that nobody else has them while it runs, and it can change them in place. Written with `w.all.cells` twice, a table in a cell would be copied each time. -/
@[inline] def owning (f : Fn T) (slots : Slots P.world.cells f.cells) (e : Env T f.sig.needs) (w : Around P) {α : Type} (next : Did T f.sig → Around P → Task (Ask P) (Around P) (Except (Around P) α)) :
    Task (Ask P) (Around P) (Except (Around P) α) :=
  match w with
  | ⟨epoll, ⟨own, pools, common⟩, id, busy⟩ => match Shared.place common slots with
    | none => match slots.open own with
      | (mine, others) => match f.run e mine with
        | (did, mine) => next did ⟨epoll, ⟨slots.close mine others, pools, common⟩, id, busy⟩
    | some c => .call (.update c f.writes (f.within slots e)) fun
      | .ok did => next did ⟨epoll, ⟨own, pools, common⟩, id, busy⟩
      | .error _ => let r := f.within slots e own; next r.1 ⟨epoll, ⟨r.2, pools, common⟩, id, busy⟩
theorem owning_eq (f : Fn T) (slots : Slots P.world.cells f.cells) (e : Env T f.sig.needs) (w : Around P) {α : Type} (next : Did T f.sig → Around P → Task (Ask P) (Around P) (Except (Around P) α)) :
    owning f slots e w next = (owns f slots e w).andThen fun x => next x.2 x.1 := by
  obtain ⟨epoll, ⟨own, pools, common⟩, id, busy⟩ := w
  simp only [owning, owns, Shared.run]
  cases Shared.place common slots with
  | none => rfl
  | some c => exact congrArg (Task.call _) (funext fun r => by cases r <;> rfl)
/-- How it went with a letter: there, full or gone. -/
def _root_.Tsunagi.Core.Queue.sent (q : Queue) (i : Nat) : Fin 3 → Did T (q.sending i)
  | 0 => (⟨(0 : Fin 3), ()⟩ : Did T (q.sending i)) | 1 => (⟨(1 : Fin 3), ()⟩ : Did T (q.sending i)) | 2 => (⟨(2 : Fin 3), ()⟩ : Did T (q.sending i))
/-- What has come before the deadline. -/
def _root_.Tsunagi.Core.Queue.came (q : Queue) (i : Nat) (box : Handle) : Option (q.val.den T) → Did T (q.receivingBy i)
  | some data => (⟨(0 : Fin 2), box, data, ()⟩ : Did T (q.receivingBy i)) | none => (⟨(1 : Fin 2), box, ()⟩ : Did T (q.receivingBy i))
/-- A function that may wait for its cells. -/
def waits (f : When T) (slots : Slots P.world.cells f.cells) (e : Env T f.sig.needs) (w : Around P) : Run P f.sig := .stop (.when_ ⟨f, slots, e⟩) w fun d w => .done (.ok (w, d))
/-- `call` is what the other parts do. -/
def does (call : (p : Fin P.world.sigs.size) → Env T P.world.sigs[p].needs → Around P → Run P P.world.sigs[p]) {home : String} :
    {s : Sig} → Op P.world home s → Env T s.needs → Around P → Run P s
  | _, .act a, e, w => act a e w
  | _, .fn f slots, e, w => owns f slots e w
  | _, .call p, e, w => call p e w
  | _, .make i _, e, w => .done (.ok (w, P.world.states[i].make i e))
  | _, .open_ i _, e, w => .done (.ok (w, P.world.states[i].open i e))
  | _, .owe i _, e, w => .done (.ok (w, P.world.duties[i].make i e))
  | _, .settle i _, e, w => .done (.ok (w, P.world.duties[i].open i e))
  | _, .put seat _, e, w => let r := Pool.put _ seat e w.all.pools; .done (.ok ({ w with all := { w.all with pools := r.2 } }, r.1))
  | _, .take seat _, e, w => let r := Pool.take _ seat e w.all.pools; .done (.ok ({ w with all := { w.all with pools := r.2 } }, r.1))
  | _, .apart p goes _, e, w => apart p goes e (call p e) w
  | _, .begin p goes _, e, w => .stop (.begin ⟨w.id, p, goes, e⟩) w fun _ w' => .done (.ok (w', (⟨(0 : Fin 1), w.id, ()⟩ : Did T (P.world.sigs[p].beginning p))))
  | _, .await p _ _, (ticket, _), w => .stop (.await ticket p) w fun d w => .done (.ok (w, d.awaited p))
  | _, .openBox i, _, w => .stop (.openBox i P.world.queues[i].most) w fun x w => .done (.ok (w, (⟨(0 : Fin 1), x.1, x.2, ()⟩ : Did T (Queue.opening i))))
  | _, .closeBox i, (box, _), w => .stop (.closeBox box) w fun _ w => .done (.ok (w, (⟨(0 : Fin 1), ()⟩ : Did T (Queue.closing i))))
  | _, .post i, (to, data, _), w => if to.queue = i then .stop (.post to.box ⟨i, data⟩) w fun n w => .done (.ok (w, P.world.queues[i].sent i n)) else .done (.ok (w, P.world.queues[i].sent i 2))
  | _, .receive i, (box, _), w => .stop (.receive box i) w fun data w => .done (.ok (w, (⟨(0 : Fin 1), box, data, ()⟩ : Did T (P.world.queues[i].receiving i))))
  | _, .receiveBy i, (box, deadline, _), w => .stop (.receiveBy box i deadline.ms) w fun data w => .done (.ok (w, P.world.queues[i].came i box data))
  | _, .when_ f slots, e, w => waits f slots e w
  | _, .whenRead f slots kind _, (h, e), w => (ask (perform.watch w.epoll w.id h .readable)).bind fun
    | .ok _ => .stop (.whenRead ⟨f, slots, e⟩) w fun x w => .done (.ok (w, match x with | some d => f.did kind { h with known := true } d | none => f.ready kind { h with known := true }))
    | .error why => .done (.ok (w, f.failed kind h (.of why)))
  | _, .spawn p plain, e, w =>
    let entry := (P.body p).entry
    .stop (.spawn ⟨p, entry.target, entry.fits.run e, .alone p plain⟩) w fun _ w => .done (.ok (w, (⟨(0 : Fin 1), ()⟩ : Did T (P.world.sigs[p].spawning))))
  | _, .forget p _, (ticket, _), w => .stop (.forget ticket) w fun _ w => .done (.ok (w, (⟨(0 : Fin 1), ()⟩ : Did T (forgetting p))))

/-! ## The graph -/
abbrev Goal (p : Fin P.world.sigs.size) := Target (P.body p).ctxs.size P.world.sigs[p].outs.length
abbrev Has (p : Fin P.world.sigs.size) (t : Goal p) := Env T (there (P.body p).ctxs P.world.sigs[p].outs t)
abbrev Calls (P : Prog T) := (p : Fin P.world.sigs.size) → Env T P.world.sigs[p].needs → Around P → Run P P.world.sigs[p]
abbrev Goes (p : Fin P.world.sigs.size) := (t : Goal p) → Has p t → Around P → Run P P.world.sigs[p]

/-- Where one may go in one part, whichever part of a program it is. In the proofs for the nodes of a program all is about the part alone, as to look for it in the program takes longer the more parts there are. -/
abbrev Ways (P : Prog T) (ctxs : Array Ctx) (sig : Sig) := (t : Target ctxs.size sig.outs.length) → Env T (there ctxs sig.outs t) → Around P → Run P sig
/-- Where one goes from a node, by the outcome. -/
abbrev follow {home : String} {ctxs : Array Ctx} {sig : Sig} {Γ : Ctx} (block : Block P.world home ctxs sig.outs Γ) (go : Ways P ctxs sig) (env : Env T Γ) (x : Around P × Did T block.sig) : Run P sig :=
  let edge := block.next x.2.outcome
  go edge.target (edge.fits.run (x.2.env.renameJoin block.name (block.take.run env).2)) x.1
/-- One node, and then `go`. -/
def nodeOf (call : Calls P) {home : String} {ctxs : Array Ctx} {sig : Sig} {Γ : Ctx} (block : Block P.world home ctxs sig.outs Γ) (go : Ways P ctxs sig) (env : Env T Γ) (w : Around P) : Run P sig :=
  (does call block.op (block.take.run env).1 w).andThen fun x => follow block go env x
def node (call : Calls P) {p : Fin P.world.sigs.size} (go : Goes p) (i : Fin (P.body p).ctxs.size) (env : Has p (.node i)) (w : Around P) : Run P P.world.sigs[p] :=
  nodeOf call ((P.body p).block i) go env w
/-- From the beginning of a part. -/
def enter (go : (p : Fin P.world.sigs.size) → Goes p) : Calls P := fun p e w =>
  let entry := (P.body p).entry
  go p entry.target (entry.fits.run e) w
/-- A part as the graph says it, `n` nodes deep. -/
def graph : Nat → (p : Fin P.world.sigs.size) → Goes p
  | _, _, .exit e, env, w => .done (.ok (w, ⟨e, env⟩))
  | 0, _, .node _, _, w => .done (.error w)
  | n + 1, p, .node i, env, w => node (enter (graph n)) (graph n p) i env w

/-- One node after the other. `on` is what comes then. -/
def restOf (on : Around P → At P → Whole P) (w : Around P) : Shared P × Turn P (At P) → Whole P
  | (all, .go a) => on { w with all } a
  | (all, .wait u ready timeout) => .stop (.wait u) { w with all } fun b w => on w (if b then ready else timeout)
  | (all, .listen u key ready told timeout) => .stop (.listen u key) { w with all } fun how w => on w (match how with | .ready => ready | .late => timeout | .told => told)
  | (all, .tell key a) => .stop (.tell key) { w with all } fun _ w => on w a
  | (all, .count a) => .stop .count { w with all } fun n w => on w (a n)
  | (all, .serve listener most key c e) => .stop (.serve listener most key) { w with all } fun x w => on w (match x with | .inl x => c x | .inr x => e x)
  | (all, .apart job back here) => .stop (.apart job) { w with all } fun x w => on w (match x with | .inl d => back d | .inr () => here)
  | (all, .begin job a) => .stop (.begin job) { w with all } fun _ w => on w a
  | (all, .await id part back) => .stop (.await id part) { w with all } fun d w => on w (back d)
  | (all, .forget id a) => .stop (.forget id) { w with all } fun _ w => on w a
  | (all, .openBox q most back) => .stop (.openBox q most) { w with all } fun x w => on w (back x.1 x.2)
  | (all, .closeBox box a) => .stop (.closeBox box) { w with all } fun _ w => on w a
  | (all, .post to what a b c) => .stop (.post to what) { w with all } fun n w => on w (match n with | 0 => a | 1 => b | 2 => c)
  | (all, .receive box q got none _) => .stop (.receive box q) { w with all } fun x w => on w (got x)
  | (all, .receive box q got (some (until_, late)) _) => .stop (.receiveBy box q until_) { w with all } fun x w => on w (match x with | some x => got x | none => late)
  | (all, .when_ t got none _) => .stop (.when_ t) { w with all } fun d w => on w (got d)
  | (all, .when_ t got (some ready) _) => .stop (.whenRead t) { w with all } fun x w => on w (match x with | some d => got d | none => ready)
  | (all, .spawn new a) => .stop (.spawn new) { w with all } fun _ w => on w a
  | (all, .finish) => .stop .finish { w with all } fun x => x.elim
  | (all, .exit status) => .stop (.exit status) { w with all } fun x => x.elim
  | (all, .report r) => .done (.ok ({ w with all }, r))
/-- What really runs: `At.turn`, again and again, and when it stops it goes on where the event loop goes on. It ends when the task does. -/
def turns : Nat → Around P → At P → Whole P
  | 0, w, _ => .done (.error w)
  | n + 1, w, a => (ask (w.turn a)).bind (restOf (turns n) w)
abbrev rest (n : Nat) (w : Around P) := restOf (turns (P := P) n) w
/-- How it goes on when a part has ended. -/
def back (n : Nat) (w : Around P) {s : Sig} (stack : Stack P s) (d : Did T s) : Task (Ask P) (Around P) (Except (Around P) (Around P × Report P)) :=
  match stack.leave d with
  | .inl a => turns n w a
  | .inr (some r) => .done (.ok (w, r))
  | .inr none => .stop .finish w fun x => x.elim

theorem act_le {s : Sig} (a : Act s) (e : Env T s.needs) (w : Around P) : Le (act a e w) (act a e w) := .refl _
theorem does_le {call call' : Calls P} (h : ∀ p e w, Le (call p e w) (call' p e w)) {home : String} {s : Sig} (op : Op P.world home s) (e : Env T s.needs) (w : Around P) :
    Le (does call op e w) (does call' op e w) := by
  cases op with
  | call p => exact h p e w
  | apart p => exact .stop _ _ fun x w => by cases x with | inl => exact .refl _ | inr => exact h p e w
  | _ => exact .refl _
theorem node_le {call call' : Calls P} (h : ∀ p e w, Le (call p e w) (call' p e w)) {p : Fin P.world.sigs.size} {go go' : Goes p} (g : ∀ t e w, Le (go t e w) (go' t e w)) (i env w) :
    Le (node call go i env w) (node call' go' i env w) := (does_le h ..).andThen fun _ => g ..
theorem graph_exit (n : Nat) (p : Fin P.world.sigs.size) (e env) (w : Around P) : graph n p (.exit e) env w = .done (.ok (w, ⟨e, env⟩)) := by cases n <;> rfl
theorem graph_succ (n : Nat) : ∀ (p : Fin P.world.sigs.size) (t : Goal p) (env : Has p t) (w : Around P), Le (graph n p t env w) (graph (n + 1) p t env w) := by
  induction n with
  | zero => intro p t env w; cases t with | exit => exact .refl _ | node => exact .none _ _
  | succ n ih => intro p t env w; cases t with
    | exit => exact .refl _
    | node i => exact node_le (fun p e w => ih ..) (ih p) i env w
theorem graph_mono {n m : Nat} (h : n ≤ m) (p : Fin P.world.sigs.size) (t : Goal p) (env : Has p t) (w : Around P) : Le (graph n p t env w) (graph m p t env w) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (graph_succ ..)

theorem turns_succ (n : Nat) : ∀ (w : Around P) (a : At P), Le (turns n w a) (turns (n + 1) w a) := by
  induction n with
  | zero => exact fun _ _ => .none _ _
  | succ n ih =>
    intro w a
    refine Le.of_bind _ fun (all, turn) => ?_
    cases turn with
    | go => exact ih ..
    | report => exact .refl _
    | finish | exit => exact .stop _ _ fun x => x.elim
    | receive _ _ _ late => cases late <;> exact .stop _ _ fun _ _ => ih ..
    | when_ _ _ ready => cases ready <;> exact .stop _ _ fun _ _ => ih ..
    | _ => exact .stop _ _ fun _ _ => ih ..
theorem turns_mono {n m : Nat} (h : n ≤ m) (w : Around P) (a : At P) : Le (turns n w a) (turns m w a) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (turns_succ ..)
theorem back_mono {n m : Nat} (h : n ≤ m) (w : Around P) {s : Sig} (stack : Stack P s) (d : Did T s) : Le (back n w stack d) (back m w stack d) := by
  unfold back; split
  · exact turns_mono h ..
  · exact .refl _
  · exact .refl _

/-! ## The graph is what runs -/
theorem turns_eq (n : Nat) (w : Around P) (a : At P) : turns (n + 1) w a = (ask (w.turn a)).bind (rest n w) := rfl
def calls {W : World T} {home : String} {s : Sig} : Op W home s → Bool | .call _ | .apart .. => true | _ => false
/-- One node, if it does not call a part. -/
theorem node_turn (call : Calls P) (n : Nat) (w : Around P) {part : Fin P.world.sigs.size} {Γ : Ctx}
    (block : Block P.world (P.world.homes part) (P.body part).ctxs (P.world.sigs[part]'part.2).outs Γ) (left : Env T block.rest)
    (stack : Stack P (P.world.sigs[part]'part.2)) {s : Sig} (op : Op P.world (P.world.homes part) s) (e : Env T s.needs) (same : s = block.sig) (whole)
    (self : At P) (other : calls op = false) :
    (ask (At.turn.node w.epoll w.id w.busy w.all self block left stack op e same whole)).bind (rest n w) =
      (does call op e w).andThen fun x => turns n x.1 ((same ▸ x.2 : Did T block.sig).go block left stack) := by
  cases op with
  | act a =>
    simp only [At.turn.node, does, act, ask_bind, bind_assoc, andThen]
    refine congrArg _ (funext fun step => ?_)
    cases step with
    | did => rfl
    | finish => exact congrArg (Task.stop _ w) (funext fun x => x.elim)
    | exit => exact congrArg (Task.stop _ w) (funext fun x => x.elim)
    | _ => refine congrArg (Task.stop _ w) (funext fun b => funext fun w => ?_); cases b <;> rfl
  | call p | apart p => cases other
  | fn f slots => simp only [At.turn.node, does, owns, ask_bind, bind_assoc, andThen]; rfl
  | post i =>
    obtain ⟨to, data, _⟩ := e
    by_cases h : to.queue = i
    · simp only [At.turn.node, does, h, ite_true, andThen]
      exact congrArg (Task.stop _ w) (funext fun n => funext fun w => by obtain ⟨_ | _ | _ | n, l⟩ := n <;> first | rfl | omega)
    · simp only [At.turn.node, does, h, ite_false, andThen]; rfl
  | receiveBy i => exact congrArg (Task.stop _ w) (funext fun x => funext fun w => by cases x <;> rfl)
  | whenRead f slots kind =>
    obtain ⟨h, e⟩ := e
    simp only [At.turn.node, does, ask_bind, bind_assoc, andThen]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | error => rfl
    | ok => exact congrArg (Task.stop _ w) (funext fun x => funext fun w => by cases x <;> rfl)
  | _ => rfl

/-- How many nodes a part may take that is `n` deep. -/
def cost : Nat → Nat | 0 => 1 | n + 1 => cost n + cost n + 1

/-- **For every program: what `graph` does, the task really does**, with whoever has called the part. -/
theorem graph_turns (n : Nat) : ∀ (m : Nat) (p : Fin P.world.sigs.size) (t : Goal p) (env : Has p t) (w : Around P) (stack : Stack P P.world.sigs[p]),
    Le ((graph n p t env w).andThen fun x => back m x.1 stack x.2) (turns (cost n + m) w ⟨p, t, env, stack⟩) := by
  have exit (n m : Nat) (p : Fin P.world.sigs.size) (e) (env : Has p (.exit e)) (w : Around P) (stack : Stack P P.world.sigs[p]) (h : m < n) :
      Le ((graph 0 p (.exit e) env w).andThen fun x => back m x.1 stack x.2) (turns n w ⟨p, .exit e, env, stack⟩) := by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine (back_mono (Nat.le_of_lt_succ h) w stack ⟨e, env⟩).trans ?_
    rw [turns_eq]
    show Le (back n w stack ⟨e, env⟩) (rest n w (w.all, match stack.leave ⟨e, env⟩ with | .inl a => .go a | .inr (some r) => .report r | .inr none => .finish))
    unfold back; rcases stack.leave ⟨e, env⟩ with _ | _ | _ <;> exact .refl _
  induction n with
  | zero => intro m p t env w stack; cases t with
    | exit e => exact exit _ _ p e env w stack (by simp only [cost]; omega)
    | node => exact .none _ _
  | succ n ih => intro m p t env w stack; cases t with
    | exit e => rw [graph_exit, ← graph_exit 0]; exact exit _ _ p e env w stack (by simp only [cost]; omega)
    | node i =>
      rw [show cost (n + 1) + m = (cost n + (cost n + m)) + 1 by simp only [cost]; omega, turns_eq]
      show Le ((node (enter (graph n)) (graph n p) i env w).andThen _)
        ((ask (At.turn.node w.epoll w.id w.busy w.all ⟨p, .node i, env, stack⟩ ((P.body p).block i) (((P.body p).block i).take.run env).2 stack ((P.body p).block i).op (((P.body p).block i).take.run env).1 rfl ((P.body p).block i).whole)).bind _)
      unfold node nodeOf follow
      generalize (⟨p, .node i, env, stack⟩ : At P) = self
      generalize (P.body p).block i = block
      rw [andThen_assoc]
      have key : ∀ {s : Sig} (op : Op P.world (P.world.homes p) s) (e : Env T s.needs) (same : s = block.sig) (whole),
          Le ((does (enter (graph n)) op e w).andThen fun x =>
              (graph n p (block.next (same ▸ x.2 : Did T block.sig).outcome).target ((block.next (same ▸ x.2 : Did T block.sig).outcome).fits.run ((same ▸ x.2 : Did T block.sig).env.renameJoin block.name (block.take.run env).2)) x.1).andThen fun x => back m x.1 stack x.2)
            ((ask (At.turn.node w.epoll w.id w.busy w.all self block (block.take.run env).2 stack op e same whole)).bind (rest (cost n + (cost n + m)) w)) := by
        intro s op e same whole
        cases h : calls op
        · rw [node_turn (enter (graph n)) _ w block _ stack op e same whole self h]
          exact Le.andThen (.refl _) fun x => (ih m ..).trans (turns_mono (by omega) ..)
        · cases op with
          | call p' =>
            refine Le.trans (Le.andThen (.refl _) fun x => ih m ..) ?_
            exact ih (cost n + m) p' (P.body p').entry.target ((P.body p').entry.fits.run e) w (.push p block (block.take.run env).2 same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack)
          | apart p' goes ends =>
            refine .stop _ _ fun x w => ?_
            cases x with
            | inl d => exact (ih m ..).trans (turns_mono (by omega) ..)
            | inr =>
              refine Le.trans (Le.andThen (.refl _) fun x => ih m ..) ?_
              exact ih (cost n + m) p' (P.body p').entry.target ((P.body p').entry.fits.run e) w (.push p block (block.take.run env).2 same (fun h => whole (Bool.or_eq_true_iff.2 (.inl h))) stack)
          | _ => cases h
      exact key block.op _ rfl _

/-- **And the other way round**: whatever the task really does, `graph` says. -/
theorem turns_graph (n : Nat) : ∀ (p : Fin P.world.sigs.size) (t : Goal p) (env : Has p t) (w : Around P) (stack : Stack P P.world.sigs[p]),
    Le (turns n w ⟨p, t, env, stack⟩) ((graph n p t env w).andThen fun x => back n x.1 stack x.2) := by
  induction n with
  | zero => exact fun _ _ _ _ _ => .none _ _
  | succ n ih => intro p t env w stack; cases t with
    | exit e =>
      refine Le.trans ?_ (back_mono (Nat.le_succ n) w stack ⟨e, env⟩)
      rw [turns_eq]
      show Le (rest n w (w.all, match stack.leave ⟨e, env⟩ with | .inl a => .go a | .inr (some r) => .report r | .inr none => .finish)) (back n w stack ⟨e, env⟩)
      unfold back; rcases stack.leave ⟨e, env⟩ with _ | _ | _ <;> exact .refl _
    | node i =>
      rw [turns_eq]
      show Le ((ask (At.turn.node w.epoll w.id w.busy w.all ⟨p, .node i, env, stack⟩ ((P.body p).block i) (((P.body p).block i).take.run env).2 stack ((P.body p).block i).op (((P.body p).block i).take.run env).1 rfl ((P.body p).block i).whole)).bind _)
        ((node (enter (graph n)) (graph n p) i env w).andThen _)
      unfold node nodeOf follow
      generalize (⟨p, .node i, env, stack⟩ : At P) = self
      generalize (P.body p).block i = block
      rw [andThen_assoc]
      have key : ∀ {s : Sig} (op : Op P.world (P.world.homes p) s) (e : Env T s.needs) (same : s = block.sig) (whole),
          Le ((ask (At.turn.node w.epoll w.id w.busy w.all self block (block.take.run env).2 stack op e same whole)).bind (rest n w))
            ((does (enter (graph n)) op e w).andThen fun x =>
              (graph n p (block.next (same ▸ x.2 : Did T block.sig).outcome).target ((block.next (same ▸ x.2 : Did T block.sig).outcome).fits.run ((same ▸ x.2 : Did T block.sig).env.renameJoin block.name (block.take.run env).2)) x.1).andThen fun x => back (n + 1) x.1 stack x.2) := by
        intro s op e same whole
        have go (x : Around P × Did T block.sig) := (ih p _ ((block.next x.2.outcome).fits.run (x.2.env.renameJoin block.name (block.take.run env).2)) x.1 stack).trans
          (Le.andThen (.refl _) fun x => back_mono (Nat.le_succ n) x.1 stack x.2)
        cases h : calls op
        · rw [node_turn (enter (graph n)) _ w block _ stack op e same whole self h]
          exact Le.andThen (.refl _) fun x => go (x.1, same ▸ x.2)
        · cases op with
          | call p' =>
            refine Le.trans (ih p' _ _ w (.push p block _ same _ stack)) ?_
            exact Le.andThen (.refl _) fun x => go (x.1, same ▸ x.2)
          | apart p' goes ends =>
            refine .stop _ _ fun x w => ?_
            cases x with
            | inl d => exact go (w, same ▸ d)
            | inr =>
              refine Le.trans (ih p' _ _ w (.push p block _ same _ stack)) ?_
              exact Le.andThen (.refl _) fun x => go (x.1, same ▸ x.2)
          | _ => cases h
      exact key block.op _ rfl _

/-! ## Functions that were made for a program -/
/-- What a function does for one part is what the graph does. The number says how far both may go. -/
def Same (p : Fin P.world.sigs.size) (f : Nat → Env T P.world.sigs[p].needs → Around P → Run P P.world.sigs[p]) : Prop :=
  (∀ n e w, Le (enter (graph n) p e w) (f n e w)) ∧ ∀ n, ∃ m, ∀ e w, Le (f n e w) (enter (graph m) p e w)

/-- One for each node. -/
abbrev Nodes (p : Fin P.world.sigs.size) := (i : Fin (P.body p).ctxs.size) → Nat → Has p (.node i) → Around P → Run P P.world.sigs[p]
abbrev goOf {ctxs : Array Ctx} {sig : Sig} (fs : (i : Fin ctxs.size) → Nat → Env T (there ctxs sig.outs (.node i)) → Around P → Run P sig) (j : Nat) : Ways P ctxs sig
  | .exit e, env, w => .done (.ok (w, ⟨e, env⟩))
  | .node i, env, w => fs i j env w

/-- Every circle in the part goes through a `head`: else `rank` falls from node to node. -/
def falls (p : Fin P.world.sigs.size) (head : Nat → Bool) (rank : Nat → Nat) : Bool :=
  (List.finRange (P.body p).ctxs.size).all fun i => (List.finRange ((P.body p).block i).sig.outs.length).all fun o =>
    match (((P.body p).block i).next o).target with
    | .exit _ => true
    | .node t => head t || decide (rank t < rank i)

theorem node_le' {call call' : Calls P} (h : ∀ p e w, Le (call p e w) (call' p e w)) {p : Fin P.world.sigs.size} {go go' : Goes p} (i)
    (g : ∀ o e w, Le (go (((P.body p).block i).next o).target e w) (go' (((P.body p).block i).next o).target e w)) (env w) :
    Le (node call go i env w) (node call' go' i env w) := (does_le h ..).andThen fun x => g x.2.outcome _ _

theorem most {n : Nat} {Q : Fin n → Nat → Prop} (up : ∀ i a b, a ≤ b → Q i a → Q i b) (h : ∀ i, ∃ m, Q i m) : ∃ m, ∀ i, Q i m := by
  induction n with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (Q := fun i => Q i.succ) (fun i => up i.succ) fun i => h i.succ
    obtain ⟨b, hb⟩ := h 0
    refine ⟨max a b, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact up _ _ _ (Nat.le_max_right ..) hb
    | succ i => exact up _ _ _ (Nat.le_max_left ..) (ha i)

/-- **What there is to prove for a part that was made into functions**: for each node one line, `step`, about this node alone. -/
theorem same_of {p : Fin P.world.sigs.size} (C : Nat → Calls P) (calls : ∀ p', Same p' fun n => C n p') (fs : Nat → Nodes p) (head : Nat → Bool) (rank : Nat → Nat)
    (zero : ∀ c (i : Fin (P.body p).ctxs.size), head i = true → ∀ env w, fs c i 0 env w = .done (.error w))
    (step : ∀ c i j env w, fs c i (j + (head i).toNat) env w = node (C c) (goOf (fs c) j) i env w)
    (fall : falls p head rank = true) :
    Same p fun n e w => goOf (fs n) n (P.body p).entry.target ((P.body p).entry.fits.run e) w := by
  constructor
  · intro n e w
    have up (c k : Nat) : k ≤ c → ∀ j, k ≤ j → ∀ t env w, Le (graph k p t env w) (goOf (fs c) j t env w) := by
      induction k with
      | zero => intro _ j _ t env w; cases t with | exit => exact .refl _ | node => exact .none _ _
      | succ k ih => intro kc j kj t env w; cases t with
        | exit => exact .refl _
        | node i =>
          obtain ⟨j', rfl, h⟩ : ∃ j', j = j' + (head i).toNat ∧ k ≤ j' := by
            cases head i
            · exact ⟨j, rfl, by omega⟩
            · exact ⟨j - 1, by simp only [Bool.toNat_true]; omega, by omega⟩
          show Le _ (fs c i _ env w)
          rw [step]
          exact node_le (fun p' e w => (graph_mono (by omega) ..).trans ((calls p').1 c e w)) (fun t e w => ih (by omega) j' h t e w) i env w
    exact up n n (Nat.le_refl _) n (Nat.le_refl _) ..
  · intro c
    obtain ⟨mc, hc⟩ := most (Q := fun p' m => ∀ e w, Le (C c p' e w) (enter (graph m) p' e w)) (fun _ _ _ h q e w => (q e w).trans (graph_mono h ..)) fun p' => (calls p').2 c
    have one (i j) (h : ∀ o, ∃ m, ∀ e w, Le (goOf (fs c) j (((P.body p).block i).next o).target e w) (graph m p (((P.body p).block i).next o).target e w)) :
        ∃ m, ∀ e w, Le (fs c i (j + (head i).toNat) e w) (graph m p (.node i) e w) := by
      obtain ⟨m, hm⟩ := most (fun _ _ _ h q e w => (q e w).trans (graph_mono h ..)) h
      refine ⟨max mc m + 1, fun e w => ?_⟩
      rw [step]
      exact node_le' (fun p' e w => (hc p' e w).trans (graph_mono (Nat.le_max_left ..) ..)) i (fun o e w => (hm o e w).trans (graph_mono (Nat.le_max_right ..) ..)) e w
    have fall' (i : Fin (P.body p).ctxs.size) (o) : match (((P.body p).block i).next o).target with | .exit _ => True | .node t => head t = true ∨ rank t < rank i := by
      have := List.all_eq_true.1 (List.all_eq_true.1 fall i (List.mem_finRange i)) o (List.mem_finRange o)
      revert this; generalize (((P.body p).block i).next o).target = t
      cases t <;> simp
    have down (j : Nat) : ∀ t, ∃ m, ∀ e w, Le (goOf (fs c) j t e w) (graph m p t e w) := by
      have rest (j : Nat) (heads : ∀ i : Fin (P.body p).ctxs.size, head i = true → ∃ m, ∀ e w, Le (fs c i j e w) (graph m p (.node i) e w)) : ∀ t, ∃ m, ∀ e w, Le (goOf (fs c) j t e w) (graph m p t e w) := by
        have low (r : Nat) : ∀ i : Fin (P.body p).ctxs.size, rank i = r → ∃ m, ∀ e w, Le (fs c i j e w) (graph m p (.node i) e w) := by
          induction r using Nat.strongRecOn with
          | ind r ih =>
            intro i hr
            cases hi : head i with
            | true => exact heads i hi
            | false =>
              have := one i j fun o => by
                have f := fall' i o
                revert f; generalize (((P.body p).block i).next o).target = t
                cases t with
                | exit => exact fun _ => ⟨0, fun _ _ => .refl _⟩
                | node t => exact fun f => f.elim (heads t) fun f => ih _ (hr ▸ f) t rfl
              rwa [hi] at this
        intro t; cases t with
        | exit => exact ⟨0, fun _ _ => .refl _⟩
        | node i => exact low _ i rfl
      induction j with
      | zero => exact rest 0 fun i hi => ⟨0, fun e w => by rw [zero c i hi]; exact .none _ _⟩
      | succ j ih => exact rest (j + 1) fun i hi => by have := one i j fun o => ih _; rwa [hi] at this
    obtain ⟨m, hm⟩ := down c (P.body p).entry.target
    exact ⟨m, fun e w => hm ..⟩

/-- For parts that nobody made into functions, the graph. -/
def base : Nat → Calls P := fun n => enter (graph n)
theorem base_same (p : Fin P.world.sigs.size) : Same p fun n => base n p := ⟨fun _ _ _ => .refl _, fun n => ⟨n, fun _ _ => .refl _⟩⟩
def also (C : Nat → Calls P) (p : Fin P.world.sigs.size) (f : Nat → Env T P.world.sigs[p].needs → Around P → Run P P.world.sigs[p]) : Nat → Calls P :=
  fun n p' => if h : p' = p then h ▸ f n else C n p'
theorem also_same {C : Nat → Calls P} (h : ∀ p', Same p' fun n => C n p') {p : Fin P.world.sigs.size} {f} (hf : Same p f) : ∀ p', Same p' fun n => also C p f n p' := by
  intro p'; unfold also
  by_cases e : p' = p
  · subst e; simpa using hf
  · simpa [e] using h p'

theorem ne_of {x y : String} (h : (x == y) = false) : x ≠ y := by simpa using h
theorem no {b : Bool} {q : Prop} (h : b = false) (h' : b = true) : q := by simp [h] at h'
theorem right_of {n : Nat} {β : Fin n → Type u} {all : Array (Sigma β)} (h : all.toList.map (fun x => (x.1 : Nat)) = List.range all.toList.length) :
    ∀ i (h : i < all.size), ((all[i]'h).1 : Nat) = i := by
  intro i hi
  have := congrArg (·[i]?) h
  simpa [hi] using this
/-- A block of its edges, which say nothing of `take`. In `Way` the type of each edge does, and Lean would look at that again for each. -/
def blockOf {W : World T} {home : String} {ctxs : Array Ctx} {outs : List (String × Ctx)} {Γ : Ctx} {s : Sig} {rest : Ctx} (op : Op W home s) (take : Take Γ s.needs rest) (name : String → String)
    (next : List (Sigma fun i : Fin s.outs.length => Edge ctxs outs ((s.outs.get i).2.rename name ++ rest))) (right : next.map (fun x => (x.1 : Nat)) = List.range s.outs.length)
    (closed : (s.outs.isEmpty || op.forks) = true → rest.noRes = true) (whole : op.wholeTask = true → outs.isEmpty = true) : Block W home ctxs outs Γ :=
  have len : next.length = s.outs.length := by simpa using congrArg List.length right
  { op, take, name, closed, whole, needs := take.needsPlan, left := take.leftPlan
    next := ⟨⟨next.map fun x => ⟨x.1, Edge.way _ _ _ x.2⟩⟩, by simpa using len, right_of (by simpa [Function.comp_def, len] using right)⟩ }
/-- As `Table`, for functions. -/
structure Tab {n : Nat} (β : Fin n → Type 1) where
  all : Array (Sigma β)
  size : all.size = n
  right : ∀ i (h : i < all.size), ((all[i]'h).1 : Nat) = i
abbrev Tab.get {n : Nat} {β : Fin n → Type 1} (t : Tab β) (i : Fin n) : β i :=
  have h : (i : Nat) < t.all.size := Nat.lt_of_lt_of_eq i.2 t.size.symm
  have e : (t.all[(i : Nat)]).1 = i := Fin.ext (t.right i h)
  e ▸ (t.all[(i : Nat)]).2

/-- Goes on by the outcome. -/
@[inline] def on0 {α : Type 1} {needs : Ctx} (d : Did T ⟨needs, []⟩) : α := d.outcome.elim0
@[inline] def on1 {α : Type 1} {needs : Ctx} {a} (d : Did T ⟨needs, [a]⟩) (f : Env T a.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f e
@[inline] def on2 {α : Type 1} {needs : Ctx} {a0 a1} (d : Did T ⟨needs, [a0, a1]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e
@[inline] def on3 {α : Type 1} {needs : Ctx} {a0 a1 a2} (d : Did T ⟨needs, [a0, a1, a2]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e
@[inline] def on4 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3} (d : Did T ⟨needs, [a0, a1, a2, a3]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e
@[inline] def on5 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4} (d : Did T ⟨needs, [a0, a1, a2, a3, a4]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e
@[inline] def on6 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e | ⟨⟨5, _⟩, e⟩ => f5 e
@[inline] def on7 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e | ⟨⟨5, _⟩, e⟩ => f5 e | ⟨⟨6, _⟩, e⟩ => f6 e
theorem on0_eq {α : Type 1} {needs : Ctx} (d : Did T ⟨needs, []⟩) {g : α} : on0 d = g := d.outcome.elim0
theorem on1_eq {α : Type 1} {needs : Ctx} {a0} (d : Did T ⟨needs, [a0]⟩) {f0 : Env T a0.2 → α} {g : Did T ⟨needs, [a0]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on1 d f0 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e
theorem on2_eq {α : Type 1} {needs : Ctx} {a0 a1} (d : Did T ⟨needs, [a0, a1]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {g : Did T ⟨needs, [a0, a1]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on2 d f0 f1 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e
theorem on3_eq {α : Type 1} {needs : Ctx} {a0 a1 a2} (d : Did T ⟨needs, [a0, a1, a2]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {g : Did T ⟨needs, [a0, a1, a2]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on3 d f0 f1 f2 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e
theorem on4_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3} (d : Did T ⟨needs, [a0, a1, a2, a3]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on4 d f0 f1 f2 f3 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e
theorem on5_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4} (d : Did T ⟨needs, [a0, a1, a2, a3, a4]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on5 d f0 f1 f2 f3 f4 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e
theorem on6_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on6 d f0 f1 f2 f3 f4 f5 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e
theorem on7_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on7 d f0 f1 f2 f3 f4 f5 f6 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e
@[inline] def on8 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e | ⟨⟨5, _⟩, e⟩ => f5 e | ⟨⟨6, _⟩, e⟩ => f6 e | ⟨⟨7, _⟩, e⟩ => f7 e
@[inline] def on9 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e | ⟨⟨5, _⟩, e⟩ => f5 e | ⟨⟨6, _⟩, e⟩ => f6 e | ⟨⟨7, _⟩, e⟩ => f7 e | ⟨⟨8, _⟩, e⟩ => f8 e
@[inline] def on10 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e | ⟨⟨5, _⟩, e⟩ => f5 e | ⟨⟨6, _⟩, e⟩ => f6 e | ⟨⟨7, _⟩, e⟩ => f7 e | ⟨⟨8, _⟩, e⟩ => f8 e | ⟨⟨9, _⟩, e⟩ => f9 e
@[inline] def on11 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e | ⟨⟨5, _⟩, e⟩ => f5 e | ⟨⟨6, _⟩, e⟩ => f6 e | ⟨⟨7, _⟩, e⟩ => f7 e | ⟨⟨8, _⟩, e⟩ => f8 e | ⟨⟨9, _⟩, e⟩ => f9 e | ⟨⟨10, _⟩, e⟩ => f10 e
@[inline] def on12 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f0 e | ⟨⟨1, _⟩, e⟩ => f1 e | ⟨⟨2, _⟩, e⟩ => f2 e | ⟨⟨3, _⟩, e⟩ => f3 e | ⟨⟨4, _⟩, e⟩ => f4 e | ⟨⟨5, _⟩, e⟩ => f5 e | ⟨⟨6, _⟩, e⟩ => f6 e | ⟨⟨7, _⟩, e⟩ => f7 e | ⟨⟨8, _⟩, e⟩ => f8 e | ⟨⟨9, _⟩, e⟩ => f9 e | ⟨⟨10, _⟩, e⟩ => f10 e | ⟨⟨11, _⟩, e⟩ => f11 e
theorem on8_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on8 d f0 f1 f2 f3 f4 f5 f6 f7 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e
theorem on9_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on9 d f0 f1 f2 f3 f4 f5 f6 f7 f8 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e
theorem on10_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on10 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e | ⟨⟨9, _⟩, e⟩ => h9 e
theorem on11_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on11 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e | ⟨⟨9, _⟩, e⟩ => h9 e | ⟨⟨10, _⟩, e⟩ => h10 e
theorem on12_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on12 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 = g d := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e | ⟨⟨9, _⟩, e⟩ => h9 e | ⟨⟨10, _⟩, e⟩ => h10 e | ⟨⟨11, _⟩, e⟩ => h11 e
theorem on0_map {α β : Type 1} {needs : Ctx} (F : α → β) (d : Did T ⟨needs, []⟩) : F (on0 d) = on0 d := d.outcome.elim0
theorem on1_map {α β : Type 1} {needs : Ctx} {a0} (F : α → β) (d : Did T ⟨needs, [a0]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) : F (on1 d f0) = on1 d g0 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e
theorem on2_map {α β : Type 1} {needs : Ctx} {a0 a1} (F : α → β) (d : Did T ⟨needs, [a0, a1]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) : F (on2 d f0 f1) = on2 d g0 g1 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e
theorem on3_map {α β : Type 1} {needs : Ctx} {a0 a1 a2} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) : F (on3 d f0 f1 f2) = on3 d g0 g1 g2 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e
theorem on4_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) : F (on4 d f0 f1 f2 f3) = on4 d g0 g1 g2 g3 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e
theorem on5_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) : F (on5 d f0 f1 f2 f3 f4) = on5 d g0 g1 g2 g3 g4 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e
theorem on6_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) : F (on6 d f0 f1 f2 f3 f4 f5) = on6 d g0 g1 g2 g3 g4 g5 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e
theorem on7_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) : F (on7 d f0 f1 f2 f3 f4 f5 f6) = on7 d g0 g1 g2 g3 g4 g5 g6 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e
theorem on8_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) : F (on8 d f0 f1 f2 f3 f4 f5 f6 f7) = on8 d g0 g1 g2 g3 g4 g5 g6 g7 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e
theorem on9_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) : F (on9 d f0 f1 f2 f3 f4 f5 f6 f7 f8) = on9 d g0 g1 g2 g3 g4 g5 g6 g7 g8 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e
theorem on10_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) : F (on10 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9) = on10 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e | ⟨⟨9, _⟩, e⟩ => h9 e
theorem on11_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) : F (on11 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10) = on11 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e | ⟨⟨9, _⟩, e⟩ => h9 e | ⟨⟨10, _⟩, e⟩ => h10 e
theorem on12_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) : F (on12 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11) = on12 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 := match d with | ⟨⟨0, _⟩, e⟩ => h0 e | ⟨⟨1, _⟩, e⟩ => h1 e | ⟨⟨2, _⟩, e⟩ => h2 e | ⟨⟨3, _⟩, e⟩ => h3 e | ⟨⟨4, _⟩, e⟩ => h4 e | ⟨⟨5, _⟩, e⟩ => h5 e | ⟨⟨6, _⟩, e⟩ => h6 e | ⟨⟨7, _⟩, e⟩ => h7 e | ⟨⟨8, _⟩, e⟩ => h8 e | ⟨⟨9, _⟩, e⟩ => h9 e | ⟨⟨10, _⟩, e⟩ => h10 e | ⟨⟨11, _⟩, e⟩ => h11 e
/-- The first outcome, or one of the others. For what has many. -/
@[inline] def onFirst {α : Type 1} {needs : Ctx} {a : String × Ctx} {l : List (String × Ctx)} (d : Did T ⟨needs, a :: l⟩) (f : Env T a.2 → α) (r : Did T ⟨needs, l⟩ → α) : α := match d with | ⟨⟨0, _⟩, e⟩ => f e | ⟨⟨k + 1, h⟩, e⟩ => r ⟨⟨k, Nat.lt_of_succ_lt_succ h⟩, e⟩
def onUp {needs : Ctx} {a : String × Ctx} {l : List (String × Ctx)} (d : Did T ⟨needs, l⟩) : Did T ⟨needs, a :: l⟩ := ⟨⟨d.outcome.1 + 1, Nat.succ_lt_succ d.outcome.2⟩, d.env⟩
theorem onFirst_eq {α : Type 1} {needs : Ctx} {a : String × Ctx} {l : List (String × Ctx)} (d : Did T ⟨needs, a :: l⟩) {f : Env T a.2 → α} {r : Did T ⟨needs, l⟩ → α} {g : Did T ⟨needs, a :: l⟩ → α} (h : ∀ e, f e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h' : ∀ d, r d = g (onUp d)) : onFirst d f r = g d := match d with | ⟨⟨0, _⟩, e⟩ => h e | ⟨⟨k + 1, _⟩, e⟩ => h' ⟨⟨k, _⟩, e⟩
theorem onFirst_map {α β : Type 1} {needs : Ctx} {a : String × Ctx} {l : List (String × Ctx)} (F : α → β) (d : Did T ⟨needs, a :: l⟩) {f : Env T a.2 → α} {f' : Env T a.2 → β} {r : Did T ⟨needs, l⟩ → α} {r' : Did T ⟨needs, l⟩ → β} (h : ∀ e, F (f e) = f' e) (h' : ∀ d, F (r d) = r' d) : F (onFirst d f r) = onFirst d f' r' := match d with | ⟨⟨0, _⟩, e⟩ => h e | ⟨⟨k + 1, _⟩, e⟩ => h' ⟨⟨k, _⟩, e⟩
@[inline] def on13 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) : α := onFirst d f0 fun d => on12 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
theorem on13_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on13 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 = g d := onFirst_eq d h0 fun d => on12_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
theorem on13_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) : F (on13 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12) = on13 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 := onFirst_map F d h0 fun d => on12_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
@[inline] def on14 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) : α := onFirst d f0 fun d => on13 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
theorem on14_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on14 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 = g d := onFirst_eq d h0 fun d => on13_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
theorem on14_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) : F (on14 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13) = on14 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 := onFirst_map F d h0 fun d => on13_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
@[inline] def on15 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) : α := onFirst d f0 fun d => on14 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
theorem on15_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on15 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 = g d := onFirst_eq d h0 fun d => on14_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
theorem on15_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) : F (on15 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14) = on15 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 := onFirst_map F d h0 fun d => on14_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
@[inline] def on16 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) : α := onFirst d f0 fun d => on15 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
theorem on16_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on16 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 = g d := onFirst_eq d h0 fun d => on15_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
theorem on16_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) : F (on16 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15) = on16 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 := onFirst_map F d h0 fun d => on15_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
@[inline] def on17 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) : α := onFirst d f0 fun d => on16 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
theorem on17_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on17 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 = g d := onFirst_eq d h0 fun d => on16_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
theorem on17_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) : F (on17 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16) = on17 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 := onFirst_map F d h0 fun d => on16_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
@[inline] def on18 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) (f17 : Env T a17.2 → α) : α := onFirst d f0 fun d => on17 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
theorem on18_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {f17 : Env T a17.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h17 : ∀ e, f17 e = g ⟨⟨17, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on18 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 = g d := onFirst_eq d h0 fun d => on17_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
theorem on18_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} {f17 : Env T a17.2 → α} {g17 : Env T a17.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) (h17 : ∀ e, F (f17 e) = g17 e) : F (on18 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17) = on18 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 := onFirst_map F d h0 fun d => on17_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
@[inline] def on19 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) (f17 : Env T a17.2 → α) (f18 : Env T a18.2 → α) : α := onFirst d f0 fun d => on18 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
theorem on19_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {f17 : Env T a17.2 → α} {f18 : Env T a18.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h17 : ∀ e, f17 e = g ⟨⟨17, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h18 : ∀ e, f18 e = g ⟨⟨18, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on19 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 = g d := onFirst_eq d h0 fun d => on18_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
theorem on19_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} {f17 : Env T a17.2 → α} {g17 : Env T a17.2 → β} {f18 : Env T a18.2 → α} {g18 : Env T a18.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) (h17 : ∀ e, F (f17 e) = g17 e) (h18 : ∀ e, F (f18 e) = g18 e) : F (on19 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18) = on19 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 := onFirst_map F d h0 fun d => on18_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
@[inline] def on20 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) (f17 : Env T a17.2 → α) (f18 : Env T a18.2 → α) (f19 : Env T a19.2 → α) : α := onFirst d f0 fun d => on19 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
theorem on20_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {f17 : Env T a17.2 → α} {f18 : Env T a18.2 → α} {f19 : Env T a19.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h17 : ∀ e, f17 e = g ⟨⟨17, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h18 : ∀ e, f18 e = g ⟨⟨18, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h19 : ∀ e, f19 e = g ⟨⟨19, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on20 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 = g d := onFirst_eq d h0 fun d => on19_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
theorem on20_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} {f17 : Env T a17.2 → α} {g17 : Env T a17.2 → β} {f18 : Env T a18.2 → α} {g18 : Env T a18.2 → β} {f19 : Env T a19.2 → α} {g19 : Env T a19.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) (h17 : ∀ e, F (f17 e) = g17 e) (h18 : ∀ e, F (f18 e) = g18 e) (h19 : ∀ e, F (f19 e) = g19 e) : F (on20 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19) = on20 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 := onFirst_map F d h0 fun d => on19_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
@[inline] def on21 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) (f17 : Env T a17.2 → α) (f18 : Env T a18.2 → α) (f19 : Env T a19.2 → α) (f20 : Env T a20.2 → α) : α := onFirst d f0 fun d => on20 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
theorem on21_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {f17 : Env T a17.2 → α} {f18 : Env T a18.2 → α} {f19 : Env T a19.2 → α} {f20 : Env T a20.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h17 : ∀ e, f17 e = g ⟨⟨17, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h18 : ∀ e, f18 e = g ⟨⟨18, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h19 : ∀ e, f19 e = g ⟨⟨19, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h20 : ∀ e, f20 e = g ⟨⟨20, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on21 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 = g d := onFirst_eq d h0 fun d => on20_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
theorem on21_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} {f17 : Env T a17.2 → α} {g17 : Env T a17.2 → β} {f18 : Env T a18.2 → α} {g18 : Env T a18.2 → β} {f19 : Env T a19.2 → α} {g19 : Env T a19.2 → β} {f20 : Env T a20.2 → α} {g20 : Env T a20.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) (h17 : ∀ e, F (f17 e) = g17 e) (h18 : ∀ e, F (f18 e) = g18 e) (h19 : ∀ e, F (f19 e) = g19 e) (h20 : ∀ e, F (f20 e) = g20 e) : F (on21 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20) = on21 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 := onFirst_map F d h0 fun d => on20_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
@[inline] def on22 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) (f17 : Env T a17.2 → α) (f18 : Env T a18.2 → α) (f19 : Env T a19.2 → α) (f20 : Env T a20.2 → α) (f21 : Env T a21.2 → α) : α := onFirst d f0 fun d => on21 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
theorem on22_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {f17 : Env T a17.2 → α} {f18 : Env T a18.2 → α} {f19 : Env T a19.2 → α} {f20 : Env T a20.2 → α} {f21 : Env T a21.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h17 : ∀ e, f17 e = g ⟨⟨17, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h18 : ∀ e, f18 e = g ⟨⟨18, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h19 : ∀ e, f19 e = g ⟨⟨19, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h20 : ∀ e, f20 e = g ⟨⟨20, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h21 : ∀ e, f21 e = g ⟨⟨21, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on22 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 = g d := onFirst_eq d h0 fun d => on21_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
theorem on22_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} {f17 : Env T a17.2 → α} {g17 : Env T a17.2 → β} {f18 : Env T a18.2 → α} {g18 : Env T a18.2 → β} {f19 : Env T a19.2 → α} {g19 : Env T a19.2 → β} {f20 : Env T a20.2 → α} {g20 : Env T a20.2 → β} {f21 : Env T a21.2 → α} {g21 : Env T a21.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) (h17 : ∀ e, F (f17 e) = g17 e) (h18 : ∀ e, F (f18 e) = g18 e) (h19 : ∀ e, F (f19 e) = g19 e) (h20 : ∀ e, F (f20 e) = g20 e) (h21 : ∀ e, F (f21 e) = g21 e) : F (on22 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21) = on22 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 := onFirst_map F d h0 fun d => on21_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
@[inline] def on23 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) (f17 : Env T a17.2 → α) (f18 : Env T a18.2 → α) (f19 : Env T a19.2 → α) (f20 : Env T a20.2 → α) (f21 : Env T a21.2 → α) (f22 : Env T a22.2 → α) : α := onFirst d f0 fun d => on22 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
theorem on23_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {f17 : Env T a17.2 → α} {f18 : Env T a18.2 → α} {f19 : Env T a19.2 → α} {f20 : Env T a20.2 → α} {f21 : Env T a21.2 → α} {f22 : Env T a22.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h17 : ∀ e, f17 e = g ⟨⟨17, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h18 : ∀ e, f18 e = g ⟨⟨18, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h19 : ∀ e, f19 e = g ⟨⟨19, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h20 : ∀ e, f20 e = g ⟨⟨20, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h21 : ∀ e, f21 e = g ⟨⟨21, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h22 : ∀ e, f22 e = g ⟨⟨22, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on23 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 = g d := onFirst_eq d h0 fun d => on22_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
theorem on23_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} {f17 : Env T a17.2 → α} {g17 : Env T a17.2 → β} {f18 : Env T a18.2 → α} {g18 : Env T a18.2 → β} {f19 : Env T a19.2 → α} {g19 : Env T a19.2 → β} {f20 : Env T a20.2 → α} {g20 : Env T a20.2 → β} {f21 : Env T a21.2 → α} {g21 : Env T a21.2 → β} {f22 : Env T a22.2 → α} {g22 : Env T a22.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) (h17 : ∀ e, F (f17 e) = g17 e) (h18 : ∀ e, F (f18 e) = g18 e) (h19 : ∀ e, F (f19 e) = g19 e) (h20 : ∀ e, F (f20 e) = g20 e) (h21 : ∀ e, F (f21 e) = g21 e) (h22 : ∀ e, F (f22 e) = g22 e) : F (on23 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22) = on23 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 := onFirst_map F d h0 fun d => on22_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
@[inline] def on24 {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23]⟩) (f0 : Env T a0.2 → α) (f1 : Env T a1.2 → α) (f2 : Env T a2.2 → α) (f3 : Env T a3.2 → α) (f4 : Env T a4.2 → α) (f5 : Env T a5.2 → α) (f6 : Env T a6.2 → α) (f7 : Env T a7.2 → α) (f8 : Env T a8.2 → α) (f9 : Env T a9.2 → α) (f10 : Env T a10.2 → α) (f11 : Env T a11.2 → α) (f12 : Env T a12.2 → α) (f13 : Env T a13.2 → α) (f14 : Env T a14.2 → α) (f15 : Env T a15.2 → α) (f16 : Env T a16.2 → α) (f17 : Env T a17.2 → α) (f18 : Env T a18.2 → α) (f19 : Env T a19.2 → α) (f20 : Env T a20.2 → α) (f21 : Env T a21.2 → α) (f22 : Env T a22.2 → α) (f23 : Env T a23.2 → α) : α := onFirst d f0 fun d => on23 d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
theorem on24_eq {α : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23} (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23]⟩) {f0 : Env T a0.2 → α} {f1 : Env T a1.2 → α} {f2 : Env T a2.2 → α} {f3 : Env T a3.2 → α} {f4 : Env T a4.2 → α} {f5 : Env T a5.2 → α} {f6 : Env T a6.2 → α} {f7 : Env T a7.2 → α} {f8 : Env T a8.2 → α} {f9 : Env T a9.2 → α} {f10 : Env T a10.2 → α} {f11 : Env T a11.2 → α} {f12 : Env T a12.2 → α} {f13 : Env T a13.2 → α} {f14 : Env T a14.2 → α} {f15 : Env T a15.2 → α} {f16 : Env T a16.2 → α} {f17 : Env T a17.2 → α} {f18 : Env T a18.2 → α} {f19 : Env T a19.2 → α} {f20 : Env T a20.2 → α} {f21 : Env T a21.2 → α} {f22 : Env T a22.2 → α} {f23 : Env T a23.2 → α} {g : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23]⟩ → α} (h0 : ∀ e, f0 e = g ⟨⟨0, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h1 : ∀ e, f1 e = g ⟨⟨1, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h2 : ∀ e, f2 e = g ⟨⟨2, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h3 : ∀ e, f3 e = g ⟨⟨3, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h4 : ∀ e, f4 e = g ⟨⟨4, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h5 : ∀ e, f5 e = g ⟨⟨5, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h6 : ∀ e, f6 e = g ⟨⟨6, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h7 : ∀ e, f7 e = g ⟨⟨7, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h8 : ∀ e, f8 e = g ⟨⟨8, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h9 : ∀ e, f9 e = g ⟨⟨9, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h10 : ∀ e, f10 e = g ⟨⟨10, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h11 : ∀ e, f11 e = g ⟨⟨11, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h12 : ∀ e, f12 e = g ⟨⟨12, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h13 : ∀ e, f13 e = g ⟨⟨13, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h14 : ∀ e, f14 e = g ⟨⟨14, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h15 : ∀ e, f15 e = g ⟨⟨15, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h16 : ∀ e, f16 e = g ⟨⟨16, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h17 : ∀ e, f17 e = g ⟨⟨17, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h18 : ∀ e, f18 e = g ⟨⟨18, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h19 : ∀ e, f19 e = g ⟨⟨19, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h20 : ∀ e, f20 e = g ⟨⟨20, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h21 : ∀ e, f21 e = g ⟨⟨21, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h22 : ∀ e, f22 e = g ⟨⟨22, Nat.le_of_ble_eq_true rfl⟩, e⟩) (h23 : ∀ e, f23 e = g ⟨⟨23, Nat.le_of_ble_eq_true rfl⟩, e⟩) : on24 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 = g d := onFirst_eq d h0 fun d => on23_eq d (g := fun d => g (onUp d)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
theorem on24_map {α β : Type 1} {needs : Ctx} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23} (F : α → β) (d : Did T ⟨needs, [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23]⟩) {f0 : Env T a0.2 → α} {g0 : Env T a0.2 → β} {f1 : Env T a1.2 → α} {g1 : Env T a1.2 → β} {f2 : Env T a2.2 → α} {g2 : Env T a2.2 → β} {f3 : Env T a3.2 → α} {g3 : Env T a3.2 → β} {f4 : Env T a4.2 → α} {g4 : Env T a4.2 → β} {f5 : Env T a5.2 → α} {g5 : Env T a5.2 → β} {f6 : Env T a6.2 → α} {g6 : Env T a6.2 → β} {f7 : Env T a7.2 → α} {g7 : Env T a7.2 → β} {f8 : Env T a8.2 → α} {g8 : Env T a8.2 → β} {f9 : Env T a9.2 → α} {g9 : Env T a9.2 → β} {f10 : Env T a10.2 → α} {g10 : Env T a10.2 → β} {f11 : Env T a11.2 → α} {g11 : Env T a11.2 → β} {f12 : Env T a12.2 → α} {g12 : Env T a12.2 → β} {f13 : Env T a13.2 → α} {g13 : Env T a13.2 → β} {f14 : Env T a14.2 → α} {g14 : Env T a14.2 → β} {f15 : Env T a15.2 → α} {g15 : Env T a15.2 → β} {f16 : Env T a16.2 → α} {g16 : Env T a16.2 → β} {f17 : Env T a17.2 → α} {g17 : Env T a17.2 → β} {f18 : Env T a18.2 → α} {g18 : Env T a18.2 → β} {f19 : Env T a19.2 → α} {g19 : Env T a19.2 → β} {f20 : Env T a20.2 → α} {g20 : Env T a20.2 → β} {f21 : Env T a21.2 → α} {g21 : Env T a21.2 → β} {f22 : Env T a22.2 → α} {g22 : Env T a22.2 → β} {f23 : Env T a23.2 → α} {g23 : Env T a23.2 → β} (h0 : ∀ e, F (f0 e) = g0 e) (h1 : ∀ e, F (f1 e) = g1 e) (h2 : ∀ e, F (f2 e) = g2 e) (h3 : ∀ e, F (f3 e) = g3 e) (h4 : ∀ e, F (f4 e) = g4 e) (h5 : ∀ e, F (f5 e) = g5 e) (h6 : ∀ e, F (f6 e) = g6 e) (h7 : ∀ e, F (f7 e) = g7 e) (h8 : ∀ e, F (f8 e) = g8 e) (h9 : ∀ e, F (f9 e) = g9 e) (h10 : ∀ e, F (f10 e) = g10 e) (h11 : ∀ e, F (f11 e) = g11 e) (h12 : ∀ e, F (f12 e) = g12 e) (h13 : ∀ e, F (f13 e) = g13 e) (h14 : ∀ e, F (f14 e) = g14 e) (h15 : ∀ e, F (f15 e) = g15 e) (h16 : ∀ e, F (f16 e) = g16 e) (h17 : ∀ e, F (f17 e) = g17 e) (h18 : ∀ e, F (f18 e) = g18 e) (h19 : ∀ e, F (f19 e) = g19 e) (h20 : ∀ e, F (f20 e) = g20 e) (h21 : ∀ e, F (f21 e) = g21 e) (h22 : ∀ e, F (f22 e) = g22 e) (h23 : ∀ e, F (f23 e) = g23 e) : F (on24 d f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23) = on24 d g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 := onFirst_map F d h0 fun d => on23_map F d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
/-- A list of facts about all nodes, one after the other. -/
structure Each {n : Nat} (Q : Fin n → Prop) (k : Nat) : Prop where
  all : ∀ i : Fin n, k ≤ i → Q i
theorem Each.nil {n : Nat} {Q : Fin n → Prop} : Each Q n := ⟨fun i h => absurd i.2 (by omega)⟩
theorem Each.cons {n k : Nat} {Q : Fin n → Prop} (h : k < n) (q : Q ⟨k, h⟩) (more : Each Q (k + 1)) : Each Q k :=
  ⟨fun i hi => if e : i = ⟨k, h⟩ then e ▸ q else more.all i (by have : (i : Nat) ≠ k := fun x => e (Fin.ext x); omega)⟩

/-! ## Into the machine -/
/-- Of what is around it, only what does not change counts. -/
theorem follows_all {w : Around P} {u t} (h : Follows w u t) (all : Shared P) : Follows { w with all } u t := by
  induction h with
  | none => exact .none _ _ _
  | go _ ih => exact .go ih
  | call c _ ih => exact .call c ih
  | stop q l g e h _ => exact .stop q l g e h
  | report => exact .report _ _
theorem follows_turns (n : Nat) : ∀ (w : Around P) (a : At P) (t : Whole P), Le t (turns n w a) → Follows w (w.turn a) t := by
  induction n with
  | zero => intro w a t h; cases h with | none => exact .none _ _ _ | same => exact .none _ _ _
  | succ n ih =>
    intro w a t h
    have go (u : Talk (Shared P × Turn P (At P))) : ∀ t, Le t ((ask u).bind (rest n w)) → Follows w u t := by
      induction u with
      | call c g ih => intro t h; cases h with
        | none => exact .none _ _ _
        | call _ h => exact .call c fun r => ih r _ (h r)
      | done out =>
        obtain ⟨all, turn⟩ := out
        intro t h
        have stop {ι : Type} (q : Ask P ι) (g : ι → At P) {f} (h : ∀ i w', Le (f i w') (turns n w' (g i))) : Follows w (.done (all, q.turn g)) (.stop q { w with all } f) :=
          .stop q { w with all } g (by cases q <;> rfl) fun i w' => ih _ _ _ (h i w')
        cases turn with
        | go a => exact .go (follows_all (ih _ _ _ h) w.all)
        | report r => cases h with | none => exact .none _ _ _ | same => exact .report { w with all } r
        | wait u a b => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.wait u) (fun x => if x then a else b) h
        | listen u key a b c => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.listen u key) (fun x => match x with | .ready => a | .late => c | .told => b) h
        | tell key a => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.tell key) (fun _ => a) h
        | count a => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop .count a h
        | serve l m k c e => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.serve l m k) (fun x => match x with | .inl x => c x | .inr x => e x) h
        | apart job back here => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.apart job) (fun x => match x with | .inl d => back d | .inr () => here) h
        | begin job a => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.begin job) (fun _ => a) h
        | await id part back => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.await id part) back h
        | forget id a => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.forget id) (fun _ => a) h
        | openBox q most back => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.openBox q most) (fun x => back x.1 x.2) h
        | closeBox box a => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.closeBox box) (fun _ => a) h
        | post to what a b c => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.post to what) (fun n => match n with | 0 => a | 1 => b | 2 => c) h
        | receive box q got late self => cases late with
          | none => cases h with | none => exact .none _ _ _ | stop _ _ h => exact .stop (.receive box q) { w with all } got rfl fun i w' => ih _ _ _ (h i w')
          | some late => cases h with | none => exact .none _ _ _ | stop _ _ h => exact .stop (.receiveBy box q late.1) { w with all } (fun x => match x with | some x => got x | none => late.2) rfl fun i w' => ih _ _ _ (h i w')
        | when_ t got ready self => cases ready with
          | none => cases h with | none => exact .none _ _ _ | stop _ _ h => exact .stop (.when_ t) { w with all } got rfl fun i w' => ih _ _ _ (h i w')
          | some ready => cases h with | none => exact .none _ _ _ | stop _ _ h => exact .stop (.whenRead t) { w with all } (fun x => match x with | some d => got d | none => ready) rfl fun i w' => ih _ _ _ (h i w')
        | spawn new a => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.spawn new) (fun _ => a) h
        | finish => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop .finish (fun x => x.elim) fun x => x.elim
        | exit s => cases h with | none => exact .none _ _ _ | stop _ _ h => exact stop (.exit s) (fun x => x.elim) fun x => x.elim
    exact go _ _ h

/-- The program with a function in place of `main`. -/
def live (P : Prog T) (f : Nat → Env T P.world.sigs[P.main].needs → Around P → Run P P.world.sigs[P.main]) (same : Same P.main f) (fuel : Nat) : Live P :=
  .fn (fun w => (f fuel (P.plain ▸ mainEnv P.far) w).andThen fun x => .done (.error x.1)) (.of P.start) fun w => by
    rw [Ghost.out_of]
    obtain ⟨m, h⟩ := same.2 fuel
    refine follows_turns (cost m + 0) w P.start _ (Le.trans (Le.andThen (h _ w) fun x => .none _ _) (graph_turns m 0 P.main P.start.target P.start.env w P.start.stack))
theorem live_at (P : Prog T) (f same) (fuel : Nat) : (live P f same fuel).at = P.start := Ghost.out_of _
end Tsunagi.Fun
