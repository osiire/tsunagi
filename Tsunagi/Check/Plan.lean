module
public import Tsunagi.Check.Ctx
/-! How a node gets its values, worked out once when the program starts.

`Take`, `Get` and `Fits` say what a node takes and what the next one has, and all theorems are about them. To run them, one goes through all that is there for each single value, and puts together again what one has passed. So a node with
twenty values made some four hundred steps. Here the same is found out beforehand: `Sources` says where each value comes from, and `Plan` in which order one collects them. That it is the same is proved at each step (`Sources.plan_run`,
`Take.sources_run`, `Fits.sources_run`), so nothing here has to be trusted. -/

@[expose] public section
namespace Tsunagi.Core

variable {T : Types}

/-! ## Places -/

/-- Where a value is in a context. -/
inductive Slot : Ctx → Ty → Type
  | here {x t Γ} : Slot ((x, t) :: Γ) t
  | skip {y t Γ} (at_ : Slot Γ t) : Slot (y :: Γ) t
def Slot.look : {Γ : Ctx} → {t : Ty} → Slot Γ t → Env T Γ → t.den T
  | _, _, .here, (a, _) => a
  | (_, _) :: _, _, .skip s, (_, rest) => s.look rest
/-- How many lie before it. -/
def Slot.depth : {Γ : Ctx} → {t : Ty} → Slot Γ t → Nat
  | _, _, .here => 0
  | _, _, .skip s => s.depth + 1
/-- How many there are from here on. -/
def Slot.left : {Γ : Ctx} → {t : Ty} → Slot Γ t → Nat
  | _ :: Γ, _, .here => Γ.length + 1
  | _, _, .skip s => s.left

/-- The end of a context. It is there already, so nobody has to build it. -/
inductive Tail : Ctx → Ctx → Type
  | here {Γ} : Tail Γ Γ
  | skip {y t Γ Δ} (s : Tail Γ Δ) : Tail ((y, t) :: Γ) Δ
def Tail.run : {Γ Δ : Ctx} → Tail Γ Δ → Env T Γ → Env T Δ
  | _, _, .here, e => e
  | _, _, .skip s, (_, rest) => s.run rest
def Tail.next {y : String} {t : Ty} : {Γ Δ : Ctx} → Tail Γ ((y, t) :: Δ) → Tail Γ Δ
  | _, _, .here => .skip .here
  | _, _, .skip s => .skip s.next
theorem Tail.next_run {y : String} {t : Ty} : {Γ Δ : Ctx} → (s : Tail Γ ((y, t) :: Δ)) → (e : Env T Γ) → s.next.run e = (s.run e).2
  | _, _, .here, (_, _) => rfl
  | _, _, .skip s, (_, rest) => s.next_run rest
def Tail.last : (Γ : Ctx) → Tail Γ []
  | [] => .here
  | (_, _) :: Γ => .skip (.last Γ)
/-- One more before it, if it is just the one that is wanted, also by its name. -/
def Tail.grow (x : String) : {Γ Δ : Ctx} → {t : Ty} → (s : Slot Γ t) → (u : Tail Γ Δ) →
    Option { v : Tail Γ ((x, t) :: Δ) // ∀ {T : Types} (e : Env T Γ), v.run e = (s.look e, u.run e) }
  | (y, _) :: _, _, _, .here, .skip .here => if h : y = x then some (by subst h; exact ⟨.here, fun _ => rfl⟩) else none
  | (_, _) :: _, _, _, .skip s, .skip u => (Tail.grow x s u).map fun ⟨v, same⟩ => ⟨.skip v, fun e => same e.2⟩
  | _, _, _, _, _ => none
/-- The same place, seen from further on. `none`: it lies before. -/
def Tail.slot : {Γ at_ : Ctx} → {t : Ty} → (u : Tail Γ at_) → (s : Slot Γ t) →
    Option { v : Slot at_ t // ∀ {T : Types} (e : Env T Γ), v.look (u.run e) = s.look e }
  | _, _, _, .here, s => some ⟨s, fun _ => rfl⟩
  | (_, _) :: _, _, _, .skip u, .skip s => (u.slot s).map fun ⟨v, same⟩ => ⟨v, fun e => same e.2⟩
  | _, _, _, .skip _, .here => none
def Tail.tail : {Γ at_ Δ : Ctx} → (u : Tail Γ at_) → (s : Tail Γ Δ) →
    Option { v : Tail at_ Δ // ∀ {T : Types} (e : Env T Γ), v.run (u.run e) = s.run e }
  | _, _, _, .here, s => some ⟨s, fun _ => rfl⟩
  | _, _, _, .skip u, .skip s => (u.tail s).map fun ⟨v, same⟩ => ⟨v, fun e => same e.2⟩
  | _, _, _, .skip _, .here => none

/-! ## Where each value comes from -/

/-- A value is one of the results of a node, `Ρ`, or was there before, in `Γ`, or stands in the program. -/
inductive Source (T : Types) (Ρ Γ : Ctx) : Ty → Type
  | new {t} (s : Slot Ρ t) : Source T Ρ Γ t
  | old {t} (s : Slot Γ t) : Source T Ρ Γ t
  | lit {t} (a : t.den T) : Source T Ρ Γ t
  | pass {r r'} (le : r.le r' = true) (s : Source T Ρ Γ (.res r)) : Source T Ρ Γ (.res r')
def Source.run {Ρ Γ : Ctx} : {t : Ty} → Source T Ρ Γ t → Env T Ρ → Env T Γ → t.den T
  | _, .new s, r, _ => s.look r
  | _, .old s, _, e => s.look e
  | _, .lit a, _, _ => a
  | _, .pass le s, r, e => Res.pass le (s.run r e)

inductive Sources (T : Types) (Ρ Γ : Ctx) : Ctx → Type
  | none : Sources T Ρ Γ []
  | one {x t Δ} (s : Source T Ρ Γ t) (more : Sources T Ρ Γ Δ) : Sources T Ρ Γ ((x, t) :: Δ)

variable {Ρ Γ : Ctx}
def Sources.run : {Δ : Ctx} → Sources T Ρ Γ Δ → Env T Ρ → Env T Γ → Env T Δ
  | _, .none, _, _ => ()
  | _, .one s more, r, e => (s.run r e, more.run r e)

/-- All that was there. `at_` says where. -/
def Sources.olds : (Δ : Ctx) → (∀ t, Slot Δ t → Slot Γ t) → Sources T Ρ Γ Δ
  | [], _ => .none
  | (_, t) :: Δ, at_ => .one (.old (at_ t .here)) (.olds Δ fun u s => at_ u (.skip s))
theorem Sources.olds_run (r : Env T Ρ) (e : Env T Γ) : (Δ : Ctx) → (at_ : ∀ t, Slot Δ t → Slot Γ t) → (d : Env T Δ) →
    (∀ t s, (at_ t s).look e = s.look d) → (Sources.olds Δ at_).run r e = d
  | [], _, (), _ => rfl
  | (_, t) :: Δ, at_, (a, d), h => by
    simp only [Sources.olds, Sources.run, Source.run, h, Slot.look]
    exact congrArg (a, ·) (Sources.olds_run r e Δ _ d fun u s => h u (.skip s))
def Sources.all : Sources T Ρ Γ Γ := .olds Γ fun _ s => s
theorem Sources.all_run (r : Env T Ρ) (e : Env T Γ) : Sources.all.run r e = e := Sources.olds_run r e Γ _ e fun _ _ => rfl
/-- The results with their new names, and then the others, as in `Env.renameJoin`. -/
def Sources.news {Δ : Ctx} (f : String → String) (p : Sources T Ρ Γ Δ) : (Ξ : Ctx) → (∀ t, Slot Ξ t → Slot Ρ t) → Sources T Ρ Γ (Ctx.rename f Ξ ++ Δ)
  | [], _ => p
  | (_, t) :: Ξ, at_ => .one (.new (at_ t .here)) (.news f p Ξ fun u s => at_ u (.skip s))
theorem Sources.news_run {Δ : Ctx} (f : String → String) (p : Sources T Ρ Γ Δ) (r : Env T Ρ) (e : Env T Γ) : (Ξ : Ctx) → (at_ : ∀ t, Slot Ξ t → Slot Ρ t) → (d : Env T Ξ) →
    (∀ t s, (at_ t s).look r = s.look d) → (Sources.news f p Ξ at_).run r e = d.renameJoin f (p.run r e)
  | [], _, (), _ => rfl
  | (_, t) :: Ξ, at_, (a, d), h => by
    simp only [Sources.news, Sources.run, Source.run, h, Slot.look]
    exact congrArg (a, ·) (Sources.news_run f p r e Ξ _ d fun u s => h u (.skip s))

def Sources.first {x : String} {t : Ty} {Δ : Ctx} : Sources T Ρ Γ ((x, t) :: Δ) → Source T Ρ Γ t | .one s _ => s
def Sources.others {x : String} {t : Ty} {Δ : Ctx} : Sources T Ρ Γ ((x, t) :: Δ) → Sources T Ρ Γ Δ | .one _ more => more
theorem Sources.run_cons {x : String} {t : Ty} {Δ : Ctx} (r : Env T Ρ) (e : Env T Γ) : (p : Sources T Ρ Γ ((x, t) :: Δ)) → p.run r e = (p.first.run r e, p.others.run r e)
  | .one _ _ => rfl

/-! `Get`, `Take` and `Fits` once more, not with the values but with where they come from. -/

def Get.sources : {Δ Δ' : Ctx} → {x : String} → {t : Ty} → Get Δ x t Δ' → Sources T Ρ Γ Δ → Source T Ρ Γ t × Sources T Ρ Γ Δ'
  | _, _, _, _, .val, p => (p.first, p)
  | _, _, _, _, .res le, p => (.pass le p.first, p.others)
  | _, _, _, _, .later, p | _, _, _, _, .duty, p => (p.first, p.others)
  | _, _, _, _, .skip _ g, p => let (a, q) := g.sources p.others; (a, .one p.first q)
theorem Get.sources_run (r : Env T Ρ) (e : Env T Γ) : {Δ Δ' : Ctx} → {x : String} → {t : Ty} → (g : Get Δ x t Δ') → (p : Sources T Ρ Γ Δ) →
    ((g.sources p).1.run r e, (g.sources p).2.run r e) = g.run (p.run r e)
  | _, _, _, _, .val, .one _ _ | _, _, _, _, .res _, .one _ _ | _, _, _, _, .later, .one _ _ | _, _, _, _, .duty, .one _ _ => rfl
  | _, _, _, _, .skip _ g, .one s more => by
    have := Get.sources_run r e g more
    simp only [Get.sources, Sources.others, Sources.first, Sources.run, Get.run, ← this]
def Take.sources : {Δ needs rest : Ctx} → Take Δ needs rest → Sources T Ρ Γ Δ → Sources T Ρ Γ needs × Sources T Ρ Γ rest
  | _, _, _, .done, p => (.none, p)
  | _, _, _, .var _ g more, p => let (a, p) := g.sources p; let (as, p) := more.sources p; (.one a as, p)
  | _, _, _, .lit v more, p => let (as, p) := more.sources p; (.one (.lit v.den) as, p)
theorem Take.sources_run (r : Env T Ρ) (e : Env T Γ) : {Δ needs rest : Ctx} → (t : Take Δ needs rest) → (p : Sources T Ρ Γ Δ) →
    ((t.sources p).1.run r e, (t.sources p).2.run r e) = t.run (p.run r e)
  | _, _, _, .done, _ => rfl
  | _, _, _, .var _ g more, p => by
    simp only [Take.sources, Take.run, Sources.run, ← Get.sources_run r e g p, ← Take.sources_run r e more]
  | _, _, _, .lit v more, p => by
    simp only [Take.sources, Take.run, Sources.run, Source.run, ← Take.sources_run r e more]
def Fits.sources : {Δ needs : Ctx} → Fits Δ needs → Sources T Ρ Γ Δ → Sources T Ρ Γ needs
  | _, _, .done _, _ => .none
  | _, _, .more g fits, p => let (a, p) := g.sources p; .one a (fits.sources p)
  | _, _, .same, p => p
  | _, _, .keep fits, p => .one p.first (fits.sources p.others)
  | _, _, .drop fits, p => fits.sources p.others
theorem Fits.sources_run (r : Env T Ρ) (e : Env T Γ) : {Δ needs : Ctx} → (f : Fits Δ needs) → (p : Sources T Ρ Γ Δ) →
    (f.sources p).run r e = f.run (p.run r e)
  | _, _, .done _, _ => rfl
  | _, _, .more g fits, p => by
    simp only [Fits.sources, Fits.run, Sources.run, ← Get.sources_run r e g p, Fits.sources_run r e fits]
  | _, _, .same, _ => rfl
  | _, _, .keep fits, .one _ l => by simp only [Fits.sources, Fits.run, Sources.run, Sources.first, Sources.others, Fits.sources_run r e fits]
  | _, _, .drop fits, .one _ l => by simp only [Fits.sources, Fits.run, Sources.run, Sources.others, Fits.sources_run r e fits]

/-! ## In which order one collects them -/

/-- One goes through the results, of which `ρ` are left, and through what was there, of which `γ` is left. So values that are wanted in the order in which they are there cost one way through all. A single one near the begin is read from there (`nearOld`, `nearNew`), and one stays where one is. -/
inductive Plan (T : Types) (Ρ Γ : Ctx) : (ρ γ : Ctx) → Ctx → Type
  | none {ρ γ} : Plan T Ρ Γ ρ γ []
  /-- All the rest is there as it is wanted. -/
  | tail {ρ γ Δ} (s : Tail γ Δ) : Plan T Ρ Γ ρ γ Δ
  | old {ρ γ Δ x y t} (more : Plan T Ρ Γ ρ γ Δ) : Plan T Ρ Γ ρ ((y, t) :: γ) ((x, t) :: Δ)
  | skipOld {ρ γ Δ y t} (more : Plan T Ρ Γ ρ γ Δ) : Plan T Ρ Γ ρ ((y, t) :: γ) Δ
  | backOld {ρ γ Δ} (more : Plan T Ρ Γ ρ Γ Δ) : Plan T Ρ Γ ρ γ Δ
  | nearOld {ρ γ Δ x t} (s : Slot Γ t) (more : Plan T Ρ Γ ρ γ Δ) : Plan T Ρ Γ ρ γ ((x, t) :: Δ)
  | new {ρ γ Δ x y t} (more : Plan T Ρ Γ ρ γ Δ) : Plan T Ρ Γ ((y, t) :: ρ) γ ((x, t) :: Δ)
  | skipNew {ρ γ Δ y t} (more : Plan T Ρ Γ ρ γ Δ) : Plan T Ρ Γ ((y, t) :: ρ) γ Δ
  | backNew {ρ γ Δ} (more : Plan T Ρ Γ Ρ γ Δ) : Plan T Ρ Γ ρ γ Δ
  | nearNew {ρ γ Δ x t} (s : Slot Ρ t) (more : Plan T Ρ Γ ρ γ Δ) : Plan T Ρ Γ ρ γ ((x, t) :: Δ)
  | other {ρ γ Δ x t} (s : Source T Ρ Γ t) (more : Plan T Ρ Γ ρ γ Δ) : Plan T Ρ Γ ρ γ ((x, t) :: Δ)
def Plan.go (r : Env T Ρ) (e : Env T Γ) : {ρ γ Δ : Ctx} → Plan T Ρ Γ ρ γ Δ → Env T ρ → Env T γ → Env T Δ
  | _, _, _, .none, _, _ => ()
  | _, _, _, .tail s, _, now => s.run now
  | _, _, _, .old more, got, (a, now) => (a, more.go r e got now)
  | _, _, _, .skipOld more, got, (_, now) => more.go r e got now
  | _, _, _, .backOld more, got, _ => more.go r e got e
  | _, _, _, .new more, (a, got), now => (a, more.go r e got now)
  | _, _, _, .skipNew more, (_, got), now => more.go r e got now
  | _, _, _, .backNew more, _, now => more.go r e r now
  | _, _, _, .nearOld s more, got, now => (s.look e, more.go r e got now)
  | _, _, _, .nearNew s more, got, now => (s.look r, more.go r e got now)
  | _, _, _, .other s more, got, now => (s.run r e, more.go r e got now)
def Plan.run {Δ : Ctx} (p : Plan T Ρ Γ Ρ Γ Δ) (r : Env T Ρ) (e : Env T Γ) : Env T Δ := p.go r e r e

variable {ρ γ Δ : Ctx}
def Plan.toOld {x : String} {t : Ty} : {γ : Ctx} → Slot γ t → Tail Γ γ → ((γ' : Ctx) → Tail Γ γ' → Plan T Ρ Γ ρ γ' Δ) → Plan T Ρ Γ ρ γ ((x, t) :: Δ)
  | _, .here, now, more => .old (more _ now.next)
  | (_, _) :: _, .skip s, now, more => .skipOld (.toOld s now.next more)
theorem Plan.toOld_go {x : String} {t : Ty} (r : Env T Ρ) (e : Env T Γ) (got : Env T ρ) (d : Env T Δ) : {γ : Ctx} → (s : Slot γ t) → (now : Tail Γ γ) →
    (more : (γ' : Ctx) → Tail Γ γ' → Plan T Ρ Γ ρ γ' Δ) → (∀ γ' now, (more γ' now).go r e got (now.run e) = d) →
    (Plan.toOld (x := x) s now more).go r e got (now.run e) = (s.look (now.run e), d)
  | _, .here, now, more, h => by simp only [Plan.toOld, Plan.go, Slot.look, ← Tail.next_run, h]
  | (_, _) :: _, .skip s, now, more, h => by simp only [Plan.toOld, Plan.go, Slot.look, ← Tail.next_run, Plan.toOld_go r e got d s now.next more h]
def Plan.toNew {x : String} {t : Ty} : {ρ : Ctx} → Slot ρ t → Tail Ρ ρ → ((ρ' : Ctx) → Tail Ρ ρ' → Plan T Ρ Γ ρ' γ Δ) → Plan T Ρ Γ ρ γ ((x, t) :: Δ)
  | _, .here, got, more => .new (more _ got.next)
  | (_, _) :: _, .skip s, got, more => .skipNew (.toNew s got.next more)
theorem Plan.toNew_go {x : String} {t : Ty} (r : Env T Ρ) (e : Env T Γ) (now : Env T γ) (d : Env T Δ) : {ρ : Ctx} → (s : Slot ρ t) → (got : Tail Ρ ρ) →
    (more : (ρ' : Ctx) → Tail Ρ ρ' → Plan T Ρ Γ ρ' γ Δ) → (∀ ρ' got, (more ρ' got).go r e (got.run r) now = d) →
    (Plan.toNew (x := x) s got more).go r e (got.run r) now = (s.look (got.run r), d)
  | _, .here, got, more, h => by simp only [Plan.toNew, Plan.go, Slot.look, ← Tail.next_run, h]
  | (_, _) :: _, .skip s, got, more, h => by simp only [Plan.toNew, Plan.go, Slot.look, ← Tail.next_run, Plan.toNew_go r e now d s got.next more h]

/-- Whether they are just the end of what was there. -/
def Sources.tail : {Δ : Ctx} → (p : Sources T Ρ Γ Δ) → Option { u : Tail Γ Δ // ∀ r e, u.run e = p.run r e }
  | _, .none => some ⟨.last Γ, fun _ _ => rfl⟩
  | _, .one (x := x) (.old s) more => do
    let ⟨u, same⟩ ← more.tail
    let ⟨v, grown⟩ ← Tail.grow x s u
    return ⟨v, fun r e => (grown e).trans (congrArg (s.look e, ·) (same r e))⟩
  | _, _ => Option.none
/-- Only looked for where as many are wanted as there are. -/
def Sources.whole {x : String} {t : Ty} (p : Sources T Ρ Γ ((x, t) :: Δ)) : Option { u : Tail Γ ((x, t) :: Δ) // ∀ r e, u.run e = p.run r e } :=
  match p.first with
  | .old s => if s.left == Δ.length + 1 then p.tail else Option.none
  | _ => Option.none

/-- Whether the next one that is wanted lies just behind. Then it pays to go there. -/
def Sources.follows {t : Ty} : {Δ : Ctx} → Sources T Ρ Γ Δ → Source T Ρ Γ t → Bool
  | _, .one (.old s') _, .old s => s'.depth == s.depth + 1
  | _, .one (.new s') _, .new s => s'.depth == s.depth + 1
  | _, _, _ => false
/-- So many values may lie before one that is read from the begin. As this does not grow, a node with many values never goes through all of them for each. -/
def near : Nat := 8

def Sources.plan : {Δ ρ γ : Ctx} → Sources T Ρ Γ Δ → Tail Ρ ρ → Tail Γ γ → Plan T Ρ Γ ρ γ Δ
  | _, _, _, .none, _, _ => .none
  | _, _, _, .one s more, got, now => match (Sources.one s more).whole with
    | some ⟨u, _⟩ => match now.tail u with
      | some ⟨v, _⟩ => .tail v
      | Option.none => .backOld (.tail u)
    | Option.none => match s with
      | .old s => match now.slot s with
        | some ⟨v, _⟩ => if v.depth == 0 || near < s.depth || more.follows (.old s) then .toOld v now fun _ now => more.plan got now else .nearOld s (more.plan got now)
        | Option.none => if near < s.depth || more.follows (.old s) then .backOld (.toOld s .here fun _ now => more.plan got now) else .nearOld s (more.plan got now)
      | .new s => match got.slot s with
        | some ⟨v, _⟩ => if v.depth == 0 || near < s.depth || more.follows (.new s) then .toNew v got fun _ got => more.plan got now else .nearNew s (more.plan got now)
        | Option.none => if near < s.depth || more.follows (.new s) then .backNew (.toNew s .here fun _ got => more.plan got now) else .nearNew s (more.plan got now)
      | s => .other s (more.plan got now)
theorem Sources.plan_go (r : Env T Ρ) (e : Env T Γ) : {Δ ρ γ : Ctx} → (p : Sources T Ρ Γ Δ) → (got : Tail Ρ ρ) → (now : Tail Γ γ) →
    (p.plan got now).go r e (got.run r) (now.run e) = p.run r e
  | _, _, _, .none, _, _ => rfl
  | _, _, _, .one s more, got, now => by
    unfold Sources.plan
    split
    · next u same _ =>
      split
      · next v there _ => exact (there e).trans (same r e)
      · exact same r e
    · split
      · next s _ _ =>
        split
        · next v there _ =>
          split
          · rw [Plan.toOld_go r e _ (more.run r e) v now _ fun _ now => Sources.plan_go r e more got now, there]; rfl
          · exact congrArg (s.look e, ·) (Sources.plan_go r e more got now)
        · split
          · exact Plan.toOld_go r e _ (more.run r e) s .here _ fun _ now => Sources.plan_go r e more got now
          · exact congrArg (s.look e, ·) (Sources.plan_go r e more got now)
      · next s _ _ =>
        split
        · next v there _ =>
          split
          · rw [Plan.toNew_go r e _ (more.run r e) v got _ fun _ got => Sources.plan_go r e more got now, there]; rfl
          · exact congrArg (s.look r, ·) (Sources.plan_go r e more got now)
        · split
          · exact Plan.toNew_go r e _ (more.run r e) s .here _ fun _ got => Sources.plan_go r e more got now
          · exact congrArg (s.look r, ·) (Sources.plan_go r e more got now)
      · exact congrArg (s.run r e, ·) (Sources.plan_go r e more got now)
/-- **A plan gives just what its sources say.** -/
theorem Sources.plan_run (p : Sources T Ρ Γ Δ) (r : Env T Ρ) (e : Env T Γ) : (p.plan .here .here).run r e = p.run r e := p.plan_go r e .here .here

end Tsunagi.Core
