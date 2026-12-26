module
public import Tsunagi.Linux.Files
/-! Starts another program, with two pipes: we send to it through one and get what it writes through the other. -/

@[expose] public section
namespace Tsunagi.Linux

def closeAll : List UInt32 → Talk Unit
  | [] => .done ()
  | fd :: rest => .call (.close fd) fun _ => closeAll rest

/-- The program that runs, our end of its input, and our end of its output. -/
structure Started where
  child : UInt32
  input : UInt32
  output : UInt32

def startChild (program : ByteArray) (arguments : List ByteArray) : Talk (Except UInt32 Started) :=
  .call .pipe fun
  | .error e => .done (.error e)
  | .ok (r, input) => .call .pipe fun
    | .error e => (closeAll [r, input]).bind fun _ => .done (.error e)
    | .ok (output, w) =>
      let undo (e : UInt32) : Talk (Except UInt32 Started) := (closeAll [r, input, output, w]).bind fun _ => .done (.error e)
      .call (.setNonblocking input) fun
      | .error e => undo e
      | .ok _ => .call (.setNonblocking output) fun
        | .error e => undo e
        | .ok _ => .call (.spawn (program.push 0) (arguments.map (·.push 0)) r w) fun
          | .error e => undo e
          -- Its ends are of no use here. As long as they are open, we would never see that it has ended.
          | .ok child => (closeAll [r, w]).bind fun _ => .done (.ok { child, input, output })

/-! ## The proof -/
set_option linter.unusedSimpArgs false
section
variable {k : Kernel}

theorem closeAll_safe : (l : List UInt32) → (k : Kernel) → l.Nodup → (∀ fd ∈ l, k.is fd (·.phase.closable) = true) →
    (closeAll l).safe k fun _ k' => k' = fun x => if x ∈ l then none else k x
  | [], k, _, _ => by simp [closeAll]
  | fd :: rest, k, once, h => by
    have ⟨no, once⟩ := List.nodup_cons.1 once
    have rec_ := closeAll_safe rest (k.set fd none) once fun x m => by
      have ne : x ≠ fd := fun e => no (e ▸ m)
      simpa [Kernel.is, Kernel.set_other _ _ ne] using h x (.tail _ m)
    have fin : ∀ k', (k' = fun x => if x ∈ rest then none else (k.set fd none) x) → k' = fun x => if x ∈ fd :: rest then none else k x := by
      rintro _ rfl; funext x
      by_cases a : x ∈ rest <;> by_cases b : x = fd <;> simp [a, b, Kernel.set]
    refine ⟨h fd (.head _), fun _ _ e => ?_, fun _ => ?_⟩
    · cases e; exact Talk.safe_mono rec_ fun _ k' e => fin k' e
    · exact Talk.safe_mono rec_ fun _ k' e => fin k' e

/-- What there is after a program was started: just these three are new. -/
def Started.good (k : Kernel) (s : Started) (k' : Kernel) : Prop :=
  (k s.child = none ∧ k s.input = none ∧ k s.output = none) ∧ (s.child ≠ s.input ∧ s.child ≠ s.output ∧ s.input ≠ s.output) ∧
  k' = ((k.set s.child (some { phase := .child })).set s.input (some { phase := .pipeOut, nonblocking := true })).set s.output
    (some { phase := .pipeIn, nonblocking := true })

theorem startChild_safe (program : ByteArray) (arguments : List ByteArray) :
    (startChild program arguments).safe k fun r k' => match r with | .ok s => s.good k k' | .error _ => k' = k := by
  refine ⟨rfl, fun ⟨r, i⟩ k₁ e => ?_, fun _ => rfl⟩
  obtain ⟨_, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨fr, rfl⟩ := give_some e₁; obtain ⟨fi, rfl⟩ := give_some e₂
  have ir : i ≠ r := by rintro rfl; simp [Kernel.set] at fi
  have fi : k i = none := by simpa [Kernel.set, ir] using fi
  refine ⟨rfl, fun ⟨o, w⟩ k₁ e => ?_, fun _ => ?_⟩
  case refine_2 =>
    refine Talk.safe_bind.2 (Talk.safe_mono (closeAll_safe _ _ (by simp [Ne.symm ir]) (by simp [Kernel.is, failed, Kernel.set, ir, Ne.symm ir, Phase.closable])) fun _ k' e => ?_)
    subst e; funext x
    by_cases a : x = r <;> by_cases b : x = i <;> simp [failed, a, b, Kernel.set, fr, fi]
  obtain ⟨_, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨fo, rfl⟩ := give_some e₁; obtain ⟨fw, rfl⟩ := give_some e₂
  have oi : o ≠ i := by rintro rfl; simp [Kernel.set] at fo
  have or_ : o ≠ r := by rintro rfl; simp [Kernel.set, Ne.symm ir] at fo
  have fo : k o = none := by simpa [Kernel.set, oi, or_] using fo
  have wo : w ≠ o := by rintro rfl; simp [Kernel.set] at fw
  have wi : w ≠ i := by rintro rfl; simp [Kernel.set, Ne.symm oi] at fw
  have wr : w ≠ r := by rintro rfl; simp [Kernel.set, Ne.symm or_, Ne.symm ir] at fw
  have fw : k w = none := by simpa [Kernel.set, wo, wi, wr] using fw
  have once : [r, i, o, w].Nodup := by simp [Ne.symm ir, Ne.symm or_, Ne.symm wr, Ne.symm oi, Ne.symm wi, Ne.symm wo]
  -- After each step, the four are open and all else is as it was.
  have undo (e : UInt32) (k₁ : Kernel) (there : ∀ fd ∈ [r, i, o, w], k₁.is fd (·.phase.closable) = true)
      (rest : ∀ x, x ≠ r → x ≠ i → x ≠ o → x ≠ w → k₁ x = k x) :
      ((closeAll [r, i, o, w]).bind fun _ => (.done (.error e) : Talk (Except UInt32 Started))).safe k₁
        fun r k' => match r with | .ok s => s.good k k' | .error _ => k' = k := by
    refine Talk.safe_bind.2 (Talk.safe_mono (closeAll_safe _ _ once there) fun _ k' e => ?_)
    subst e; funext x
    by_cases a : x = r
    · simp [a, fr]
    by_cases b : x = i
    · simp [b, fi]
    by_cases c : x = o
    · simp [c, fo]
    by_cases d : x = w
    · simp [d, fw]
    simp [a, b, c, d, rest x a b c d]
  refine ⟨by simp [may.eq_def, Kernel.is, Kernel.set, Ne.symm wi, Ne.symm oi], fun _ _ e => ?_, fun _ => undo _ _
    (by simp [Kernel.is, failed, Kernel.set, Phase.closable, ir, Ne.symm ir, oi, Ne.symm oi, or_, Ne.symm or_, wo, Ne.symm wo, wi, Ne.symm wi, wr, Ne.symm wr])
    (fun x a b c d => by simp [failed, Kernel.set, a, b, c, d])⟩
  cases e
  refine ⟨by simp [may.eq_def, Kernel.is, Kernel.change, Kernel.set, oi, Ne.symm wo], fun _ _ e => ?_, fun _ => undo _ _
    (by simp [Kernel.is, failed, Kernel.change, Kernel.set, Phase.closable, ir, Ne.symm ir, oi, Ne.symm oi, or_, Ne.symm or_, wo, Ne.symm wo, wi, Ne.symm wi, wr, Ne.symm wr])
    (fun x a b c d => by simp [failed, Kernel.change, Kernel.set, a, b, c, d])⟩
  cases e
  refine ⟨by simp [may.eq_def, Kernel.is, Kernel.change, Kernel.set, isName_push, ir, Ne.symm ir, oi, Ne.symm oi, or_, Ne.symm or_, wo, Ne.symm wo, wi, Ne.symm wi, wr, Ne.symm wr],
    fun c k₁ e => ?_, fun _ => undo _ _
    (by simp [Kernel.is, failed, Kernel.change, Kernel.set, Phase.closable, ir, Ne.symm ir, oi, Ne.symm oi, or_, Ne.symm or_, wo, Ne.symm wo, wi, Ne.symm wi, wr, Ne.symm wr])
    (fun x a b c d => by simp [failed, Kernel.change, Kernel.set, a, b, c, d])⟩
  obtain ⟨fc, rfl⟩ := give_some e
  have co : c ≠ o := by rintro rfl; simp [Kernel.change, Kernel.set, oi, Ne.symm wo] at fc
  have ci : c ≠ i := by rintro rfl; simp [Kernel.change, Kernel.set, Ne.symm oi, Ne.symm wi] at fc
  have cw : c ≠ w := by rintro rfl; simp [Kernel.change, Kernel.set, wo, wi] at fc
  have cr : c ≠ r := by rintro rfl; simp [Kernel.change, Kernel.set, Ne.symm or_, Ne.symm ir, Ne.symm wr] at fc
  have fc : k c = none := by simpa [Kernel.change, Kernel.set, co, ci, cw, cr] using fc
  refine Talk.safe_bind.2 (Talk.safe_mono (closeAll_safe _ _ (by simp [Ne.symm wr])
    (by simp [Kernel.is, Kernel.change, Kernel.set, Phase.closable, Ne.symm cr, Ne.symm cw, wo, wi, wr, Ne.symm wr, Ne.symm or_, Ne.symm ir])) fun _ k' e => ?_)
  subst e
  refine ⟨⟨fc, fi, fo⟩, ⟨ci, co, Ne.symm oi⟩, ?_⟩
  funext x
  have all := And.intro oi (And.intro or_ (And.intro wo (And.intro wi (And.intro wr (And.intro ir (And.intro co (And.intro ci (And.intro cw cr))))))))
  by_cases a : x = r
  · subst a; simp [Kernel.set, all, Ne.symm cr, Ne.symm ir, Ne.symm or_, fr]
  by_cases d : x = w
  · subst d; simp [Kernel.set, all, Ne.symm cw, fw]
  by_cases b : x = i
  · subst b; simp [Kernel.set, Kernel.change, all, Ne.symm wi, Ne.symm ci, Ne.symm oi]
  by_cases b' : x = o
  · subst b'; simp [Kernel.set, Kernel.change, all, Ne.symm wo, Ne.symm co]
  by_cases b'' : x = c
  · subst b''; simp [Kernel.set, Kernel.change, all]
  simp [Kernel.set, Kernel.change, a, b, b', b'', d]
end
end Tsunagi.Linux
