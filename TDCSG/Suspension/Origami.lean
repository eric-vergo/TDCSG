/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Clock
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Bottom-edge returns on square gluings

The return advances the square by v after h to the power floor (x + τ)
and the coordinate by fract (x + τ). This half-open map is bijective
for every real τ. On a top-right corner we cross right before crossing up.
-/

@[expose] public section

namespace TDCSG.Suspension

/-- Unit squares glued by translations from right to left and from top to bottom. -/
structure Origami (d : ℕ) where
  h : Equiv.Perm (Fin d)
  v : Equiv.Perm (Fin d)

namespace Origami

/-- Each bottom edge includes its left endpoint as a labelled outgoing sector. -/
abbrev State (d : ℕ) := Fin d × Set.Ico (0 : ℝ) 1

variable {d : ℕ} (O : Origami d)

/-- Unit interval rotation. -/
noncomputable def shift (τ : ℝ) (x : Set.Ico (0 : ℝ) 1) : Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract (x.val + τ), Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem shift_cancel (τ : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    shift (-τ) (shift τ x) = x := by
  apply Subtype.ext
  change Int.fract (Int.fract (x.val + τ) + -τ) = x.val
  rw [Int.fract_fract_add, add_neg_cancel_right, Int.fract_eq_self.mpr x.property]

/-- Right-continuous completion of the bottom-edge return with velocity (τ, 1). -/
noncomputable def step (τ : ℝ) (p : State d) : State d :=
  (O.v ((O.h ^ ⌊p.2.val + τ⌋) p.1), shift τ p.2)

theorem step_fst (τ : ℝ) (p : State d) :
    (O.step τ p).1 = O.v ((O.h ^ ⌊p.2.val + τ⌋) p.1) := rfl

theorem step_snd (τ : ℝ) (p : State d) :
    (O.step τ p).2.val = Int.fract (p.2.val + τ) := rfl

theorem step_bijective (τ : ℝ) : Function.Bijective (O.step τ) := by
  let back : State d → State d := fun p =>
    let x := shift (-τ) p.2
    ((O.h ^ ⌊x.val + τ⌋).symm (O.v.symm p.1), x)
  have h₁ : Function.LeftInverse back (O.step τ) := by
    intro p
    simp [back, step, shift_cancel]
  have h₂ : Function.RightInverse back (O.step τ) := by
    have hc (x : Set.Ico (0 : ℝ) 1) : shift τ (shift (-τ) x) = x := by
      simpa using shift_cancel (-τ) x
    intro p
    simp [back, step, hc]
  exact ⟨h₁.injective, h₂.surjective⟩

theorem step_corner {τ : ℝ} {p : State d} (hp : p.2.val + τ = 1) :
    (O.step τ p).1 = O.v (O.h p.1) ∧ (O.step τ p).2.val = 0 := by
  simp [step_fst, step_snd, hp]

end Origami
end TDCSG.Suspension
end
