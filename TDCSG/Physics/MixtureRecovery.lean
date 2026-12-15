/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.MixtureRecoveryBase
public import TDCSG.Physics.MixtureRecoveryRepeat

/-!
# Unordered weights from three actual tensor gaps

Repeating one row edge and one difference edge balances the three colour
counts at six apiece. The resulting gap determines the magnitude of the
product of the weights. The column repetition determines its sign.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.MixtureRecovery

open Fintype DoublingTensor TorsionGraph TorsionSigned FixedEdge
open Tetrahedron (Colour)
open Tetrahedron.Colour

variable (w z : Colour → ℚ)

private theorem colour_product (σ : Equiv.Perm Colour) :
    (∏ e, w (σ (original e))) = triple w ^ 5 * w (σ column) := by
  have hu : (Finset.univ : Finset Colour) = {row, column, difference} := rfl
  have hp := (invariants_perm w σ).2.2
  change w (σ row) * w (σ column) * w (σ difference) = triple w at hp
  rw [← Finset.prod_fiberwise Finset.univ original, ← hp]
  have h (k : Colour) : (∏ e with original e = k, w (σ (original e))) =
      w (σ k) ^ count original k := by
    rw [count, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun _ he => congrArg (w ∘ σ) (Finset.mem_filter.mp he).2
  simp [h, original_count, hu]
  ring

/-- Forget the two additional copies after identifying their original edges. -/
def repeatRowDifference : Option (Option (Edge 2)) → Edge 2
  | none => differenceEdge
  | some none => rowEdge
  | some (some e) => e

/-- The eighteen-factor wiring repeats one row edge and one difference edge. -/
def jointWiring : Option (Option (Edge 2)) → Vertex 2 × Vertex 2 :=
  wiring ∘ repeatRowDifference

theorem jointWiring_eq :
    jointWiring = double (double wiring rowEdge) (some differenceEdge) := by
  funext e
  rcases e with _ | (_ | e) <;> rfl

variable (H : Type*) [Fintype H] [Nonempty H]

/-- The simultaneous repetition measures the sixth power of the product. -/
theorem joint_gap :
    gap jointWiring H w = 605052 * triple w ^ 6 := by
  have hsurj : Function.Surjective repeatRowDifference := fun e => ⟨some (some e), rfl⟩
  have hprod (σ : Equiv.Perm Colour) :
      (∏ e, w (σ (original (repeatRowDifference e)))) = triple w ^ 6 := by
    rw [Fintype.prod_option, Fintype.prod_option]
    change w (σ difference) * (w (σ row) * (∏ e, w (σ (original e)))) = _
    rw [colour_product]
    have hp := (invariants_perm w σ).2.2
    rw [show w (σ difference) * (w (σ row) * (triple w ^ 5 * w (σ column))) =
      triple w ^ 5 * triple (w ∘ σ) by unfold triple; simp only [Function.comp_apply]; ring,
      hp, ← pow_succ]
  simp_rw [jointWiring, repeat_gap _ hsurj, hprod]
  norm_num [card_option, (sizes 2).2]
  ring

/-- The sixteen-factor gap, the column repetition and the simultaneous repetition. -/
def readings (w : Colour → ℚ) : ℚ × ℚ × ℚ :=
  (gap wiring H w, gap (double wiring columnEdge) H w, gap jointWiring H w)

theorem readings_eq :
    readings H w = (84 * triple w ^ 5 * total w,
      4116 * triple w ^ 5 * energy w, 605052 * triple w ^ 6) := by
  simp [readings, gap_eq, double_eq, original_column, joint_gap]

private theorem triple_eq (hw : triple w ≠ 0)
    (h₁ : triple w ^ 5 * energy w = triple z ^ 5 * energy z)
    (h₂ : triple w ^ 6 = triple z ^ 6) : triple w = triple z := by
  have hh : triple z ≠ 0 := fun h => pow_ne_zero 6 hw (by simpa [h] using h₂)
  have hs : triple w ^ 2 = triple z ^ 2 :=
    (show Odd (3 : ℕ) by decide).pow_injective (by simpa only [← pow_mul] using h₂)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  simp only [h, (show Odd (5 : ℕ) by decide).neg_pow, neg_mul] at h₁
  have hz₁ := pow_ne_zero 5 hh
  have he : -energy w = energy z := mul_left_cancel₀ hz₁ (by simpa only [mul_neg] using h₁)
  linarith [energy_pos w hw, energy_pos z hh]

/-- The three actual gaps identify the unordered weights, including when
the total vanishes. Any comparison mixture is allowed. -/
theorem readings_iff (hw : triple w ≠ 0) :
    readings H w = readings H z ↔ SameWeights w z := by
  rw [readings_eq, readings_eq, sameWeights_iff]
  have h84 : (84 : ℚ) ≠ 0 := by norm_num
  have h4116 : (4116 : ℚ) ≠ 0 := by norm_num
  have h605052 : (605052 : ℚ) ≠ 0 := by norm_num
  simp only [Prod.mk.injEq, mul_assoc (84 : ℚ), mul_assoc (4116 : ℚ), mul_right_inj' h84,
    mul_right_inj' h4116, mul_right_inj' h605052]
  constructor
  · rintro ⟨hs, he, h₆⟩
    have hp := triple_eq w z hw he h₆
    simp only [← hp] at hs he
    exact ⟨mul_left_cancel₀ (pow_ne_zero 5 hw) hs, mul_left_cancel₀ (pow_ne_zero 5 hw) he, hp⟩
  rintro ⟨hs, he, hp⟩
  rw [hs, he, hp]
  exact ⟨rfl, rfl, rfl⟩

end TDCSG.Physics.MixtureRecovery
