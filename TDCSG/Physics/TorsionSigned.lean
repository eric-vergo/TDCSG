/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionSignedDouble
import Mathlib.Tactic.FieldSimp

/-!
# The exact cost of a signed detector

All three weights are needed. With nonzero total, sixteen entries
suffice. At zero total a fixed repeated edge gives the optimum seventeen.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionSigned

open Fintype TorsionGraph Tetrahedron.Colour
open Tetrahedron (Colour State projection)

universe u

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (d : E → V × V) (H : Type*) [Fintype H] (w : Colour → ℚ)

/-- A missing coefficient ties on every graph, regardless of signs. -/
theorem missing_gap (hw : triple w = 0) : gap d H w = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, w k = 0 := by
    simp only [triple, mul_eq_zero] at hw
    rcases hw with (h | h) | h
    · exact ⟨row, h⟩
    · exact ⟨column, h⟩
    · exact ⟨difference, h⟩
  exact sub_eq_zero.mpr (missing w H _ _ d (by simp [ZMod.card]) ⟨k, hk⟩)

variable [Nonempty H]

private theorem coeff_unit (t : E → Colour) (A : Type*) [AddCommGroup A]
    [Fintype A] [DecidableEq A] :
    contraction (colour d t) (projection A H) = contraction (colour d t) (projection A Unit) := by
  rw [contraction_eq, contraction_eq]
  have ha : (card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [card_unit, Nat.cast_one, mul_one]
  rw [zpow_sub₀ (by positivity), zpow_sub₀ (by positivity)]
  simp only [zpow_natCast, mul_pow, one_pow, inv_pow]
  field_simp

/-- Normalization makes every signed gap independent of positive replication. -/
theorem gap_unit : gap d H w = gap d Unit w := by
  classical
  rw [expansion, expansion]
  apply Finset.sum_congr rfl
  intro t _
  rw [coeff, coeff, coeff_unit d H, coeff_unit d H]

/-- Every separating moment of degree sixteen has the same dependence
on the three weights, with a coefficient given by the all-ones detector. -/
theorem sixteen_iff (he : card E = 16) :
    gap d H w ≠ 0 ↔ gap d H 1 ≠ 0 ∧ triple w ≠ 0 ∧ total w ≠ 0 := by
  rw [factor d H w he]
  simp [mul_eq_zero, and_assoc]

theorem wiring_gap : gap wiring H 1 ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (blend_sharp 1 H (by intro; exact zero_lt_one)).2)

/-- The doubling graph detects every signed triple of nonzero product and total. -/
theorem wiring_iff : gap wiring H w ≠ 0 ↔ triple w ≠ 0 ∧ total w ≠ 0 := by
  rw [sixteen_iff wiring H w (sharp H).1, and_iff_right (wiring_gap H)]

/-- Zero total forces at least seventeen entries, even with arbitrary wiring. -/
theorem seventeen (hz : total w = 0) (hg : gap d H w ≠ 0) : 17 ≤ card E := by
  have he := blend_sixteen d w H (Ne.symm (sub_ne_zero.mp hg))
  by_contra! h
  exact ((sixteen_iff d H w (by omega)).mp hg).2.2 hz

variable [DecidableEq E]

/-- For a fixed edge all zero-total gaps factor through the same coefficient. -/
theorem fixed_factor (he : card E = 16) (hz : total w = 0) (j : E) :
    gap (double d j) H w = 49 * excess d H j * triple w ^ 5 * energy w / 6 := by
  rw [double_gap d j H w he, marked_factor d H w he hz]
  ring

omit [DecidableEq E] in
/-- Sum the gaps from repeating each of the sixteen entries in turn. -/
theorem sum_double (he : card E = 16) (hz : total w = 0) :
    ∑ j, gap (double d j) H w = 49 * gap d H 1 * triple w ^ 5 * energy w / 3 := by
  classical
  simp_rw [fixed_factor d H w he hz, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_excess d H he]
  ring

private theorem energy_pos (hw : triple w ≠ 0) : 0 < energy w := by
  have hr : w row ≠ 0 := by
    intro h
    exact hw (by simp [triple, h])
  unfold energy
  positivity

omit [DecidableEq E] [Nonempty H] in
/-- One repeated edge suffices simultaneously for all nonzero-product
zero-total weights and all positive replica counts. -/
theorem fixed_duplicate (he : card E = 16) (hg : gap d Unit 1 ≠ 0) :
    ∃ j : E, ∀ (L : Type u) [Fintype L] [Nonempty L] (z : Colour → ℚ),
      triple z ≠ 0 → total z = 0 → gap (double d j) L z ≠ 0 := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_excess d Unit he).trans_ne (mul_ne_zero (by norm_num) hg))
  refine ⟨j, fun L _ _ z hw hz => ?_⟩
  rw [gap_unit, fixed_factor d Unit z he hz]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hj)
    (pow_ne_zero _ hw)) (energy_pos z hw).ne') (by norm_num)

/-- A fixed seventeen-entry wiring achieves the zero-total lower bound. -/
theorem sharp_seventeen :
    card (Option (DoublingTensor.Edge 2)) = 17 ∧
    ∃ j : DoublingTensor.Edge 2, ∀ (L : Type u) [Fintype L] [Nonempty L] (z : Colour → ℚ),
      triple z ≠ 0 → total z = 0 → gap (double wiring j) L z ≠ 0 := by
  exact ⟨by rw [card_option, (sharp Unit).1],
    fixed_duplicate wiring (sharp Unit).1 (wiring_gap Unit)⟩

end TDCSG.Physics.TorsionSigned
