/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WindowPattern

/-!
# Relative density for the pentagonal lattice

For every ε > 0 the projections of weight-zero labels with internal norm below ε
are relatively dense in the physical plane.
-/

@[expose] public section

open Complex
open scoped goldenRatio

namespace TDCSG.Five

/-- Some fixed radius suffices to meet the set from every point in the plane. -/
def RelativelyDense (S : Set ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ∃ w ∈ S, ‖z - w‖ ≤ R

theorem RelativelyDense.mono {S T : Set ℂ} (h : RelativelyDense S) (hst : S ⊆ T) :
    RelativelyDense T := by
  obtain ⟨R, hr, h⟩ := h
  refine ⟨R, hr, fun z ↦ ?_⟩
  obtain ⟨w, hw, he⟩ := h z
  exact ⟨w, hst hw, he⟩

namespace Label

/-- Physical projections selected by an open disk around the internal origin. -/
def internalDisk (ε : ℝ) : Set ℂ :=
  {z | ∃ a : Label, weight a = 0 ∧ proj a = z ∧ ‖internal a‖ < ε}

private theorem internal_zsmul (n : ℤ) (a : Label) :
    internal (n • a) = (n : ℂ) * internal a := by
  simp [internal, Lattice.mode, Finset.mul_sum, mul_assoc]

/-- Round in the two directions a and T a. Their eigenvalues in the two planes
differ by 2φ − 1, so one rounding controls both errors independently of t. -/
private theorem round_line (a : Label) (ha : weight a = 0) (t : ℝ) :
    ∃ b : Label, weight b = 0 ∧ ‖(t : ℂ) * proj a - proj b‖ ≤ 5 * ‖proj a‖ ∧
      ‖internal b‖ ≤ ‖internal a‖ := by
  let n := ⌊t / (2 * φ - 1)⌋
  let m := ⌊(n : ℝ) * φ⌋
  have hd : 0 < 2 * φ - 1 := by linarith [Real.one_lt_goldenRatio]
  have hl : (n : ℝ) * (2 * φ - 1) ≤ t := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hu : t < ((n : ℝ) + 1) * (2 * φ - 1) := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  have hm : (m : ℝ) ≤ n * φ := Int.floor_le _
  have hm' : (n : ℝ) * φ < m + 1 := Int.lt_floor_add_one _
  refine ⟨m • a + n • goldenStep a, by
    rw [map_add, map_zsmul, map_zsmul, weight_goldenStep, ha, add_zero,
      smul_zero, smul_zero, add_zero], ?_, ?_⟩
  · rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, proj_goldenStep,
      show (t : ℂ) * proj a - ((m : ℂ) * proj a + n * (((φ : ℂ) - 1) * proj a)) =
        ((t - m - n * (φ - 1) : ℝ) : ℂ) * proj a by push_cast; ring,
      norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,
      by linarith [Real.goldenRatio_lt_two]⟩) (norm_nonneg _)
  · rw [internal_add, internal_zsmul, internal_zsmul, internal_goldenStep,
      show (m : ℂ) * internal a + n * (-(φ : ℂ) * internal a) =
        ((m - n * φ : ℝ) : ℂ) * internal a by push_cast; ring,
      norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem span_adjacent (z : ℂ) :
    ∃ s t : ℝ, z = (s : ℂ) * proj (goldenRoot 0 0) + (t : ℂ) * proj (goldenRoot 0 1) := by
  have hi : zeta.im ≠ 0 := by
    intro h
    have he := conj_eq_iff_im.mpr h
    rw [conj_zeta] at he
    have h41 : (4 : ℕ) = 1 := isPrimitiveRoot_zeta.pow_inj (by decide) (by decide)
      (he.trans (pow_one _).symm)
    contradiction
  have hc : 1 - zeta ≠ 0 := norm_ne_zero_iff.mp shortChord_pos.ne'
  let w := z / (1 - zeta)
  let t := w.im / zeta.im
  have he : w = ((w.re - t * zeta.re : ℝ) : ℂ) + (t : ℂ) * zeta := by
    apply Complex.ext <;> simp [t, hi]
  refine ⟨w.re - t * zeta.re, t, ?_⟩
  rw [proj_goldenRoot, proj_goldenRoot, pow_zero, dir_zero, show dir 1 = zeta by simp [dir]]
  calc
    z = w * (1 - zeta) := (div_mul_cancel₀ _ hc).symm
    _ = _ := by conv_lhs => rw [he]
                ring

private theorem bounded_rounding :
    ∃ R B : ℝ, 0 < R ∧ ∀ z : ℂ, ∃ a : Label, weight a = 0 ∧ ‖z - proj a‖ ≤ R ∧
      ‖internal a‖ ≤ B := by
  let u := goldenRoot 0 0
  let v := goldenRoot 0 1
  refine ⟨5 * ‖proj u‖ + 5 * ‖proj v‖ + 1, ‖internal u‖ + ‖internal v‖,
    by positivity, fun z ↦ ?_⟩
  obtain ⟨s, t, rfl⟩ := span_adjacent z
  obtain ⟨a, ha, hpa, hia⟩ := round_line u (weight_goldenRoot _ _) s
  obtain ⟨b, hb, hpb, hib⟩ := round_line v (weight_goldenRoot _ _) t
  refine ⟨a + b, by rw [map_add, ha, hb, add_zero], ?_, ?_⟩
  · rw [map_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hpa hpb).trans (le_add_of_nonneg_right zero_le_one))
  · rw [internal_add]
    exact (norm_add_le _ _).trans (add_le_add hia hib)

/-- Inverse golden steps expand the covering radius while shrinking the internal error. -/
theorem relativelyDense_internalDisk {ε : ℝ} (hε : 0 < ε) :
    RelativelyDense (internalDisk ε) := by
  obtain ⟨R, B, hr, h⟩ := bounded_rounding
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / ε) Real.one_lt_goldenRatio
  let c := ((φ : ℂ) - 1) ^ k
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (pow_ne_zero _ (by
    exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne'))
  refine ⟨R / ‖c‖, div_pos hr hc, fun z ↦ ?_⟩
  obtain ⟨a, ha, hp, hi⟩ := h (c * z)
  obtain ⟨b, hb, he, -, hi'⟩ := golden_preimage k ha
  refine ⟨proj b, ⟨b, hb, rfl, ?_⟩, ?_⟩
  · apply lt_of_mul_lt_mul_right _ (pow_pos Real.goldenRatio_pos k).le
    rw [← hi', mul_comm ε]
    exact hi.trans_lt ((div_lt_iff₀ hε).mp hk)
  · rw [le_div_iff₀ hc, mul_comm, ← norm_mul, mul_sub]
    have he' : c * proj b = proj a := (proj_goldenStep_iterate k b).symm.trans (congrArg proj he)
    rwa [he']

end Label

end TDCSG.Five

end
