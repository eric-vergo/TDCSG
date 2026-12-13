/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FoldingOrbit
public import TDCSG.Supercritical.Necklace

/-!
# When overlapping charts agree in disk orbit

A shared point of two left charts folds to the upper necklace corner and
to a point off both polygons. This tests orbit agreement at a single input.
-/

@[expose] public section

open TDCSG.Supercritical TDCSG.Supercritical.Necklace Complex
open scoped Real goldenRatio

namespace TDCSG.Five.Label

local notation "P" => necklacePoint 5
local notation "Q" => (-(√5 : ℝ) : ℂ) * P

private theorem switch_eq : P + 2 * (dir 3 - dir 2) = Q := by
  have h := necklacePoint_first (n := 5) le_rfl
  rw [Function.iterate_one, rotation, leftCenter, Nat.cast_ofNat, exp_neg] at h
  change -1 + zeta⁻¹ * (P - -1) = -P at h
  have hz : zeta ≠ 0 := exp_ne_zero _
  field_simp at h
  change P + 2 * (zeta ^ 3 - zeta ^ 2) = Q
  have hs := zeta_sq_add_zeta_cube
  rw [Real.goldenRatio] at hs
  push_cast at hs
  linear_combination -2 * zeta ^ 2 * h + 2 * P * hs

private theorem corner_dist : dist P leftCenter = √5 - 1 :=
  (necklaceLeft_dist (n := 5) le_rfl ⟨0, rfl⟩).trans necklace_inner_five

private theorem scaled_dist (t : ℝ) (h : t ^ 2 = 5) :
    dist (t * P) leftCenter ^ 2 = 26 - 10 * √5 := by
  have hp : (P).re = 0 := by
    simp only [necklacePoint, mul_re, ofReal_im, I_re, mul_zero, zero_mul, sub_self]
  have hc := congrArg (· ^ 2) corner_dist
  simp only [dist_eq_norm, Complex.sq_norm, normSq_apply, sub_re, sub_im, leftCenter,
    neg_re, neg_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, hp] at hc ⊢
  linear_combination (P).im ^ 2 * h + 5 * hc + 5 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private theorem switch_bounds :
    dist Q leftCenter ≤ 2 ∧ dist P leftCenter < dist Q leftCenter ∧
      dist P leftCenter < dist (-Q) leftCenter := by
  have hs : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hq : dist Q leftCenter ^ 2 = 26 - 10 * √5 := by
    simpa using scaled_dist (-√5) (by rw [neg_sq, hs])
  have hn : dist (-Q) leftCenter ^ 2 = 26 - 10 * √5 := by
    simpa using scaled_dist (√5) hs
  have hl : 11 / 5 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hu : √5 < 9 / 4 := by nlinarith
  rw [corner_dist]
  exact ⟨by nlinarith, by nlinarith [dist_nonneg (x := Q) (y := leftCenter)],
    by nlinarith [dist_nonneg (x := -Q) (y := leftCenter)]⟩

private theorem inner_le_two : (Real.cos (π / (5 : ℕ)))⁻¹ ≤ 2 := by
  rw [necklace_inner_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem switch_missed {r : ℝ} (hr : 2 ≤ r) (hlt : r < necklaceRadius 5) :
    Q ∉ orbit 5 5 r r P := by
  rw [(necklace_orbit (n := 5) le_rfl (inner_le_two.trans hr) hlt).1]
  have h (x : ℂ) (hx : x ∈ necklaceLeft 5) : dist x leftCenter = dist P leftCenter :=
    (necklaceLeft_dist le_rfl hx).trans (necklace_inner_five.trans corner_dist.symm)
  rintro (hx | ⟨x, hx, he⟩)
  · exact switch_bounds.2.1.ne' (h _ hx)
  · have hh : -Q = x := by rw [← he, neg_neg]
    exact switch_bounds.2.2.ne' (hh.symm ▸ h x hx)

private def address (i : Fin 5) : Label := shallowCenter + basis i

private theorem address_eq (i : Fin 5) (x : ℂ) :
    foldChart (address i) x = x - 2 * (proj shallowCenter + dir i) - 1 := by
  simp [address, foldChart, weight_shallowCenter]
  ring

private theorem address_valid (k : ℕ) {r : ℝ} (i : Fin 5) (x : ℂ)
    (h : dist (foldChart (address i) x) leftCenter ≤ r) :
    FoldValid k r (address i) x := by
  refine ⟨.inl (by simp [address, weight_shallowCenter]), ?_, ?_⟩
  · simpa [address] using (shallow_neighbor k i).1
  rw [address_eq, dist_eq_norm, leftCenter, sub_neg_eq_add, sub_add_cancel] at h
  simpa [address] using h

/-- Two weight-two charts already witness failure of orbit agreement throughout
the covered range below the necklace threshold. -/
theorem foldChart_overlap_obstruction (k : ℕ) {r : ℝ} (hr : 2 ≤ r)
    (hlt : r < necklaceRadius 5) :
    ∃ a b x, weight a = 2 ∧ weight b = 2 ∧ FoldValid k r a x ∧ FoldValid k r b x ∧
      foldChart b x ∉ orbit 5 5 r r (foldChart a x) := by
  let x := 2 * (proj shallowCenter + dir 3) + 1 + P
  have ha : foldChart (address 3) x = P := by rw [address_eq]; unfold x; ring
  have hb : foldChart (address 2) x = Q := by rw [address_eq, ← switch_eq]; unfold x; ring
  refine ⟨address 3, address 2, x, by simp [address, weight_shallowCenter],
    by simp [address, weight_shallowCenter], address_valid k _ _ ?_, address_valid k _ _ ?_, ?_⟩
  · rw [ha, corner_dist, ← necklace_inner_five]
    exact inner_le_two.trans hr
  · rw [hb]
    exact switch_bounds.1.trans hr
  · rw [ha, hb]
    exact switch_missed hr hlt

theorem foldChart_same_orbit_iff (k : ℕ) {r : ℝ} (hr : 2 ≤ r) :
    (∀ a b x, FoldValid k r a x → FoldValid k r b x →
      foldChart b x ∈ orbit 5 5 r r (foldChart a x)) ↔ necklaceRadius 5 ≤ r := by
  refine ⟨fun h ↦ ?_, fun h _ _ _ ↦ foldChart_same_orbit h⟩
  by_contra! hlt
  obtain ⟨a, b, x, -, -, ha, hb, hn⟩ := foldChart_overlap_obstruction k hr hlt
  exact hn (h a b x ha hb)

/-- Complete coverage and orbit agreement on overlaps have one joint threshold. -/
theorem foldChart_cover_orbit_iff (k : ℕ) (r : ℝ) :
    ((∀ x, ∃ a, FoldValid k r a x) ∧
      ∀ a b x, FoldValid k r a x → FoldValid k r b x →
        foldChart b x ∈ orbit 5 5 r r (foldChart a x)) ↔ necklaceRadius 5 ≤ r := by
  rw [foldValid_iff]
  exact ⟨fun h ↦ (foldChart_same_orbit_iff k h.1).mp h.2,
    fun h ↦ ⟨two_lt_necklaceRadius_five.le.trans h, fun _ _ _ ↦ foldChart_same_orbit h⟩⟩

end TDCSG.Five.Label

end
