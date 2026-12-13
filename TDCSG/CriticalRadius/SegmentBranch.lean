/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ContactPatch
import TDCSG.CriticalRadius.AlgebraicContacts

/-!
# Branching of segments in a line-covered minimal strict set

At a transcendental radius, nonparallel segment directions require different
inward algebraic contacts. Opposite directions cannot share an inward contact
either. Three distinct directions at one point would require three algebraic
centers on a single circle, forcing algebraicity of the radius.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped InnerProductSpace Topology

namespace TDCSG.CriticalRadius

private theorem eq_neg_of_det_eq_zero_of_unit {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (hdet : determinant u v = 0) : v = -u := by
  let t := (v / u).re
  have him : (v / u).im = 0 := by
    rw [div_im, ← sub_div, show v.im * u.re - v.re * u.im = 0 by
      unfold determinant at hdet
      linarith, zero_div]
  have ht : (t : ℂ) = v / u := by simpa [t, him] using re_add_im (v / u)
  have hmul : t • u = v := by
    rw [real_smul, ht, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))]
  have habs : |t| = 1 := by simpa [norm_smul, hu, hv, Real.norm_eq_abs] using congrArg norm hmul
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at habs
    exact (hne (by simpa only [habs, one_smul] using hmul)).elim
  · rw [abs_of_nonpos h] at habs
    rw [show t = -1 by linarith] at hmul
    simpa only [neg_smul, one_smul] using hmul.symm

private theorem dist_sq_along_segment {z c u : ℂ} {r t : ℝ}
    (hu : ‖u‖ = 1) (hc : dist z c = r) (ht : 0 ≤ t) :
    dist (z + t • u) c ^ 2 = r ^ 2 + 2 * t * ⟪z - c, u⟫_ℝ + t ^ 2 := by
  rw [dist_eq_norm] at hc
  rw [dist_eq_norm, show z + t • u - c = z - c + t • u by abel, norm_add_sq_real, hc,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht, hu, mul_one]
  ring

private theorem mem_segment_along_direction {z u : ℂ} {L t : ℝ}
    (hL : 0 < L) (ht : 0 ≤ t) (htL : t ≤ L) : z + t • u ∈ segment ℝ z (z + L • u) := by
  rw [segment_eq_image']
  refine ⟨t / L, ⟨div_nonneg ht hL.le, (div_le_one hL).mpr htL⟩, ?_⟩
  simp only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hL.ne']

private theorem dist_along_unit_direction {z u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : 0 ≤ t) :
    dist (z + t • u) z = t := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, hu, mul_one]

private theorem eventual_dist_lt_of_inward_direction {z c v : ℂ} {r : ℝ}
    (hv : ‖v‖ = 1) (hc : dist z c = r) (hin : ⟪z - c, v⟫_ℝ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist (z + t • v) c < r := by
  have hr : 0 ≤ r := hc ▸ dist_nonneg
  filter_upwards [Ioo_mem_nhdsGT (show 0 < -2 * ⟪z - c, v⟫_ℝ by linarith)] with t ht
  rw [← sq_lt_sq₀ dist_nonneg hr, dist_sq_along_segment hv hc ht.1.le]
  have hneg : 2 * ⟪z - c, v⟫_ℝ + t < 0 := by linarith [ht.2]
  nlinarith only [mul_neg_of_pos_of_neg ht.1 hneg]

private theorem inner_neg_of_dist_le_along_direction {z c u : ℂ} {r t : ℝ}
    (hu : ‖u‖ = 1) (hc : dist z c = r) (ht : 0 < t)
    (hle : dist (z + t • u) c ≤ r) : ⟪z - c, u⟫_ℝ < 0 := by
  have hr : 0 ≤ r := hc ▸ dist_nonneg
  have hsq := (sq_le_sq₀ dist_nonneg hr).mpr hle
  rw [dist_sq_along_segment hu hc ht.le] at hsq
  by_contra! h
  nlinarith only [hsq, mul_nonneg ht.le h, pow_pos ht 2]

/-- A line-covered minimal strict set with three positive-length segments emanating
from one point in distinct unit directions has algebraic radius. The directions
may include an antipodal pair. -/
theorem IsMinimalStrictSet.isAlgebraic_radius_of_three_segment_directions
    {n : ℕ} {r a b d : ℝ} {K : Set ℂ} {z u v w : ℂ}
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hU : segment ℝ z (z + a • u) ⊆ K)
    (hV : segment ℝ z (z + b • v) ⊆ K)
    (hW : segment ℝ z (z + d • w) ⊆ K) :
    IsAlgebraic ℚ r := by
  classical
  by_contra hr
  let S : Set ℂ := {c | IsAlgebraic ℚ c ∧ dist z c = r}
  have hthree {c₁ c₂ c₃ : ℂ} (h₁ : c₁ ∈ S) (h₂ : c₂ ∈ S) (h₃ : c₃ ∈ S)
      (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) : False :=
    hr (isAlgebraic_radius_of_three_points h₁.1 h₂.1 h₃.1 h₁₂ h₁₃ h₂₃
      ((dist_comm _ _).trans h₁.2) ((dist_comm _ _).trans h₂.2) ((dist_comm _ _).trans h₃.2))
  have hS : S.Finite := by
    by_contra hS
    obtain ⟨c₁, h₁⟩ := (show S.Infinite from hS).nonempty
    obtain ⟨c₂, h₂, h₂₁⟩ := (show S.Infinite from hS).exists_notMem_finite (finite_singleton c₁)
    obtain ⟨c₃, h₃, h₃₁₂⟩ := (show S.Infinite from hS).exists_notMem_finite
      ((finite_singleton c₂).insert c₁)
    exact hthree h₁ h₂ h₃ (by simpa [ne_comm] using h₂₁) (by aesop) (by aesop)
  let A (u : ℂ) : Set ℂ := {c ∈ S | ⟪z - c, u⟫_ℝ < 0}
  let HasSegment (u : ℂ) := ‖u‖ = 1 ∧ ∃ L > (0 : ℝ), segment ℝ z (z + L • u) ⊆ K
  have hu' : HasSegment u := ⟨hu, a, ha, hU⟩
  have hv' : HasSegment v := ⟨hv, b, hb, hV⟩
  have hw' : HasSegment w := ⟨hw, d, hd, hW⟩
  obtain ⟨ε, hε, hlocal⟩ := hK.exists_pos_collinear_of_contact_implication hline z
  have hseparate {u v : ℂ} (hu : HasSegment u) (hv : HasSegment v)
      (hdet : determinant u v ≠ 0) : ∃ c ∈ A u, c ∉ A v := by
    apply not_subset_iff_exists_mem_notMem.mp
    intro hsub
    obtain ⟨hnu, L, hL, hU⟩ := hu
    obtain ⟨hnv, M, hM, hV⟩ := hv
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hL hε)
    have hAu : (A u).Finite := hS.subset fun _ hc ↦ hc.1
    have hin : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ c ∈ A u, dist (z + t • v) c < r :=
      hAu.eventually_all.mpr fun c hc ↦
        eventual_dist_lt_of_inward_direction hnv (hsub hc).1.2 (hsub hc).2
    obtain ⟨t, ⟨ht, ht'⟩, htcontact⟩ := (Filter.eventually_and.mpr
      ⟨Ioo_mem_nhdsGT (lt_min hM hε), hin⟩).exists
    have hcol := hlocal _ (hU (mem_segment_along_direction hL hs.le
      (hs'.le.trans (min_le_left _ _)))) _ (hV (mem_segment_along_direction hM ht.le
        (ht'.le.trans (min_le_left _ _)))) (by
          rw [dist_along_unit_direction hnu hs.le]
          exact hs'.trans_le (min_le_right _ _)) (by
          rw [dist_along_unit_direction hnv ht.le]
          exact ht'.trans_le (min_le_right _ _)) fun c hc hz hsc ↦
            htcontact c ⟨⟨hc, hz⟩, inner_neg_of_dist_le_along_direction hnu hz hs hsc⟩
    rw [add_sub_cancel_left, add_sub_cancel_left,
      show determinant (s • u) (t • v) = s * t * determinant u v by
        simp only [determinant, smul_re, smul_im]
        ring] at hcol
    exact mul_ne_zero (mul_ne_zero hs.ne' ht.ne') hdet hcol
  have hdistinct {u v : ℂ} (hu : HasSegment u) (hv : HasSegment v)
      (huv : u ≠ v) {c : ℂ} (hc : c ∈ A u) (hc' : c ∈ A v) : False := by
    by_cases he : determinant u v = 0
    · have hneg := eq_neg_of_det_eq_zero_of_unit hu.1 hv.1 huv he
      have h₁ := hc.2
      have h₂ := hc'.2
      change ⟪z - c, v⟫_ℝ < 0 at h₂
      rw [hneg, inner_neg_right] at h₂
      exact (not_lt_of_gt (neg_pos.mpr h₁)) h₂
    · have he' : determinant v u ≠ 0 := by
        rw [show determinant v u = -determinant u v by simp only [determinant]; ring]
        exact neg_ne_zero.mpr he
      obtain ⟨p, hp, hp'⟩ := hseparate hu hv he
      obtain ⟨q, hq, hq'⟩ := hseparate hv hu he'
      exact hthree hc.1 hp.1 hq.1 (fun h ↦ hp' (h ▸ hc'))
        (fun h ↦ hq' (h ▸ hc)) (fun h ↦ hp' (h.symm ▸ hq))
  have hex {u v w : ℂ} (hu : HasSegment u) (hv : HasSegment v) (hw : HasSegment w)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : (A u).Nonempty := by
    by_cases he : determinant u v = 0
    · have he' : determinant u w ≠ 0 := fun he' ↦ hvw
        ((eq_neg_of_det_eq_zero_of_unit hu.1 hv.1 huv he).trans
          (eq_neg_of_det_eq_zero_of_unit hu.1 hw.1 huw he').symm)
      obtain ⟨p, hp, -⟩ := hseparate hu hw he'
      exact ⟨p, hp⟩
    · obtain ⟨p, hp, -⟩ := hseparate hu hv he
      exact ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hex hu' hv' hw' huv huw hvw
  obtain ⟨q, hq⟩ := hex hv' hu' hw' huv.symm hvw huw
  obtain ⟨s, hs⟩ := hex hw' hu' hv' huw.symm hvw.symm huv
  exact hthree hp.1 hq.1 hs.1 (fun h ↦ hdistinct hu' hv' huv hp (h.symm ▸ hq))
    (fun h ↦ hdistinct hu' hw' huw hp (h.symm ▸ hs))
    (fun h ↦ hdistinct hv' hw' hvw hq (h.symm ▸ hs))

end TDCSG.CriticalRadius

end
