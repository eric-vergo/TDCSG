/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalDichotomy

/-!
# Enlarging a disk along a segment

First extend a segment a small distance at both ends and then enlarge a disk by
a sufficiently small amount. The part of the extended segment inside the larger
disk lies within the same distance along the line of the original intersection.
-/

public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

private theorem exists_gt_of_compact_sublevel {f : ℝ → ℝ} {R ε : ℝ} {S : Set ℝ}
    (hf : Continuous f) (hS : IsCompact S) (hε : 0 < ε) :
    ∃ s > R, ∀ y ∈ S, f y ≤ s → y ∈ thickening ε {z ∈ S | f z ≤ R} := by
  let T := {z ∈ S | f z ≤ R}
  let B := S \ thickening ε T
  rcases B.eq_empty_or_nonempty with h | h
  · refine ⟨R + 1, lt_add_one _, fun y hy _ ↦ ?_⟩
    exact not_not.mp fun hne ↦ notMem_empty y (h.subset ⟨hy, hne⟩)
  have hB : IsCompact B := hS.diff isOpen_thickening
  obtain ⟨w, hw, hmin⟩ := hB.exists_isMinOn h hf.continuousOn
  have hR : R < f w := lt_of_not_ge fun hle ↦
    hw.2 (self_subset_thickening hε T ⟨hw.1, hle⟩)
  obtain ⟨s, hs, hs'⟩ := exists_between hR
  exact ⟨s, hs, fun y hy hle ↦ not_not.mp fun hne ↦
    hs'.not_ge ((hmin (show y ∈ B from ⟨hy, hne⟩)).trans hle)⟩

private theorem exists_pos_interval_contact_of_le {f : ℝ → ℝ} {R a b : ℝ}
    (hf : Continuous f) (hab : a ≤ b) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ s > R,
      ∀ x ∈ Icc a b, ∀ y : ℝ, dist y x ≤ ε → f y ≤ s →
        ∃ z ∈ Icc a b, f z ≤ R ∧ dist y z ≤ ε := by
  have hend (e : ℝ) : ∃ δ > (0 : ℝ), ∃ s > R, ∀ y, dist y e < δ → f y ≤ s → f e ≤ R := by
    rcases le_or_gt (f e) R with h | h
    · exact ⟨1, zero_lt_one, R + 1, lt_add_one _, fun _ _ _ ↦ h⟩
    obtain ⟨s, hs, hs'⟩ := exists_between h
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf) e hs'
    exact ⟨δ, hδ, s, hs, fun _ hy hle ↦ False.elim ((hball hy : s < _).not_ge hle)⟩
  obtain ⟨δ, hδ, u, hu, hleft⟩ := hend a
  obtain ⟨η, hη, v, hv, hright⟩ := hend b
  refine ⟨min δ η, lt_min hδ hη, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hsub⟩ := exists_gt_of_compact_sublevel (R := R) hf
    (isCompact_Icc (a := a) (b := b)) hε.1
  refine ⟨min s (min u v), lt_min hs (lt_min hu hv), fun x hx y hy hfy ↦ ?_⟩
  obtain ⟨hs', huv⟩ := le_min_iff.mp hfy
  rcases lt_or_ge y a with hya | hya
  · have hdist : dist y a ≤ ε := (Real.dist_le_of_mem_uIcc left_mem_uIcc
      (mem_uIcc_of_le hya.le hx.1)).trans hy
    exact ⟨a, left_mem_Icc.mpr hab,
      hleft y (hdist.trans_lt (lt_min_iff.mp hε.2).1) (le_min_iff.mp huv).1, hdist⟩
  rcases lt_or_ge b y with hyb | hyb
  · have hdist : dist y b ≤ ε := (Real.dist_le_of_mem_uIcc left_mem_uIcc
      (mem_uIcc_of_ge hx.2 hyb.le)).trans hy
    exact ⟨b, right_mem_Icc.mpr hab,
      hright y (hdist.trans_lt (lt_min_iff.mp hε.2).2) (le_min_iff.mp huv).2, hdist⟩
  obtain ⟨z, ⟨hz, hR⟩, hdist⟩ := mem_thickening_iff.mp (hsub y ⟨hya, hyb⟩ hs')
  exact ⟨z, hz, hR, hdist.le⟩

/-- After a small extension of a segment in its own direction, one can enlarge the
disk so that every point of the new intersection is a shift of the same size or
smaller from a point of the original intersection. -/
theorem exists_pos_segment_contact_of_le {a b d c : ℂ} {R : ℝ}
    (hd : d ≠ 0) (hab : ((b - a) / d).im = 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ s > R,
      ∀ x ∈ segment ℝ a b, ∀ t : ℝ, |t| ≤ ε → dist (x + t • d) c ≤ s →
        ∃ z ∈ segment ℝ a b, dist z c ≤ R ∧ ∃ u : ℝ, |u| ≤ ε ∧ x + t • d = z + u • d := by
  let L := ((b - a) / d).re
  let g : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap a (a + d)
  have hg (t : ℝ) : g t = a + t • d := by
    simp only [g, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have hgL : g L = b := by
    have hL : (L : ℂ) = (b - a) / d := by simpa [hab] using re_add_im ((b - a) / d)
    rw [hg, real_smul, hL, div_mul_cancel₀ _ hd, add_sub_cancel]
  have hseg : segment ℝ a b = g '' Icc (min 0 L) (max 0 L) := by
    rw [Icc_min_max, ← segment_eq_uIcc, image_segment, hgL, hg, zero_smul, add_zero]
  have hf : Continuous (fun t ↦ dist (g t) c) :=
    AffineMap.lineMap_continuous.dist continuous_const
  obtain ⟨δ, hδ, hnear⟩ := exists_pos_interval_contact_of_le (R := R) hf
    (show min 0 L ≤ max 0 L from min_le_max)
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hhit⟩ := hnear ε hε
  rw [hseg]
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ t ht hle
  have hsum : g (x + t) = g x + t • d := by rw [hg, hg, add_smul, add_assoc]
  obtain ⟨z, hz, hzc, hdist⟩ := hhit x hx (x + t)
    (by rwa [Real.dist_eq, add_sub_cancel_left]) (by simpa only [hsum] using hle)
  exact ⟨g z, mem_image_of_mem _ hz, hzc, x + t - z, Real.dist_eq _ _ ▸ hdist, by
    rw [← hsum, hg, hg, sub_smul]
    abel⟩

end TDCSG.CriticalRadius

end
