/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionClass
import TDCSG.CriticalRadius.MandatoryPoints
import TDCSG.CriticalRadius.MinimalSegments
import TDCSG.Family.FrameReturnTube
import Mathlib.Analysis.Convex.Between

/-!
# At most four minimal strict sets per direction class

Every minimal strict set in a direction class is covered by finitely many
segments. At a transcendental critical radius it approaches one of four points
from inside the corresponding disk. Two minimal sets approaching the same
point from inside the same disk share a segment and hence coincide.
-/

public section

open Complex Filter Metric Set TDCSG.Family
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K L : Set ℂ} {z d V : ℂ}

private theorem exists_segment_to_infinite_strictOrbit
    (hK : IsMinimalStrictSet n r K) (hline : CoveredByLines K)
    (hz : z ∈ closure (K ∩ ball d r)) :
    ∃ x ∈ ball d r, (strictOrbit n r x).Infinite ∧ segment ℝ z x ⊆ K := by
  obtain ⟨T, hT⟩ := hK.exists_segmentUnion_of_coveredByLines hline
  -- Close enough to z, any segment containing the chosen point contains z as well.
  have hnear : ∀ᶠ x in 𝓝 z, ∀ e ∈ T, x ∈ segment ℝ e.1 e.2 → z ∈ segment ℝ e.1 e.2 := by
    refine T.eventually_all.mpr fun e _ ↦ ?_
    by_cases he : z ∈ segment ℝ e.1 e.2
    · exact Eventually.of_forall fun _ _ ↦ he
    have hc : IsClosed (segment ℝ e.1 e.2) := by
      rw [segment_eq_image']
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    filter_upwards [hc.isOpen_compl.eventually_mem he] with x hx
    exact fun h ↦ (hx h).elim
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨y, ⟨hy, hyd⟩, hzy⟩ := Metric.mem_closure_iff.mp hz ε hε
  obtain ⟨p, hp, hpinf⟩ := hK.exists_infinite
  have hne : (closure (strictOrbit n r p) ∩ (ball d r ∩ ball z ε)).Nonempty :=
    ⟨y, (hK.dense p hp hpinf).symm.subset hy, hyd, mem_ball.mpr (by rwa [dist_comm])⟩
  obtain ⟨x, hx, hxd, hxz⟩ :=
    (closure_inter_open_nonempty_iff (isOpen_ball.inter isOpen_ball)).mp hne
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hT.subset (hK.invariant _ hp hx))
  refine ⟨x, hxd, (strictOrbit_eq_of_mem hx).symm ▸ hpinf, ?_⟩
  exact ((convex_segment _ _).segment_subset (hε' hxz e he hxe) hxe).trans
    (fun _ h ↦ hT.symm.subset (mem_iUnion₂.mpr ⟨e, he, h⟩))

/-- Two line-covered minimal strict sets approaching a common boundary point
from the inside agree if that point has a direction of short shifts. -/
theorem IsMinimalStrictSet.eq_of_mem_closure_inter_ball
    (hK : IsMinimalStrictSet n r K) (hL : IsMinimalStrictSet n r L)
    (hlineK : CoveredByLines K) (hlineL : CoveredByLines L) (hV : HasShiftDirection n r z V)
    (hd : dist z d = r) (hzK : z ∈ closure (K ∩ ball d r)) (hzL : z ∈ closure (L ∩ ball d r)) :
    K = L := by
  obtain ⟨x, hx, hxi, hxK⟩ := exists_segment_to_infinite_strictOrbit hK hlineK hzK
  obtain ⟨y, hy, hyi, hyL⟩ := exists_segment_to_infinite_strictOrbit hL hlineL hzL
  have hmul (p : ℂ) (hp : ((p - z) / V).im = 0) : ∃ t : ℝ, p = t • V +ᵥ z := by
    have he : (((p - z) / V).re : ℂ) = (p - z) / V := by
      simpa [hp] using re_add_im ((p - z) / V)
    refine ⟨((p - z) / V).re, ?_⟩
    rw [vadd_eq_add, real_smul, he, div_mul_cancel₀ _ (norm_ne_zero_iff.mp
      (hV.1.trans_ne one_ne_zero)), sub_add_cancel]
  have hcol : Collinear ℝ ({z, x, y} : Set ℂ) := by
    refine (collinear_iff_of_mem (mem_insert z _)).mpr ⟨V, ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact hmul _ (hK.im_div_eq_zero_of_segment hlineK hV hxK)
    · exact hmul _ (hL.im_div_eq_zero_of_segment hlineL hV hyL)
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact (hK.dense x (hxK (right_mem_segment ℝ _ _)) hxi).symm.trans
      (hL.dense x (hyL h.mem_segment) hxi)
  · exact (hK.dense y (hxK h.symm.mem_segment) hyi).symm.trans
      (hL.dense y (hyL (right_mem_segment ℝ _ _)) hyi)
  · have hz : z ∈ ball d r := (convex_ball d r).segment_subset hy hx h.mem_segment
    exact (hd.not_lt (mem_ball.mp hz)).elim

local notation "R" => criticalRadius n

/-- At a transcendental critical radius at most four minimal strict sets lie in
a single direction class, independently of the order. -/
theorem encard_minimalStrictSet_subset_directionClass_le_four (htr : Transcendental ℚ R)
    (V : ℂ) (h : ℝ) : {K | IsMinimalStrictSet n R K ∧ K ⊆ directionClass n V h}.encard ≤ 4 := by
  let S := {K | IsMinimalStrictSet n R K ∧ K ⊆ directionClass n V h}
  rcases S.eq_empty_or_nonempty with hempty | ⟨K₀, hK₀, hsub₀⟩
  · change S.encard ≤ 4
    simp [hempty]
  obtain ⟨x, hx, -⟩ := hK₀.exists_infinite
  obtain ⟨α, hα⟩ := hsub₀ hx
  obtain ⟨c, d, hhit⟩ := exists_four_contacts_of_shiftDirection htr hα.norm hα.algebraic h
  have hcontact (K : Set ℂ) (hK : K ∈ S) : ∃ i, CoveredByLines K ∧
      dist (c i) (d i) = R ∧ c i ∈ closure (K ∩ ball (d i) R) := by
    obtain ⟨hmin, hsub⟩ := hK
    obtain ⟨y, hy, -, hfree⟩ := hmin.exists_boundary_free (S := ∅) countable_empty
    obtain ⟨β, hβ⟩ := hsub hy
    have he := strictOrbit_eq_orbit_of_disjoint_diskBoundary hmin.order_ne_zero hfree
    have hdense : closure (orbit n n R R y) = K :=
      he ▸ hmin.dense y hy (he.symm ▸ hβ.infinite)
    obtain ⟨i, hd, hdist, hi⟩ := hhit y β hβ.pow hβ.infinite hβ.dir hβ.height
    refine ⟨i, hdense ▸ coveredByLines_closure_orbit_of_not_hasSmallFrameBasis
      hβ.infinite hβ.dir.not_hasSmallFrameBasis, hdist, closure_mono ?_ hi⟩
    rintro w ⟨hw, hball⟩
    refine ⟨hdense.subset (subset_closure hw), mem_ball.mpr ((mem_closedBall.mp hball).lt_of_ne ?_)⟩
    exact fun heq ↦ disjoint_left.mp hfree hw
      (mem_diskBoundary_iff.mpr ⟨d i, hd, mem_sphere.mpr heq⟩)
  choose! i hline hdist hlim using hcontact
  have hinj : InjOn i S := by
    intro K hK L hL he
    have hz := hlim K hK
    obtain ⟨β, hβ⟩ := hK.2 (closure_minimal inter_subset_left hK.1.compact.isClosed hz)
    refine hK.1.eq_of_mem_closure_inter_ball hL.1 (hline K hK) (hline L hL) hβ.dir
      (hdist K hK) hz ?_
    rw [he]
    exact hlim L hL
  refine (encard_le_encard_of_injOn (mapsTo_univ _ _) hinj).trans ?_
  simp [encard_univ, ENat.card_eq_coe_fintype_card]

end TDCSG.CriticalRadius

end
