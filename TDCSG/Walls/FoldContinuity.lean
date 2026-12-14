/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Local continuity of one-site plane encodings

A continuous injection on a closed disk covers the open ball about the image
of its centre up to the closest image of a rim point. In particular, a null
plane image excludes continuity on every nonempty open patch of injectivity.
-/

@[expose] public section

open Function MeasureTheory Metric Set

namespace TDCSG

/-- The antipodal ratio of a continuous square root would take just two values
on the rim. Exchanging the antipodes inverts the ratio. -/
private theorem not_odd_on_sphere_of_ne_zero {g : ℂ → ℂ} (hg : Continuous g)
    (hzero : ∀ z, g z ≠ 0) (hodd : ∀ z ∈ sphere (0 : ℂ) 2, g (-z) = -g z) :
    False := by
  have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have hsc : IsSimplyConnected (univ : Set ℂ) := inferInstanceAs (SimplyConnectedSpace _)
  obtain ⟨h, hh, hsq⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_univ
    hg.continuousOn (by simpa using hzero) (n := 2) (by decide)
  have hhzero (z : ℂ) : h z ≠ 0 := fun hz ↦ hzero z (by simpa [hz] using (hsq z).symm)
  let q (z : ℂ) := h (-z) / h z
  have hq : Continuous q := (continuousOn_univ.mp hh).comp continuous_neg |>.div
    (continuousOn_univ.mp hh) hhzero
  have hqsq (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 2) : q z ^ 2 = -1 := by
    dsimp only [q]
    rw [div_pow, hsq, hsq, hodd z hz, neg_div, div_self (hzero z)]
  have hvalues : MapsTo q (sphere (0 : ℂ) 2) {Complex.I, -Complex.I} := by
    intro z hz
    simpa only [mem_insert_iff, mem_singleton_iff] using
      eq_or_eq_neg_of_sq_eq_sq (q z) Complex.I ((hqsq z hz).trans Complex.I_sq.symm)
  have hdisc : IsDiscrete ({Complex.I, -Complex.I} : Set ℂ) :=
    (finite_singleton _ |>.insert _).isDiscrete
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hconn : IsPreconnected (sphere (0 : ℂ) 2) :=
    (isConnected_sphere hrank 0 (by norm_num : (0 : ℝ) ≤ 2)).isPreconnected
  have htwo : (2 : ℂ) ∈ sphere (0 : ℂ) 2 := by simp
  have hneg : -(2 : ℂ) ∈ sphere (0 : ℂ) 2 := by simp
  have heq := hconn.constant_of_mapsTo hdisc hq.continuousOn hvalues hneg htwo
  have hinv : q (-2) * q 2 = 1 := by
    simp [q, hhzero]
  rw [heq, ← pow_two, hqsq _ htwo] at hinv
  norm_num at hinv

/-- The pointwise separation condition on the unit rim is sufficient for an
image point to have a preimage in the open unit disk. -/
private theorem mem_image_ball_of_dist_lt_unit_rim {F : ℂ → ℂ} {y : ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (closedBall 0 1))
    (hy : ∀ z ∈ sphere (0 : ℂ) 1, dist y (F 0) < dist (F 0) (F z)) :
    y ∈ F '' ball 0 1 := by
  by_contra hyImage
  have hyClosed : y ∉ F '' closedBall 0 1 := by
    rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hz
    rcases hz.lt_or_eq with hlt | heq
    · exact hyImage ⟨z, by simpa [mem_ball] using hlt, rfl⟩
    · exact (hy z (by simpa [mem_sphere] using heq)).ne (dist_comm _ _)
  -- Sample the unit disk, then move the second sample from zero to the antipode.
  -- The term involving y vanishes before the second sample starts to move.
  let u (z : ℂ) := (max (1 / 2 : ℝ) ‖z‖)⁻¹ • z
  let b (z : ℂ) := min 1 (max 0 (‖z‖ - 1))
  let w (z : ℂ) := min 1 (max 0 (2 - 2 * ‖z‖))
  let g (z : ℂ) := F (u z) - F (-b z • u z) - w z • (y - F 0)
  have hmax (z : ℂ) : 0 < max (1 / 2 : ℝ) ‖z‖ :=
    lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have huNorm (z : ℂ) : ‖u z‖ = ‖z‖ / max (1 / 2 : ℝ) ‖z‖ := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hmax z))]
    exact (div_eq_inv_mul _ _).symm
  have hu (z : ℂ) : u z ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, huNorm, div_le_one (hmax z)]
    exact le_max_right ..
  have hb₀ (z : ℂ) : 0 ≤ b z := le_min zero_le_one (le_max_left ..)
  have hb₁ (z : ℂ) : b z ≤ 1 := min_le_left ..
  have hu' (z : ℂ) : -b z • u z ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (hb₀ z)]
    have hn : ‖u z‖ ≤ 1 := by simpa [mem_closedBall] using hu z
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb₁ z)).trans hn
  have hucont : Continuous u :=
    ((continuous_const.max continuous_norm).inv₀ fun z ↦ (hmax z).ne').smul continuous_id
  have hbcont : Continuous b := by dsimp [b]; fun_prop
  have hwcont : Continuous w := by dsimp [w]; fun_prop
  have hg : Continuous g :=
    ((hF.comp_continuous hucont hu).sub (hF.comp_continuous (hbcont.neg.smul hucont) hu')).sub
      (hwcont.smul continuous_const)
  have huRim (z : ℂ) (hz : (1 / 2 : ℝ) ≤ ‖z‖) : u z ∈ sphere 0 1 := by
    have hn : ‖z‖ ≠ 0 := by linarith
    rw [mem_sphere, dist_zero_right, huNorm, max_eq_right hz, div_self hn]
  have hg₀ (z : ℂ) : g z ≠ 0 := by
    by_cases hsmall : ‖z‖ ≤ 1 / 2
    · have hbz : b z = 0 := by simp [b, max_eq_left (by linarith : ‖z‖ - 1 ≤ 0)]
      have hwz : w z = 1 := by
        exact min_eq_left (le_trans (by linarith) (le_max_right ..))
      simpa [g, hbz, hwz, sub_sub_sub_cancel_right, sub_ne_zero] using
        (fun h : F (u z) = y ↦ hyClosed ⟨u z, hu z, h⟩)
    by_cases hmid : ‖z‖ ≤ 1
    · have hbz : b z = 0 := by simp [b, max_eq_left (sub_nonpos.mpr hmid)]
      have hbound := hy (u z) (huRim z (le_of_not_ge hsmall))
      rw [dist_comm (F 0) (F (u z)), dist_eq_norm, dist_eq_norm] at hbound
      intro he
      have he' : F (u z) - F 0 = w z • (y - F 0) := by
        simpa [g, hbz, sub_eq_zero] using he
      have hw₀ : 0 ≤ w z := le_min zero_le_one (le_max_left ..)
      have hw₁ : w z ≤ 1 := min_le_left ..
      rw [he', norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₀] at hbound
      exact (not_lt_of_ge (mul_le_of_le_one_left (norm_nonneg _) hw₁)) hbound
    · have hwz : w z = 0 := by simp [w, max_eq_left (by linarith : 2 - 2 * ‖z‖ ≤ 0)]
      have hu0 : u z ≠ 0 := by
        intro he
        have hn : ‖u z‖ = 1 := by
          simpa [mem_sphere] using huRim z (by linarith)
        simp [he] at hn
      intro he
      have he' : u z = -b z • u z := hi (hu z) (hu' z) (by simpa [g, hwz, sub_eq_zero] using he)
      have he'' : (1 + b z) • u z = 0 := by
        rw [add_smul, one_smul, add_eq_zero_iff_eq_neg, ← neg_smul]
        exact he'
      exact hu0 ((smul_eq_zero.mp he'').resolve_left (by linarith [hb₀ z]))
  apply not_odd_on_sphere_of_ne_zero hg hg₀
  intro z hz
  have hn : ‖z‖ = 2 := by simpa [mem_sphere] using hz
  simp only [g, u, b, w, norm_neg, hn]
  rw [show max (1 / 2 : ℝ) 2 = 2 by norm_num,
    show min (1 : ℝ) (max 0 (2 - 1)) = 1 by norm_num,
    show min (1 : ℝ) (max 0 (2 - 2 * 2)) = 0 by norm_num]
  simpa only [smul_neg, neg_smul, one_smul, neg_neg, zero_smul, sub_zero] using
    (neg_sub (F ((2 : ℝ)⁻¹ • z)) (F (-((2 : ℝ)⁻¹ • z)))).symm

/-- A continuous injection on a positive-radius closed disk covers the open ball
about the image of the centre with radius equal to the distance to the image of the rim.
The preimages lie in the open disk. -/
theorem ball_infDist_image_sphere_subset_image_ball {F : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : ContinuousOn F (closedBall c r)) (hi : InjOn F (closedBall c r)) :
    0 < infDist (F c) (F '' sphere c r) ∧
      ball (F c) (infDist (F c) (F '' sphere c r)) ⊆ F '' ball c r := by
  have hcompact := (isCompact_sphere c r).image_of_continuousOn (hF.mono sphere_subset_closedBall)
  have hnonempty := (NormedSpace.sphere_nonempty.mpr hr.le : (sphere c r).Nonempty).image F
  have hmiss : F c ∉ F '' sphere c r := by
    rintro ⟨z, hz, he⟩
    have hzc := hi (sphere_subset_closedBall hz) (mem_closedBall_self hr.le) he
    subst z
    exact hr.ne' (by simpa [mem_sphere] using hz.symm)
  refine ⟨(hcompact.isClosed.notMem_iff_infDist_pos hnonempty).mp hmiss, ?_⟩
  intro y hy
  let T (z : ℂ) := c + r • z
  have hTdist (z : ℂ) : dist (T z) c = r * ‖z‖ := by
    simp [T, dist_eq_norm, Real.norm_eq_abs, abs_of_pos hr]
  have hTclosed : MapsTo T (closedBall 0 1) (closedBall c r) := by
    intro z hz
    rw [mem_closedBall, hTdist]
    have hz' : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    exact (mul_le_mul_of_nonneg_left hz' hr.le).trans_eq (mul_one r)
  have hTinj : Injective T := fun _ _ he ↦ smul_right_injective ℂ hr.ne' (add_left_cancel he)
  have hTcont : Continuous T := by dsimp [T]; fun_prop
  have hy' : y ∈ (F ∘ T) '' ball 0 1 := by
    apply mem_image_ball_of_dist_lt_unit_rim (hF.comp hTcont.continuousOn hTclosed)
      (hi.comp hTinj.injOn hTclosed)
    intro z hz
    have hTz : T z ∈ sphere c r := by
      rw [mem_sphere, hTdist, show ‖z‖ = 1 by simpa [mem_sphere] using hz, mul_one]
    have hTzero : T 0 = c := by simp [T]
    simpa only [comp_apply, hTzero] using
      (mem_ball.mp hy).trans_le (infDist_le_dist_of_mem (mem_image_of_mem F hTz))
  obtain ⟨z, hz, he⟩ := hy'
  refine ⟨T z, ?_, he⟩
  rw [mem_ball, hTdist]
  have hz' : ‖z‖ < 1 := by simpa [mem_ball] using hz
  exact (mul_lt_mul_of_pos_left hz' hr).trans_eq (mul_one r)

/-- The distance to the image of the rim is the largest radius of an open ball
about the image of the centre that is contained in the image of the open disk. -/
theorem ball_subset_image_ball_iff_le_infDist_image_sphere {F : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hF : ContinuousOn F (closedBall c r)) (hi : InjOn F (closedBall c r)) :
    ball (F c) R ⊆ F '' ball c r ↔ R ≤ infDist (F c) (F '' sphere c r) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (ball_subset_ball h).trans
    (ball_infDist_image_sphere_subset_image_ball hr hF hi).2⟩
  have hcompact := (isCompact_sphere c r).image_of_continuousOn (hF.mono sphere_subset_closedBall)
  have hnonempty := (NormedSpace.sphere_nonempty.mpr hr.le : (sphere c r).Nonempty).image F
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hcompact.exists_infDist_eq_dist hnonempty (F c)
  by_contra! hlt
  have hm : F z ∈ ball (F c) R := by
    rwa [mem_ball, dist_comm, ← he]
  obtain ⟨w, hw, hwz⟩ := h hm
  have hwz' := hi (ball_subset_closedBall hw) (sphere_subset_closedBall hz) hwz
  subst w
  exact (mem_ball.mp hw).ne (mem_sphere.mp hz)

/-- A null planar image excludes continuity on any nonempty open patch of injectivity. -/
theorem not_continuousOn_of_volume_image_eq_zero {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (hi : InjOn F U) (hnull : volume (F '' U) = 0) : ¬ ContinuousOn F U := by
  intro hF
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
  have hsub := (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨hpos, hcover⟩ :=
    ball_infDist_image_sphere_subset_image_ball (half_pos hr) (hF.mono hsub) (hi.mono hsub)
  have hzero := measure_mono_null
    (hcover.trans (image_mono (ball_subset_closedBall.trans hsub))) hnull
  have hempty := (isOpen_ball.measure_eq_zero_iff volume).mp hzero
  exact (notMem_empty (F c)) (hempty ▸ mem_ball_self hpos)

/-- An injective plane map with null range has no nonempty open patch of continuity. -/
theorem not_continuousOn_of_volume_range_eq_zero {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (hi : Injective F) (hnull : volume (range F) = 0) : ¬ ContinuousOn F U :=
  not_continuousOn_of_volume_image_eq_zero hU hne hi.injOn
    (measure_mono_null (image_subset_range _ _) hnull)

end TDCSG

end
