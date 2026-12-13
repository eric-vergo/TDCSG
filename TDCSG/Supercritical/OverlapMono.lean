/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.LargeOverlap
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Supercritical.Descent
import TDCSG.Supercritical.DescentAngle
import TDCSG.Supercritical.OverlapAxial
import TDCSG.Supercritical.OverlapReplay

/-!
# Universal infinitude persists on the growing overlap

Below radius two, universal infinitude gives an angular bound by ruling out a
finite axial orbit. This lets each new overlap seed reach within the radius
increase of a seed in the old overlap. Replay then transfers infinitude.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {s r : ℝ} {p : ℂ}

private theorem exists_radial_point (p c : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ q : ℂ, dist q c = s ∧ dist p q = |dist p c - s| := by
  by_cases h : p = c
  · subst p
    refine ⟨c + (s : ℂ), ?_, ?_⟩
    · simp [dist_eq_norm, Real.norm_of_nonneg hs]
    · rw [dist_comm c, dist_eq_norm, add_sub_cancel_left, dist_self,
        zero_sub, abs_neg, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < ‖p - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let u := (p - c) / (‖p - c‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have he : p - c = (‖p - c‖ : ℂ) * u := by
    exact (mul_div_cancel₀ _ (ofReal_ne_zero.mpr hpos.ne')).symm
  refine ⟨c + (s : ℂ) * u, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hu, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hs]
  · calc
      dist p (c + (s : ℂ) * u) = ‖((‖p - c‖ - s : ℝ) : ℂ) * u‖ := by
        rw [dist_eq_norm, ofReal_sub, sub_mul, ← he]
        congr 1
        abel
      _ = |dist p c - s| := by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, dist_eq_norm]

private theorem step_angle_le_pi {k : ℕ} (hk : 3 ≤ k) : 2 * (π / (k : ℝ)) ≤ π := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (k : ℝ))]
  nlinarith [Real.pi_pos]

private theorem iterate_rotation_dist (m : ℕ) (c x y : ℂ) (i : ℕ) :
    dist ((rotation m c)^[i] x) ((rotation m c)^[i] y) = dist x y := by
  rw [iterate_rotation, iterate_rotation, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
    ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_pow, norm_exp_rotationAngle, one_pow,
    one_mul]

/-- Every seed in the enlarged overlap can reach within the radius increase of
the old overlap, provided a nearest half-step reaches the old overlap from the rim. -/
theorem exists_orbit_point_near_overlap (hm : 3 ≤ m) (hs : 0 < s) (hsr : s ≤ r)
    (hc : 1 ≤ s * Real.cos (π / m)) (hp : p ∈ overlap r) :
    ∃ q ∈ orbit m n r r p, ∃ y ∈ overlap s, dist q y ≤ r - s := by
  by_cases hl : dist p leftCenter ≤ s - (r - s)
  · obtain ⟨y, hyr, hdy⟩ := exists_radial_point p rightCenter
      (le_min hs.le (dist_nonneg : (0 : ℝ) ≤ dist p rightCenter))
    have hδ : dist p y ≤ r - s := by
      rw [hdy, abs_of_nonneg (sub_nonneg.mpr (min_le_right ..))]
      rcases le_total s (dist p rightCenter) with h | h
      · rw [min_eq_left h]
        linarith [mem_closedBall.mp hp.2]
      · rw [min_eq_right h]
        linarith
    refine ⟨p, mem_orbit_self _ _ _ _ _, y, ⟨mem_closedBall.mpr ?_,
      mem_closedBall.mpr (hyr.le.trans (min_le_left ..))⟩, hδ⟩
    linarith [dist_triangle y p leftCenter, dist_comm p y]
  obtain ⟨x, hx, hdx⟩ := exists_radial_point p leftCenter hs.le
  obtain ⟨i, hi⟩ := exists_nearest_power_cos hm (rightCenter - leftCenter) (x - leftCenter)
  let q := (rotation m leftCenter)^[i] p
  let y := (rotation m leftCenter)^[i] x
  have hmap : MapsTo (diskRotation m leftCenter r) (orbit m n r r p) (orbit m n r r p) :=
    fun _ hz ↦ apply_mem_orbit (permA_mem_GG m n r r) hz
  have hq : q ∈ orbit m n r r p := by
    rw [show q = (diskRotation m leftCenter r)^[i] p from
      (iterate_diskRotation_of_mem hp.1 i).symm]
    exact hmap.iterate i (mem_orbit_self _ _ _ _ _)
  have hy : y ∈ overlap s := by
    refine ⟨mem_closedBall.mpr ((dist_of_mem_rotOrbit (n := m) (z := x) ⟨i, rfl⟩).trans hx).le,
      mem_closedBall.mpr ?_⟩
    apply (sq_le_sq₀ dist_nonneg hs.le).mp
    have hcent : ‖rightCenter - leftCenter‖ = 2 := by
      norm_num [rightCenter, leftCenter, ← two_mul]
    have hxnorm : ‖x - leftCenter‖ = s := by rwa [← dist_eq_norm]
    rw [hcent, hxnorm] at hi
    change dist ((rotation m leftCenter)^[i] x) rightCenter ^ 2 ≤ s ^ 2
    rw [dist_comm, dist_eq_norm, iterate_rotation, ← sub_sub]
    nlinarith
  refine ⟨q, hq, y, hy, ?_⟩
  rw [show dist q y = dist p x from iterate_rotation_dist m leftCenter p x i, hdx, abs_le]
  constructor
  · linarith [not_le.mp hl]
  · linarith [mem_closedBall.mp hp.1]

/-- Universal infinitude persists when the common radius grows, even for seeds
that have just entered the closed overlap. -/
theorem AllInfinite.overlap_mono (h : AllInfinite m n s (overlap s))
    (hord : Admissible m n) (hsr : s ≤ r) : AllInfinite m n r (overlap r) := by
  by_cases hs₂ : 2 ≤ s
  · exact (allInfinite_overlap_iff_closedUnion hord (hs₂.trans hsr)).mpr
      (((allInfinite_overlap_iff_closedUnion hord hs₂).mp h).mono_radius
        hord.left_le hord.right_le hord.orders hs₂ hsr)
  have hs₁ : 1 < s := lt_of_not_ge fun hs ↦ (overlap_obstructions_of_le_one hs m n).2.1 h
  have hcos := (h.axial_cos_bounds hord.left_le hord.right_le (not_le.mp hs₂)).1
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast hord.left_le
  have ha : Real.cos (2 * (π / m)) ≤ Real.cos (π / m) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (step_angle_le_pi hord.left_le)
      (by linarith [show 0 ≤ π / (m : ℝ) by positivity])
  have hc := hcos.trans (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ s))
  refine ⟨h.1.mono (inter_subset_inter (closedBall_subset_closedBall hsr)
    (closedBall_subset_closedBall hsr)), fun p hp ↦ ?_⟩
  obtain ⟨q, hq, y, hy, hdist⟩ := exists_orbit_point_near_overlap hord.left_le
    (by linarith) hsr hc hp
  rw [← CriticalRadius.orbit_eq_of_mem hq]
  exact infinite_orbit_of_dist_le_radius_sub (lt_of_lt_of_le (by decide : 0 < 3) hord.left_le)
    (lt_of_lt_of_le (by decide : 0 < 3) hord.right_le) hdist (h.2 y hy)

/-- The overlap infimum is the first radius of an entire ray of universal infinitude. -/
theorem allInfinite_overlap_iff (h : Admissible m n) :
    AllInfinite m n r (overlap r) ↔ overlapSuperRadius m n ≤ r := by
  constructor
  · intro hr
    have hr₀ : 0 < r := by
      by_contra! he
      exact (overlap_obstructions_of_le_one (by linarith) m n).2.1 hr
    exact csInf_le bddBelow_positiveRadii ⟨hr₀, hr⟩
  · exact (allInfinite_overlap_sInf h).overlap_mono h

/-- On the union the overlap threshold combines with the fixed-centre obstruction. -/
theorem superRadius_eq_max_two_overlapSuperRadius (h : Admissible m n) :
    superRadius m n = max 2 (overlapSuperRadius m n) := by
  apply le_antisymm
  · apply (allInfinite_closedUnion_iff h).mp
    exact (allInfinite_overlap_iff_closedUnion h (le_max_left ..)).mp
      ((allInfinite_overlap_iff h).mpr (le_max_right ..))
  · have h₂ := two_le_superRadius h
    exact max_le h₂ ((allInfinite_overlap_iff h).mp
      ((allInfinite_overlap_iff_closedUnion h h₂).mpr (allInfinite_superRadius h)))

private theorem cos_step_le_half {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 6) :
    Real.cos (2 * (π / k)) ≤ 1 / 2 := by
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (step_angle_le_pi hk)
  calc
    π / 3 = 2 * (π / 6) := by ring
    _ ≤ 2 * (π / (k : ℝ)) := by
      gcongr
      exact_mod_cast hk'

/-- If either admissible order is at most six, the two universal infinitude
thresholds coincide. -/
theorem overlapSuperRadius_eq_superRadius_of_min_le_six
    (h : Admissible m n) (hk : min m n ≤ 6) : overlapSuperRadius m n = superRadius m n := by
  rw [superRadius_eq_max_two_overlapSuperRadius h, eq_comm, max_eq_right_iff]
  by_contra! hr
  have hcos := (allInfinite_overlap_sInf h).axial_cos_bounds h.left_le h.right_le hr
  have hpos := (one_lt_firstRadius h).trans_le (firstRadius_le_overlapSuperRadius h)
  rcases min_le_iff.mp hk with hm | hn
  · linarith [hcos.1, mul_le_mul_of_nonneg_left (cos_step_le_half h.left_le hm)
      (by linarith : 0 ≤ overlapSuperRadius m n)]
  · linarith [hcos.2, mul_le_mul_of_nonneg_left (cos_step_le_half h.right_le hn)
      (by linarith : 0 ≤ overlapSuperRadius m n)]

private theorem half_lt_cos_step {k : ℕ} (hk : 7 ≤ k) :
    1 / 2 < Real.cos (2 * (π / k)) := by
  rw [← Real.cos_pi_div_three]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  calc
    2 * (π / (k : ℝ)) < 2 * (π / 6) := by
      gcongr
      exact_mod_cast (show 6 < k by omega)
    _ = π / 3 := by ring

/-- The secant of the larger full step is a lower bound on the overlap threshold. -/
theorem secant_step_le_overlapSuperRadius (h : Admissible m n) (hk : 7 ≤ min m n) :
    (Real.cos (2 * (π / (min m n : ℕ))))⁻¹ ≤ overlapSuperRadius m n := by
  have hc := half_lt_cos_step hk
  rw [← one_div, div_le_iff₀ (by linarith : 0 < Real.cos (2 * (π / (min m n : ℕ))))]
  by_cases h₂ : 2 ≤ overlapSuperRadius m n
  · nlinarith [mul_le_mul_of_nonneg_right h₂
      (by linarith : 0 ≤ Real.cos (2 * (π / (min m n : ℕ))))]
  · obtain ⟨hm, hn⟩ := (allInfinite_overlap_sInf h).axial_cos_bounds h.left_le h.right_le
      (not_le.mp h₂)
    rcases le_total m n with hmn | hnm
    · simpa only [min_eq_left hmn] using hm
    · simpa only [min_eq_right hnm] using hn

end TDCSG.Supercritical
