/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Necklace
public import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.Supercritical.DescentAngle
import TDCSG.CriticalRadius.StrictOrbit

/-!
# A triangle containing a representative of every finite fivefold orbit up to symmetry

Minimize distance to the left centre over the symmetrized orbit. Turning toward the
right centre preserves the minimum. Negation forces the resulting point into the left
half-plane, and conjugation allows us to use the upper half of the sector.
-/

public section

open Complex Metric Set TDCSG.CriticalRadius.FoldedWalk
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

variable {r : ℝ} {p : ℂ}

private theorem sector_triangle (hx : p.re ≤ 0) (hy : 0 ≤ p.im)
    (hp : ‖p + 1‖ * Real.cos (π / 5) ≤ p.re + 1) :
    p ∈ convexHull ℝ ({-1, 0, necklacePoint 5} : Set ℂ) := by
  let t := π / 5
  have hc : 0 < Real.cos t := by
    apply Real.cos_pos_of_mem_Ioo
    unfold t
    constructor <;> linarith [Real.pi_pos]
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi
    (by unfold t; positivity) (by unfold t; linarith [Real.pi_pos])
  have ht : 0 < Real.tan t := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hy' : p.im ≤ ‖p + 1‖ * Real.sin t := by
    have he : ‖p + 1‖ ^ 2 = (p.re + 1) ^ 2 + p.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp [pow_two]
    have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (p + 1)) hc.le) hp 2
    have htrig := congrArg (‖p + 1‖ ^ 2 * ·) (Real.sin_sq_add_cos_sq t)
    have hpos := mul_nonneg (norm_nonneg (p + 1)) hs.le
    nlinarith
  have hline : p.im ≤ (p.re + 1) * Real.tan t := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_right hy' hc.le, mul_le_mul_of_nonneg_right hp hs.le]
  apply mem_convexHull_of_orientedArea (a := -1) (b := 0) (c := necklacePoint 5)
    (by simp) (by simp) (by simp)
  all_goals simp only [orientedArea_eq, necklacePoint, Nat.cast_ofNat, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, zero_re, zero_im, neg_re, neg_im, one_re, one_im]
  all_goals unfold t at *; nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hx]

private theorem five_sector_turn (hp : p ∈ leftDisk r) :
    ∃ z ∈ orbit 5 5 r r p, dist z leftCenter = dist p leftCenter ∧
      ‖z + 1‖ * Real.cos (π / 5) ≤ z.re + 1 := by
  obtain ⟨k, hk⟩ := exists_nearest_power_cos (by decide : 3 ≤ 5) 1 (p - leftCenter)
  let z := (diskRotation 5 leftCenter r)^[k] p
  have hA : MapsTo (diskRotation 5 leftCenter r) (orbit 5 5 r r p) (orbit 5 5 r r p) :=
    fun _ hy ↦ apply_mem_orbit (permA_mem_GG 5 5 r r) hy
  let u := exp (-(2 * π * I / (5 : ℕ))) ^ k * (p - leftCenter)
  have he : z = leftCenter + u := by
    unfold z
    rw [iterate_diskRotation_of_mem hp, iterate_rotation]
  have hu : ‖u‖ = ‖p - leftCenter‖ := by
    unfold u
    rw [norm_mul, norm_pow, norm_exp_rotationAngle, one_pow, one_mul]
  have hproj : ‖u‖ * Real.cos (π / 5) ≤ u.re := by
    change ‖1 - u‖ ^ 2 ≤ _ at hk
    rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_one,
      map_one, mul_one, norm_one, Nat.cast_ofNat, ← hu] at hk
    linarith
  refine ⟨z, hA.iterate k (mem_orbit_self _ _ _ _ _), ?_, ?_⟩
  · rw [he, dist_eq_norm, add_sub_cancel_left, hu, dist_eq_norm]
  · simpa [he, leftCenter] using hproj

/-- A finite orbit in the union yields a finite orbit based in the upper left triangle. -/
theorem exists_five_triangle_of_finite (hp : p ∈ closedUnion r)
    (hf : (orbit 5 5 r r p).Finite) :
    ∃ z ∈ convexHull ℝ ({-1, 0, necklacePoint 5} : Set ℂ), z ∈ symmetrizedOrbit 5 r p := by
  let S := symmetrizedOrbit 5 r p
  have hS : S.Finite := finite_symmetrizedOrbit (by decide) hf
  have hpS : p ∈ S := mem_iUnion₂.mpr ⟨p, by simp, mem_orbit_self _ _ _ _ _⟩
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image S (fun z ↦ dist z leftCenter) hS ⟨p, hpS⟩
  have hneg (z : ℂ) : dist (-z) leftCenter = dist z rightCenter := by
    rw [leftCenter, rightCenter, dist_neg_neg]
  have hqL : q ∈ leftDisk r := by
    rcases hp with hp | hp
    · exact (hmin p hpS).trans (mem_closedBall.mp hp)
    · have h := hmin _ (neg_mem_symmetrizedOrbit (by decide) hpS)
      rw [hneg] at h
      exact h.trans (mem_closedBall.mp hp)
  obtain ⟨z, hz, he, hproj⟩ := five_sector_turn hqL
  have hzS : orbit 5 5 r r z ⊆ S := by
    obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.mp hq
    rw [CriticalRadius.orbit_eq_of_mem hz, CriticalRadius.orbit_eq_of_mem hqa]
    exact fun _ h ↦ mem_iUnion₂.mpr ⟨a, ha, h⟩
  have hzre : z.re ≤ 0 := by
    have hz' := hmin _ (neg_mem_symmetrizedOrbit (by decide) (hzS (mem_orbit_self _ _ _ _ _)))
    rw [hneg, ← he] at hz'
    have hsq := pow_le_pow_left₀ dist_nonneg hz' 2
    simp only [dist_eq_norm, Complex.sq_norm, normSq_apply, leftCenter, rightCenter,
      sub_re, sub_im, one_re, one_im, neg_re, neg_im] at hsq
    linarith
  have hzmem := hzS (mem_orbit_self _ _ _ _ _)
  rcases le_total 0 z.im with h | h
  · exact ⟨z, sector_triangle hzre h hproj, hzmem⟩
  · refine ⟨conj z, sector_triangle hzre (neg_nonneg.mpr h) ?_, ?_⟩
    · simpa only [map_add, map_one, conj_re, norm_conj] using
        (show ‖conj (z + 1)‖ * Real.cos (π / 5) ≤ z.re + 1 by rwa [norm_conj])
    · exact conj_mem_symmetrizedOrbit (by decide) hzmem

/-- A finite orbit anywhere in the union forces a finite orbit based in the triangle. -/
theorem exists_finite_orbit_five_triangle (hp : p ∈ closedUnion r)
    (hf : (orbit 5 5 r r p).Finite) :
    ∃ z ∈ convexHull ℝ ({-1, 0, necklacePoint 5} : Set ℂ), (orbit 5 5 r r z).Finite := by
  obtain ⟨z, hz, hz'⟩ := exists_five_triangle_of_finite hp hf
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz'
  refine ⟨z, hz, ?_⟩
  rw [CriticalRadius.orbit_eq_of_mem hza]
  exact (finite_symmetrizedOrbit (by decide) hf).subset fun _ hq ↦ mem_iUnion₂.mpr ⟨a, ha, hq⟩

/-- At radius two every orbit in the closed union has a representative up to symmetry. -/
theorem exists_five_triangle_two (hp : p ∈ closedUnion 2) :
    ∃ z ∈ convexHull ℝ ({-1, 0, necklacePoint 5} : Set ℂ), z ∈ symmetrizedOrbit 5 2 p := by
  apply exists_five_triangle_of_finite hp
  by_contra hi
  have h := criticalRadius_le (infinite_GG_of_infinite_orbit hi)
  rw [CriticalRadius.criticalRadius_five, Real.goldenRatio] at h
  apply h.not_gt
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- A bound on the norm of a reachable point transfers back through the symmetries. -/
theorem reach_of_symmetrizedOrbit {n : ℕ} {s b : ℝ} {q : ℂ} (hn : n ≠ 0) (hrs : r ≤ s)
    (hq : q ∈ symmetrizedOrbit n r p) (h : ∃ z ∈ orbit n n s s q, ‖z‖ ≤ b) :
    ∃ z ∈ orbit n n s s p, ‖z‖ ≤ b := by
  obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.mp hq
  rw [CriticalRadius.orbit_eq_of_mem (orbit_mono n n hrs hrs a hqa)] at h
  obtain ⟨z, hz, hzb⟩ := h
  simp only [mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨z, hz, hzb⟩
  · exact ⟨-z, by simpa using neg_mem_orbit hn hz, by simpa⟩
  · exact ⟨conj z, by simpa using conj_mem_orbit hn hz, by simpa⟩
  · exact ⟨conj (-z), by simpa using conj_mem_orbit hn (neg_mem_orbit hn hz), by simpa⟩

end TDCSG.Supercritical
