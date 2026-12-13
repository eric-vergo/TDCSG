/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.SevenCover
public import TDCSG.CriticalRadius.FoldedWalk
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Supercritical.FiveTriangle
import TDCSG.Supercritical.DescentAngle

/-!
# Sector representatives and the order-seven central ball

Near-minimization over the symmetrized orbit works even for infinite orbits. One
extra turn corrects the overshoot of the sector for every equal order at least six.
For order seven the four-triangle cover then sends the representative into the
central ball. Strict paths are available away from the orbit of the upper corner.
-/

public section

open Metric Set Complex TDCSG.CriticalRadius TDCSG.CriticalRadius.FoldedWalk
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {p : ℂ}

local notation "R" => necklaceRadius 7

namespace SectorTriangle

private theorem shift (hn : 6 ≤ n) (hp : p ∈ leftDisk r) :
    ∃ z ∈ orbit n n r r p, dist z leftCenter = dist p leftCenter ∧
      ‖z + 1‖ * Real.cos (π / n) ≤ z.re + 1 := by
  obtain ⟨k, hk⟩ := exists_nearest_power_cos (show 3 ≤ n by omega) 1 (p - leftCenter)
  let z := (diskRotation n leftCenter r)^[k] p
  have hA : MapsTo (diskRotation n leftCenter r) (orbit n n r r p) (orbit n n r r p) :=
    fun _ hy ↦ apply_mem_orbit (permA_mem_GG n n r r) hy
  let u := exp (-(2 * π * I / n)) ^ k * (p - leftCenter)
  have he : z = leftCenter + u := by
    unfold z
    rw [iterate_diskRotation_of_mem hp, iterate_rotation]
  have hu : ‖u‖ = ‖p - leftCenter‖ := by
    unfold u
    rw [norm_mul, norm_pow, norm_exp_rotationAngle, one_pow, one_mul]
  have hproj : ‖u‖ * Real.cos (π / n) ≤ u.re := by
    change ‖1 - u‖ ^ 2 ≤ _ at hk
    rw [norm_sub_rev, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_one,
      map_one, mul_one, norm_one, ← hu] at hk
    linarith
  refine ⟨z, hA.iterate k (mem_orbit_self _ _ _ _ _), ?_, ?_⟩
  · rw [he, dist_eq_norm, add_sub_cancel_left, hu, dist_eq_norm]
  · simpa [he, leftCenter] using hproj

private theorem symm_move {z q : ℂ} (hz : z ∈ symmetrizedOrbit n r p)
    (hq : q ∈ orbit n n r r z) : q ∈ symmetrizedOrbit n r p := by
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz
  rw [CriticalRadius.orbit_eq_of_mem hza] at hq
  exact mem_iUnion₂.mpr ⟨a, ha, hq⟩

private theorem reflect_dist (z : ℂ) : dist (-z) leftCenter = dist z rightCenter := by
  rw [leftCenter, rightCenter, dist_neg_neg]

private theorem dist_diff (z : ℂ) :
    dist z leftCenter ^ 2 - dist z rightCenter ^ 2 = 4 * z.re := by
  simp only [dist_eq_norm, Complex.sq_norm, normSq_apply, leftCenter, rightCenter,
    sub_re, sub_im, one_re, one_im, neg_re, neg_im]
  ring

/-- Take a point within one unit of the infimum of squared left distances.
Its nearest sector representative cannot overshoot the imaginary axis by more than
one quarter, since negation would improve the squared distance by more than one. -/
private theorem near_min (hn : 6 ≤ n) (hp : p ∈ closedUnion r) :
    ∃ z ∈ symmetrizedOrbit n r p, z ∈ leftDisk r ∧ z.re ≤ 1 / 4 ∧ 0 ≤ z.im ∧
      ‖z + 1‖ * Real.cos (π / n) ≤ z.re + 1 := by
  let S := symmetrizedOrbit n r p
  let T := (fun z ↦ dist z leftCenter ^ 2) '' (S ∩ leftDisk r)
  have hn₀ : n ≠ 0 := by omega
  have hpS : p ∈ S := mem_iUnion₂.mpr ⟨p, by simp, mem_orbit_self _ _ _ _ _⟩
  have hT : T.Nonempty := by
    apply Set.Nonempty.image
    rcases hp with hp | hp
    · exact ⟨p, hpS, hp⟩
    · exact ⟨-p, neg_mem_symmetrizedOrbit hn₀ hpS, by
        rw [leftDisk, mem_closedBall, reflect_dist]; exact hp⟩
  have hb : BddBelow T := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨_, ⟨q, ⟨hqS, hqL⟩, rfl⟩, hq⟩ :=
    exists_lt_of_csInf_lt hT (show sInf T < sInf T + 1 by linarith)
  obtain ⟨z, hz, he, hproj⟩ := shift hn hqL
  have hzS := symm_move hqS hz
  have hzL : z ∈ leftDisk r := he.trans_le (mem_closedBall.mp hqL)
  have hx : z.re ≤ 1 / 4 := by
    by_contra! hx
    have hzR : z ∈ rightDisk r := by
      apply le_trans _ (mem_closedBall.mp hzL)
      nlinarith [dist_diff z, dist_nonneg (x := z) (y := leftCenter)]
    have hm := csInf_le hb (show dist (-z) leftCenter ^ 2 ∈ T from
      ⟨-z, ⟨neg_mem_symmetrizedOrbit hn₀ hzS, by
        rw [leftDisk, mem_closedBall, reflect_dist]; exact hzR⟩, rfl⟩)
    rw [reflect_dist] at hm
    change dist q leftCenter ^ 2 < sInf T + 1 at hq
    rw [← he] at hq
    linarith [dist_diff z]
  rcases le_total 0 z.im with hy | hy
  · exact ⟨z, hzS, hzL, hx, hy, hproj⟩
  · refine ⟨conj z, conj_mem_symmetrizedOrbit hn₀ hzS, ?_, hx, neg_nonneg.mpr hy, ?_⟩
    · rw [leftDisk, mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add,
        show conj z + 1 = conj (z + 1) by simp, norm_conj]
      simpa only [leftDisk, mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add] using hzL
    · simpa only [map_add, map_one, conj_re, norm_conj] using
        (show ‖conj (z + 1)‖ * Real.cos (π / n) ≤ z.re + 1 by rwa [norm_conj])

private theorem angle_bounds (hn : 6 ≤ n) :
    0 < π / n ∧ π / n < π / 2 ∧ 1 / 2 ≤ Real.cos (2 * π / n) := by
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have ht : 2 * π / n ≤ π / 3 := (div_le_iff₀ hn₀).mpr (by nlinarith [Real.pi_pos])
  refine ⟨by positivity, by rw [mul_div_assoc] at ht; linarith [Real.pi_pos], ?_⟩
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ht

private theorem triangle (hn : 6 ≤ n) (hx : 0 ≤ p.re) (hy : 0 ≤ p.im)
    (h : p.im ≤ (1 - p.re) * Real.tan (π / n)) :
    p ∈ convexHull ℝ ({0, 1, necklacePoint n} : Set ℂ) := by
  obtain ⟨ha, hb, _⟩ := angle_bounds hn
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two ha hb
  apply mem_convexHull_of_orientedArea (a := 0) (b := 1) (c := necklacePoint n)
    (by simp) (by simp) (by simp)
  all_goals simp only [orientedArea_eq, necklacePoint, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im, zero_re, zero_im, one_re, one_im]
  all_goals linarith [mul_nonneg ht.le hx]

private theorem upper (hn : 6 ≤ n)
    (hp : ‖p + 1‖ * Real.cos (π / n) ≤ p.re + 1) :
    p.im ≤ (p.re + 1) * Real.tan (π / n) := by
  let t := π / n
  obtain ⟨ha, hb, _⟩ := angle_bounds hn
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by unfold t; linarith, hb⟩
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hy' : p.im ≤ ‖p + 1‖ * Real.sin t := by
    have he : ‖p + 1‖ ^ 2 = (p.re + 1) ^ 2 + p.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp [pow_two]
    have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg (p + 1)) hc.le) hp 2
    have htrig := congrArg (‖p + 1‖ ^ 2 * ·) (Real.sin_sq_add_cos_sq t)
    have hpos := mul_nonneg (norm_nonneg (p + 1)) hs.le
    nlinarith
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_right hy' hc.le, mul_le_mul_of_nonneg_right hp hs.le]

/-- A single right turn and conjugation handle the part that overshoots both sectors. -/
private theorem correct (hn : 6 ≤ n) (hx : 0 ≤ p.re) (hx' : p.re ≤ 1 / 4)
    (hlo : (1 - p.re) * Real.tan (π / n) ≤ p.im)
    (hhi : p.im ≤ (p.re + 1) * Real.tan (π / n)) :
    conj (Letter.bInv.glob n p) ∈ convexHull ℝ ({0, 1, necklacePoint n} : Set ℂ) := by
  let t := Real.tan (π / n)
  let c := Real.cos (2 * π / n)
  let s := Real.sin (2 * π / n)
  obtain ⟨ha, hb, hc⟩ := angle_bounds hn
  have ht : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two ha hb
  have hcos := Real.cos_pos_of_mem_Ioo (x := π / n) ⟨by linarith, hb⟩
  have hst : s * t = 1 - c := by
    unfold s t c
    rw [mul_div_assoc, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination 2 * Real.sin_sq_add_cos_sq (π / n)
  have hs : s = t * (1 + c) := by
    unfold s t c
    rw [mul_div_assoc, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  have h₁ : 0 ≤ c := by unfold c; linarith
  have h₂ : c ≤ 1 := Real.cos_le_one _
  have h₃ : 0 ≤ s := hs.ge.trans' (by positivity)
  have he : Letter.bInv.glob n p =
      1 + ((c : ℂ) + (s : ℂ) * I) * (p - 1) := by
    rw [Letter.glob, Letter.center, rightCenter, Letter.factor,
      show 2 * π * I / n = ((2 * π / n : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I]
  rw [he]
  apply triangle hn
  all_goals simp only [conj_re, conj_im, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, mul_zero, mul_one,
    add_zero, sub_zero, zero_add]
  · have h₄ : (p.re + 1) * (s * t) = (p.re + 1) * (1 - c) := by rw [hst]
    have h₅ : 0 ≤ (2 * c - 1) * p.re := mul_nonneg (by unfold c; linarith) hx
    linarith only [h₄, h₅, mul_le_mul_of_nonneg_left hhi h₃]
  · have h₄ : s * (1 - p.re) = t * (1 + c) * (1 - p.re) := by rw [hs]
    have h₅ : 0 ≤ t * (1 - 3 * p.re) := mul_nonneg ht.le (by linarith)
    have h₆ := mul_nonneg (mul_nonneg ht.le hx) (sub_nonneg.mpr h₂)
    linarith only [h₄, h₅, h₆, mul_le_mul_of_nonneg_left hhi h₁]
  · have h₄ := congrArg (· * (1 - p.re)) hs
    have h₅ := congrArg (· * p.im) hst
    linarith only [h₄, h₅, hlo]

end SectorTriangle

open SectorTriangle

/-- For equal orders at least six every orbit meeting either disk can be brought
into the right fundamental triangle up to negation and conjugation. -/
theorem exists_sector_triangle (hn : 6 ≤ n) (hp : p ∈ closedUnion r) :
    ∃ z ∈ convexHull ℝ ({0, 1, necklacePoint n} : Set ℂ), z ∈ symmetrizedOrbit n r p := by
  have hn₀ : n ≠ 0 := by omega
  obtain ⟨z, hz, hzL, hx, hy, hproj⟩ := near_min hn hp
  have hhi := upper hn hproj
  rcases le_total z.re 0 with h | h
  · refine ⟨-conj z, triangle hn ?_ ?_ ?_,
      neg_mem_symmetrizedOrbit hn₀ (conj_mem_symmetrizedOrbit hn₀ hz)⟩
    · simpa using h
    · simpa using hy
    · simpa [add_comm] using hhi
  rcases le_total z.im ((1 - z.re) * Real.tan (π / n)) with hlo | hlo
  · exact ⟨z, triangle hn h hy hlo, hz⟩
  have hzR : z ∈ rightDisk r := by
    apply le_trans _ (mem_closedBall.mp hzL)
    nlinarith [dist_diff z, dist_nonneg (x := z) (y := leftCenter)]
  have hm : Letter.bInv.glob n z ∈ orbit n n r r z := by
    rw [← Letter.perm_apply_of_mem (l := .bInv) hzR]
    exact apply_mem_orbit (Letter.perm_mem_GG _ _ _) (mem_orbit_self _ _ _ _ _)
  exact ⟨_, correct hn h hx hlo hhi, conj_mem_symmetrizedOrbit hn₀ (symm_move hz hm)⟩

/-- Every orbit in the union reaches the central ball at the seventh necklace radius. -/
theorem seven_reach (hp : p ∈ closedUnion R) :
    ∃ z ∈ orbit 7 7 R R p, ‖z‖ ≤ 43 / 100 := by
  obtain ⟨z, hz, h⟩ := exists_sector_triangle (n := 7) (by decide) hp
  exact reach_of_symmetrizedOrbit (by decide) le_rfl h (seven_cover hz)

private theorem strict_tip_of_symm (hr : r < R) (h : necklacePoint 7 ∈ symmetrizedOrbit 7 r p) :
    necklacePoint 7 ∈ strictOrbit 7 R p := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (x := π / 7) (y := π / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hc
  have hi : (Real.cos (π / (7 : ℕ)))⁻¹ ≤ 2 := by
    rw [Nat.cast_ofNat, inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have ht : -necklacePoint 7 ∈ strictOrbit 7 R (necklacePoint 7) := by
    refine ⟨2, two_lt_necklaceRadius_seven, ?_⟩
    rw [(necklace_orbit (by decide : 5 ≤ 7) hi two_lt_necklaceRadius_seven).1]
    exact Or.inl (Necklace.necklacePoint_neg_mem_left (by decide))
  have he : conj (necklacePoint 7) = -necklacePoint 7 := by
    simp only [necklacePoint, map_mul, conj_I, conj_ofReal, mul_neg]
  have hneg (h' : -necklacePoint 7 ∈ orbit 7 7 r r p) : necklacePoint 7 ∈ strictOrbit 7 R p := by
    rw [← strictOrbit_eq_of_mem (show -necklacePoint 7 ∈ strictOrbit 7 R p from ⟨r, hr, h'⟩)]
    exact mem_strictOrbit_comm.mp ht
  obtain ⟨a, ha, h'⟩ := mem_iUnion₂.mp h
  simp only [mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨r, hr, h'⟩
  · exact hneg (by simpa using neg_mem_orbit (by decide) h')
  · exact hneg (by simpa [he] using conj_mem_orbit (by decide) h')
  · exact ⟨r, hr, by simpa [he] using conj_mem_orbit (by decide) (neg_mem_orbit (by decide) h')⟩

/-- Away from the strict orbit of the upper corner, the central ball is reached by
turns strictly inside the disks at the seventh necklace radius. -/
theorem seven_strict_reach (hp : p ∈ openUnion R) (hn : necklacePoint 7 ∉ strictOrbit 7 R p) :
    ∃ z ∈ strictOrbit 7 R p, ‖z‖ ≤ 43 / 100 := by
  obtain ⟨r, hr, hpr⟩ : ∃ r < R, p ∈ closedUnion r := by
    rcases hp with hp | hp
    · exact ⟨_, mem_ball.mp hp, Or.inl (mem_closedBall.mpr le_rfl)⟩
    · exact ⟨_, mem_ball.mp hp, Or.inr (mem_closedBall.mpr le_rfl)⟩
  obtain ⟨z, hz, h⟩ := exists_sector_triangle (n := 7) (by decide) hpr
  obtain ⟨s, hs, htip, t, ht, hnorm⟩ := seven_cover_radius hz
  have hs' : s < R := hs.lt_of_ne fun he ↦ hn (strict_tip_of_symm hr (htip he ▸ h))
  have hm : ∃ q ∈ orbit 7 7 (max r s) (max r s) z, ‖q‖ ≤ 43 / 100 :=
    ⟨t, orbit_mono _ _ (le_max_right r s) (le_max_right r s) z ht, hnorm⟩
  obtain ⟨q, hq, hnorm'⟩ := reach_of_symmetrizedOrbit (by decide) (le_max_left r s) h hm
  exact ⟨q, ⟨_, max_lt hr hs', hq⟩, hnorm'⟩

end TDCSG.Supercritical
