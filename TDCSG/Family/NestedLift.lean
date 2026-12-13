/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import Mathlib.RingTheory.RootsOfUnity.Complex
import TDCSG.CriticalRadius.SwitchWalk
public import TDCSG.Family.NestedBound
public import TDCSG.CriticalRadius.Attainment

/-!
# The threshold for nested two-disk groups

When the right disk contains the left disk, switch walks for the rescaled equal-radius group
lift to physical orbits of the original group.
-/

@[expose] public section

open Complex Equiv Metric Set
open scoped Real

namespace TDCSG.Family

private theorem exists_pow_or_neg_pow_of_pow_lcm_eq_one {n : ℕ} (hn : n ≠ 0) {u : ℂ}
    (hu : u ^ n.lcm 2 = 1) :
    ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k = u ∨ exp (-(2 * π * I / n)) ^ k = -u := by
  have : NeZero n := ⟨hn⟩
  have hq : IsPrimitiveRoot (exp (-(2 * π * I / n))) n := by
    rw [exp_neg]
    exact (isPrimitiveRoot_exp n hn).inv
  have hs : u ^ n = 1 ∨ u ^ n = -1 := by
    apply sq_eq_one_iff.1
    obtain ⟨j, hj⟩ := Nat.lcm_dvd_mul n 2
    rw [← pow_mul, hj, pow_mul, hu, one_pow]
  rcases hs with hs | hs
  · obtain ⟨k, -, hk⟩ := hq.eq_pow_of_pow_eq_one hs
    exact ⟨k, .inl hk⟩
  · rcases n.even_or_odd with he | ho
    · have hm : n.lcm 2 = n := Nat.dvd_antisymm
        (Nat.lcm_dvd dvd_rfl (even_iff_two_dvd.1 he)) (Nat.dvd_lcm_left n 2)
      rw [hm, hs] at hu
      exact (show (-1 : ℂ) ≠ 1 by norm_num) hu |>.elim
    · have hneg : (-u) ^ n = 1 := by rw [ho.neg_pow, hs, neg_neg]
      obtain ⟨k, -, hk⟩ := hq.eq_pow_of_pow_eq_one hneg
      exact ⟨k, .inr hk⟩

/-- When the right radius is at least the left radius plus two, infinitude of the rescaled
equal-radius group with turn order `n.lcm 2` implies infinitude of the original group. -/
theorem infinite_GG_of_infinite_rescaled {n : ℕ} (hn : 2 ≤ n) {r R : ℝ} (hR : r + 2 ≤ R)
    (hi : Infinite (GG (n.lcm 2) (n.lcm 2)
      (r / ‖1 - exp (-(2 * π * I / n))‖) (r / ‖1 - exp (-(2 * π * I / n))‖))) :
    Infinite (GG n n r R) := by
  let q := exp (-(2 * π * I / n))
  let t := 1 - q
  let m := n.lcm 2
  let s := r / ‖t‖
  let F (z : ℂ) := t * z - 1
  have hn₀ : n ≠ 0 := by omega
  have hm₀ : m ≠ 0 := Nat.lcm_ne_zero hn₀ two_ne_zero
  have hq : IsPrimitiveRoot q n := by
    dsimp only [q]
    rw [exp_neg]
    exact (isPrimitiveRoot_exp n hn₀).inv
  have htnorm : 0 < ‖t‖ := norm_pos_iff.2 (sub_ne_zero.2 (hq.ne_one (by omega)).symm)
  have hq₀ : q ≠ 0 := exp_ne_zero _
  have hqnorm : ‖q‖ = 1 := norm_exp_rotationAngle n
  have hball (z : ℂ) : F z ∈ leftDisk r ↔ ‖z‖ ≤ s := by
    simp only [F, s, leftDisk, leftCenter, mem_closedBall, dist_eq_norm, sub_neg_eq_add,
      sub_add_cancel, norm_mul, le_div_iff₀ htnorm, mul_comm ‖t‖ ‖z‖]
  have hsub : leftDisk r ⊆ rightDisk R := by
    intro z hz
    have hcenters : dist leftCenter rightCenter = 2 := by
      rw [leftCenter, rightCenter, dist_eq_norm]
      norm_num
    change dist z rightCenter ≤ R
    linarith [dist_triangle z leftCenter rightCenter, mem_closedBall.1 hz]
  have hrot (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ s) :
      (permA n r ^ k) (F z) = F (q ^ k * z) := by
    rw [Perm.coe_pow]
    change (diskRotation n leftCenter r)^[k] (F z) = _
    rw [iterate_diskRotation_of_mem ((hball z).2 hz), iterate_rotation]
    change -1 + q ^ k * (t * z - 1 - -1) = t * (q ^ k * z) - 1
    ring
  have hrot_mem (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ s) :
      F (q ^ k * z) ∈ orbit n n r R (F z) :=
    ⟨permA n r ^ k, (GG n n r R).pow_mem (permA_mem_GG n n r R) k, hrot k hz⟩
  -- In the rescaled coordinates the inverse left turn followed by the right turn adds two.
  have hplus {z : ℂ} (hz : ‖z‖ ≤ s) : F (z + 2) ∈ orbit n n r R (F z) := by
    let w := q⁻¹ * z
    have hw : ‖w‖ ≤ s := by
      simpa only [w, norm_mul, norm_inv, hqnorm, inv_one, one_mul] using hz
    have hqw : q * w = z := mul_inv_cancel_left₀ hq₀ z
    have hA : F z ∈ orbit n n r R (F w) := by
      simpa only [pow_one, hqw] using hrot_mem 1 hw
    rw [CriticalRadius.orbit_eq_of_mem hA]
    refine ⟨permB n R, permB_mem_GG n n r R, ?_⟩
    change diskRotation n rightCenter R (F w) = _
    rw [diskRotation_of_mem (hsub ((hball w).2 hw)), ← hqw]
    change 1 + q * (t * w - 1 - 1) = t * (q * w + 2) - 1
    simp only [t]
    ring
  -- Conjugating the translation by a left rotation turns its displacement.
  have htranslate (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ s) (hsum : ‖z + 2 * q ^ k‖ ≤ s) :
      F (z + 2 * q ^ k) ∈ orbit n n r R (F z) := by
    let w := (q ^ k)⁻¹ * z
    have hqw : q ^ k * w = z := mul_inv_cancel_left₀ (pow_ne_zero _ hq₀) z
    have hsum' : q ^ k * (w + 2) = z + 2 * q ^ k := by rw [mul_add, hqw, mul_comm (q ^ k)]
    have hnorm (v : ℂ) : ‖q ^ k * v‖ = ‖v‖ := by
      rw [norm_mul, norm_pow, hqnorm, one_pow, one_mul]
    have hw : ‖w‖ ≤ s := by rwa [← hnorm, hqw]
    have hw' : ‖w + 2‖ ≤ s := by rwa [← hnorm, hsum']
    have hstart : F z ∈ orbit n n r R (F w) := by simpa only [hqw] using hrot_mem k hw
    rw [CriticalRadius.orbit_eq_of_mem hstart, ← CriticalRadius.orbit_eq_of_mem (hplus hw)]
    simpa only [hsum'] using hrot_mem k hw'
  obtain ⟨p, a, c, ha, hc, hactive, hstep, hswitch⟩ :=
    CriticalRadius.exists_infinite_switch_walk_of_infinite_GG hm₀ hi
  let y (i : ℕ) := p - a i
  have hy (i : ℕ) : ‖y i‖ ≤ s := by simpa only [y, dist_eq_norm] using hactive i
  have hroot (i : ℕ) : ((y (i + 1) - y i) / 2) ^ m = 1 := by
    obtain ⟨k, hk⟩ := hstep i
    let u := exp (-(2 * π * I / m)) ^ k
    have hu : u ^ m = 1 := by
      dsimp only [u]
      rw [pow_right_comm, exp_rotationAngle_pow_self hm₀, one_pow]
    have he : u * ((y (i + 1) - y i) / 2) = -(c (i + 1) - c i) / 2 := by
      calc
        _ = -(u * (a (i + 1) - a i)) / 2 := by simp only [y]; ring
        _ = _ := by rw [show u * (a (i + 1) - a i) = _ from hk]
    have hpow : (-(c (i + 1) - c i) / 2) ^ m = 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hc
      rcases hc i with h₀ | h₀ <;> rcases hc (i + 1) with h₁ | h₁
      · exact (hswitch i (h₁.trans h₀.symm)).elim
      · rw [h₀, h₁]
        rw [show (-(rightCenter - leftCenter) / 2 : ℂ) = -1 by
          simp [rightCenter, leftCenter]]
        exact (even_iff_two_dvd.2 (Nat.dvd_lcm_right n 2)).neg_one_pow
      · rw [h₀, h₁, show (-(leftCenter - rightCenter) / 2 : ℂ) = 1 by
          simp [leftCenter, rightCenter], one_pow]
      · exact (hswitch i (h₁.trans h₀.symm)).elim
    rwa [← he, mul_pow, hu, one_mul] at hpow
  have hreach (i : ℕ) : F (y (i + 1)) ∈ orbit n n r R (F (y i)) := by
    obtain ⟨k, hk | hk⟩ := exists_pow_or_neg_pow_of_pow_lcm_eq_one hn₀ (hroot i)
    · have he : y i + 2 * q ^ k = y (i + 1) := by
        rw [show q ^ k = _ from hk]
        ring
      rw [← he]
      exact htranslate k (hy i) (he ▸ hy (i + 1))
    · have he : y (i + 1) + 2 * q ^ k = y i := by
        rw [show q ^ k = _ from hk]
        ring
      have hb := htranslate k (hy (i + 1))
        (show ‖y (i + 1) + 2 * q ^ k‖ ≤ s from he.symm ▸ hy i)
      rw [he] at hb
      rw [CriticalRadius.orbit_eq_of_mem hb]
      exact mem_orbit_self n n r R _
  have hmem (i : ℕ) : F (y i) ∈ orbit n n r R (F (y 0)) := by
    induction i with
    | zero => exact mem_orbit_self n n r R _
    | succ i ih =>
      rw [← CriticalRadius.orbit_eq_of_mem ih]
      exact hreach i
  apply infinite_GG_of_infinite_orbit (p := F (y 0))
  intro hfin
  refine ha ((hfin.image (fun z ↦ p - (z + 1) / t)).subset ?_)
  rintro _ ⟨i, rfl⟩
  refine ⟨F (y i), hmem i, ?_⟩
  simp only [F, y, sub_add_cancel, mul_div_cancel_left₀ _ (norm_pos_iff.1 htnorm), sub_sub_cancel]

/-- For nested disks, infinitude is equivalent to infinitude in the rescaled equal-radius
model. -/
theorem infinite_GG_nested_iff_infinite_rescaled {n : ℕ} (hn : 2 ≤ n) {r R : ℝ}
    (hR : r + 2 ≤ R) :
    Infinite (GG n n r R) ↔
      Infinite (GG (n.lcm 2) (n.lcm 2) (r / ‖1 - exp (-(2 * π * I / n))‖)
        (r / ‖1 - exp (-(2 * π * I / n))‖)) := by
  refine ⟨?_, infinite_GG_of_infinite_rescaled hn hR⟩
  intro hi
  rw [← not_finite_iff_infinite] at hi ⊢
  exact fun hf ↦ hi (finite_GG_of_finite_rescaled hn R hf)

/-- If the equal-radius model has an infinite group at some radius, a nested group is infinite
exactly when its left radius reaches the model's critical radius multiplied by the norm of one
minus the original rotation factor. -/
theorem infinite_GG_nested_iff_criticalRadius_le {n : ℕ} (hn : 2 ≤ n)
    (hne : (infiniteRadii (n.lcm 2)).Nonempty) {r R : ℝ} (hR : r + 2 ≤ R) :
    Infinite (GG n n r R) ↔
      criticalRadius (n.lcm 2) * ‖1 - exp (-(2 * π * I / n))‖ ≤ r := by
  have hn₀ : n ≠ 0 := by omega
  have hq : IsPrimitiveRoot (exp (-(2 * π * I / n))) n := by
    rw [exp_neg]
    exact (isPrimitiveRoot_exp n hn₀).inv
  have hpos : 0 < ‖1 - exp (-(2 * π * I / n))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (hq.ne_one (by omega)).symm)
  rw [infinite_GG_nested_iff_infinite_rescaled hn hR, ← mem_infiniteRadii,
    infiniteRadii_eq_Ici hne, mem_Ici, le_div_iff₀ hpos]

end TDCSG.Family

end
