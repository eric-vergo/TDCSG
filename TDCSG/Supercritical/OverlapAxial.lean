/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.Basic
import TDCSG.CriticalRadius.RadiusLens
import TDCSG.SmallRadii
import TDCSG.Supercritical.Domains

/-!
# An axial obstruction to infinitude throughout the overlap

An axial rim seed can be trapped in the two finite rotation cycles through it.
Its circle about the second centre is tangent to the first disk.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {s : ℝ} {c d e : ℂ}

private theorem turn_power_pow (hk : 3 ≤ m) (i : ℕ) :
    (exp (-(2 * π * I / m)) ^ i) ^ m = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, exp_rotationAngle_pow_self (by omega), one_pow]

private theorem cos_step_lt_one (hk : 3 ≤ m) : Real.cos (2 * (π / m)) < 1 := by
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast hk
  have ha : 2 * (π / (m : ℝ)) ≤ π := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (m : ℝ))]
    nlinarith [Real.pi_pos]
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) ha (by positivity)

private theorem norm_mul_sub_two_sq {a : ℝ} (ha : 0 ≤ a) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(a : ℂ) * u - 2‖ ^ 2 = a ^ 2 + 4 - 4 * a * u.re := by
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, hu, mul_one, Complex.norm_ofNat,
    map_ofNat, mul_assoc]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem exists_axial_cover (hm : 3 ≤ m) (hn : 3 ≤ n) (hs : 1 < s) (hs' : s < 2)
    (he : ‖e‖ = 1) (hcd : d = c + 2 * e)
    (hbad : s * Real.cos (2 * (π / m)) < 1) :
    ∃ p ∈ closedBall c s ∩ closedBall d s, ∃ S : Set ℂ, S.Finite ∧ p ∈ S ∧
      diskPerm m c s ∈ preserving S ∧ diskPerm n d s ∈ preserving S := by
  let p := c + (s : ℂ) * e
  have hpc : p - c = (s : ℂ) * e := add_sub_cancel_left _ _
  have hpd : p - d = ((s - 2 : ℝ) : ℂ) * e := by
    rw [hcd, ofReal_sub, ofReal_ofNat, sub_mul]
    dsimp [p]
    ring
  have hp : p ∈ closedBall c s ∩ closedBall d s := by
    constructor
    · rw [mem_closedBall, dist_eq_norm, hpc, norm_mul, he, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ s)]
    · rw [mem_closedBall, dist_eq_norm, hpd, norm_mul, he, mul_one, Complex.norm_real,
        Real.norm_of_nonpos (by linarith : s - 2 ≤ 0)]
      linarith
  have hleft {q : ℂ} (hq : q ∈ rotOrbit m c p) (hqd : q ∈ closedBall d s) : q = p := by
    obtain ⟨i, rfl⟩ := hq
    let u := exp (-(2 * π * I / m)) ^ i
    have hu : u ^ m = 1 := turn_power_pow hm i
    change (rotation m c)^[i] p = p
    rw [iterate_rotation]
    change c + u * (p - c) = p
    by_cases hu' : u = 1
    · rw [hu', one_mul]
      abel
    exfalso
    have hnorm : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hu (by omega)
    have hdist : dist ((rotation m c)^[i] p) d = ‖(s : ℂ) * u - 2‖ := by
      rw [iterate_rotation, dist_eq_norm, hpc]
      change ‖c + u * ((s : ℂ) * e) - d‖ = _
      rw [hcd, show c + u * ((s : ℂ) * e) - (c + 2 * e) =
        ((s : ℂ) * u - 2) * e by ring, norm_mul, he, mul_one]
    have hq : ‖(s : ℂ) * u - 2‖ ≤ s := hdist ▸ mem_closedBall.mp hqd
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [norm_mul_sub_two_sq (by linarith : 0 ≤ s) hnorm] at hsq
    have hlt := (mul_le_mul_of_nonneg_left (CriticalRadius.re_turn_le hm hu hu')
      (by linarith : 0 ≤ s)).trans_lt hbad
    nlinarith
  have hright {q : ℂ} (hq : q ∈ rotOrbit n d p) (hqc : q ∈ closedBall c s) : q = p := by
    obtain ⟨i, rfl⟩ := hq
    let u := exp (-(2 * π * I / n)) ^ i
    have hu : u ^ n = 1 := turn_power_pow hn i
    change (rotation n d)^[i] p = p
    rw [iterate_rotation]
    change d + u * (p - d) = p
    by_cases hu' : u = 1
    · rw [hu', one_mul]
      abel
    exfalso
    have hnorm : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one hu (by omega)
    have hdist : dist ((rotation n d)^[i] p) c = ‖((2 - s : ℝ) : ℂ) * u - 2‖ := by
      rw [iterate_rotation, dist_eq_norm, hpd]
      change ‖d + u * (((s - 2 : ℝ) : ℂ) * e) - c‖ = _
      push_cast
      rw [hcd, show c + 2 * e + u * (((s : ℂ) - 2) * e) - c =
        (2 - (2 - (s : ℂ)) * u) * e by ring, norm_mul, he, mul_one, norm_sub_rev]
    have hq : ‖((2 - s : ℝ) : ℂ) * u - 2‖ ≤ s := hdist ▸ mem_closedBall.mp hqc
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [norm_mul_sub_two_sq (by linarith : 0 ≤ 2 - s) hnorm] at hsq
    have hlt := (CriticalRadius.re_turn_le hn hu hu').trans_lt (cos_step_lt_one hn)
    nlinarith [mul_pos (sub_pos.mpr hs') (sub_pos.mpr hlt)]
  let S := rotOrbit m c p ∪ rotOrbit n d p
  have hS : S.Finite := (finite_rotOrbit _ _ _).union (finite_rotOrbit _ _ _)
  refine ⟨p, hp, S, hS, .inl (mem_rotOrbit_self _ _ _), ?_, ?_⟩
  · apply diskPerm_mem_preserving_of_finite hS
    intro q hq hqc
    exact .inl (rotation_mem_rotOrbit (hq.elim id fun hq' ↦
      (hright hq' hqc).symm ▸ mem_rotOrbit_self _ _ _))
  · apply diskPerm_mem_preserving_of_finite hS
    intro q hq hqd
    exact .inr (rotation_mem_rotOrbit (hq.elim (fun hq' ↦
      (hleft hq' hqd).symm ▸ mem_rotOrbit_self _ _ _) id))

/-- Below radius two, universal infinitude on the closed overlap imposes the
full-step cosine bound on each of the two turns. -/
theorem AllInfinite.axial_cos_bounds (hm : 3 ≤ m) (hn : 3 ≤ n) (hs' : s < 2)
    (h : AllInfinite m n s (overlap s)) :
    1 ≤ s * Real.cos (2 * (π / m)) ∧ 1 ≤ s * Real.cos (2 * (π / n)) := by
  have hs : 1 < s := lt_of_not_ge fun hs ↦ (overlap_obstructions_of_le_one hs m n).2.1 h
  constructor
  · by_contra! hb
    obtain ⟨p, hp, S, hS, hpS, hA, hB⟩ := exists_axial_cover (c := leftCenter)
      (d := rightCenter) hm hn hs hs' (norm_one : ‖(1 : ℂ)‖ = 1)
      (by norm_num [leftCenter, rightCenter]) hb
    exact h.2 p hp (hS.subset (orbit_subset hpS hA hB))
  · by_contra! hb
    obtain ⟨p, ⟨hpB, hpA⟩, S, hS, hpS, hB, hA⟩ := exists_axial_cover (c := rightCenter)
      (d := leftCenter) hn hm hs hs' (by simp : ‖(-1 : ℂ)‖ = 1)
      (by norm_num [leftCenter, rightCenter]) hb
    exact h.2 p ⟨hpA, hpB⟩ (hS.subset (orbit_subset hpS hA hB))

end TDCSG.Supercritical
