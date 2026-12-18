/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.MixedHeightWindows
public import TDCSG.Supercritical.MixedHeightExponent

/-!
# The universal overlap bound when one order is at least twenty

In the first chart take three adjacent powers near a thirty-degree
counterclockwise offset. For each, use the same relative turn in the
second chart. All three paths stay in the annulus. Their conjugate
displacements differ by successive powers of a nonreal unit with negative
real part, so at least one displacement increases the height.
-/

public section

open Complex TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical

variable {m n k : ℕ}

namespace Height.Mixed

private theorem shifted_angle {u z : ℂ} {δ : ℝ}
    (h : u * conj z = (‖z‖ : ℂ) * exp (δ * I)) (p : ℤ) :
    u * Letter.factor n .a ^ p * conj z =
      (‖z‖ : ℂ) * exp (((δ - p * (2 * (π / n)) : ℝ) : ℂ) * I) := by
  rw [mul_right_comm, h, Letter.factor, ← exp_int_mul, mul_assoc, ← exp_add]
  push_cast
  ring_nf

/-- Choose a positive conjugate displacement near any target angle.
The second rotation `q` is fixed and has a nonidentity conjugate. -/
theorem positive_pair (hn : 20 ≤ n) (hi : (Letter.factor n .a ^ k).im ≠ 0)
    (hr : (Letter.factor n .a ^ k).re < 0) {v q : ℂ} (hv' : ‖v‖ = 1)
    (hq' : q ^ k ≠ 1) (z : ℂ) (γ : ℝ) :
    ∃ (e : ℂ) (θ : ℝ), (e / v) ^ n = 1 ∧ ‖e‖ = 1 ∧
      e * conj z = (‖z‖ : ℂ) * exp (θ * I) ∧ |θ - γ| ≤ 3 * (π / n) ∧
      (e ^ k).re < ((e * q) ^ k).re := by
  let ω := Letter.factor n .a
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_factor (by omega)
  have hw : ‖ω ^ k‖ = 1 := Annulus.norm_factor_pow n k
  have hv₀ := norm_ne_zero_iff.mp (hv'.trans_ne one_ne_zero)
  obtain ⟨j, δ, hd, he⟩ := nearest (by omega : 7 ≤ n) (z * conj v) γ
  let u := ω ^ j * v
  have hu : ‖u‖ = 1 := by rw [norm_mul, Annulus.norm_factor_pow, hv', one_mul]
  have hu₀ := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hu' : u * conj z = (‖z‖ : ℂ) * exp (δ * I) := by
    rw [map_mul, starRingEnd_self_apply, mul_comm (conj z), ← mul_assoc, norm_mul, norm_conj,
      hv', mul_one] at he
    exact he
  have h₀ : u ^ k * (q ^ k - 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hu₀) (sub_ne_zero.mpr hq')
  obtain ⟨p, hp, hp', hgain⟩ := triple h₀ hw hi hr
  let e := u * ω ^ p
  have he' : ‖e‖ = 1 := by
    have hω' : ‖ω‖ = 1 := by unfold ω; rw [Letter.factor, norm_exp_rotationAngle]
    rw [norm_mul, hu, norm_zpow, hω', one_zpow, one_mul]
  refine ⟨e, δ - p * (2 * (π / n)), ?_, he', shifted_angle hu' p, ?_, ?_⟩
  · rw [show e / v = ω ^ j * ω ^ p by unfold e u; field_simp,
      mul_pow, ← pow_mul, mul_comm j, pow_mul, hω.pow_eq_one, one_pow, one_mul,
      ← zpow_natCast, ← zpow_mul, mul_comm p, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
  · obtain ⟨hl, hh⟩ := abs_le.mp hd
    have hp₁ : -(1 : ℝ) ≤ p := by exact_mod_cast hp
    have hp₂ : (p : ℝ) ≤ 1 := by exact_mod_cast hp'
    have ha : 0 < π / n := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  · have hdif : (e * q) ^ k - e ^ k = u ^ k * (q ^ k - 1) * (ω ^ k) ^ p := by
      unfold e
      rw [mul_pow, mul_pow, ← zpow_natCast (ω ^ p), ← zpow_mul, mul_comm p, zpow_mul,
        zpow_natCast]
      ring
    rw [← hdif, sub_re] at hgain
    exact sub_pos.mp hgain

/-- When the first order is at least twenty, a joint unit works for all
orientations and all points in the annulus. -/
theorem exists_twoSwitches (hn : 20 ≤ n) (hm : 7 ≤ m) :
    ∃ k, k.Coprime (n.lcm m) ∧ TwoSwitches n m k := by
  obtain ⟨k, hk, hi, hr⟩ := exists_exponent hn (by omega : 3 ≤ m)
  obtain ⟨β, hl, hh, hq, hq'⟩ := exists_rotation hm
    (hk.of_dvd_right (Nat.dvd_lcm_right n m))
  let q := exp (((2 * β : ℝ) : ℂ) * I)
  refine ⟨k, hk, ?_⟩
  intro v z hv hz
  have hv' := norm_eq_one_of_pow_eq_one hv (Nat.lcm_pos (by omega) (by omega)).ne'
  obtain ⟨e, θ, he, he', heq, hd, gain⟩ := positive_pair hn hi hr hv' hq' z (π / 6)
  have hb : π / n ≤ π / 20 := by gcongr; exact_mod_cast hn
  obtain ⟨h₁, h₂⟩ := abs_le.mp hd
  obtain ⟨hA, hB⟩ := safe_pair hz he' heq hl hh (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  have he₀ := norm_ne_zero_iff.mp (he'.trans_ne one_ne_zero)
  exact ⟨e, e * q, he, hA, by rwa [mul_div_cancel_left₀ _ he₀], hB, gain⟩

end Height.Mixed

open Height.Mixed

/-- Every seed of the closed overlap has infinite orbit at radius `1.98`
when the order on the right is at least twenty and the other at least seven. -/
theorem overlapSuperRadius_le_of_twenty_le_right (hm : 7 ≤ m) (hn : 20 ≤ n) :
    overlapSuperRadius m n ≤ 1.98 := by
  obtain ⟨k, hk, h⟩ := exists_twoSwitches hn hm
  exact overlap_le_of_twoSwitches hm (by omega) (Or.inr ⟨rfl, rfl⟩) hk h

/-- The same bound with the larger lower bound on the left. -/
theorem overlapSuperRadius_le_of_twenty_le_left (hm : 20 ≤ m) (hn : 7 ≤ n) :
    overlapSuperRadius m n ≤ 1.98 := by
  obtain ⟨k, hk, h⟩ := exists_twoSwitches hm hn
  exact overlap_le_of_twoSwitches (by omega) hn (Or.inl ⟨rfl, rfl⟩) hk h

end TDCSG.Supercritical

