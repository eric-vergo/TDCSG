/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.HeightSigns
import TDCSG.Supercritical.HeightAngles
import Mathlib.Data.ZMod.Units

/-!
# Joint conjugation and a fixed second rotation

Lift a unit of the first order to the joint order. This preserves the sign
test for three adjacent directions and prevents the conjugate of a nonidentity
second rotation from becoming the identity.
-/

public section

open Complex TDCSG.CriticalRadius
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.Height.Mixed

variable {m n k : ℕ}

/-- Choose the exponent so that three consecutive directions in the first
chart have conjugates on both sides of every line through the origin. -/
theorem exists_exponent (hn : 20 ≤ n) (hm : 3 ≤ m) :
    ∃ k : ℕ, k.Coprime (n.lcm m) ∧
      (Letter.factor n .a ^ k).im ≠ 0 ∧ (Letter.factor n .a ^ k).re < 0 := by
  obtain ⟨p, hp, hr⟩ := exists_embedding (by omega : 13 ≤ n)
  let : NeZero (n.lcm m) := ⟨(Nat.lcm_pos (by omega) (by omega)).ne'⟩
  let : NeZero n := ⟨by omega⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (Nat.dvd_lcm_left n m) (ZMod.unitOfCoprime p hp)
  have he : u.val.val ≡ p [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [ZMod.unitsMap_def] using congrArg Units.val hu
  let ω := Letter.factor n .a
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_factor (by omega)
  refine ⟨u.val.val, ZMod.val_coe_unit_coprime u, ?_⟩
  rw [pow_eq_pow_of_modEq he hω.pow_eq_one]
  refine ⟨?_, (hr.resolve_right (fun h ↦ by omega)).1⟩
  intro h
  apply (hω.pow_of_coprime p hp).pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega)
  have hw : ‖ω ^ p‖ = 1 := Annulus.norm_factor_pow n p
  have hc : (ω ^ p)⁻¹ = ω ^ p := by
    rw [inv_eq_conj hw]
    change (ω ^ p).im = 0 at h
    apply Complex.ext <;> simp only [conj_re, conj_im, h, neg_zero]
  rw [sq]
  nth_rw 1 [← hc]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero))

/-- A nontrivial counterclockwise rotation stays nontrivial under a unit. -/
theorem rotation_root (hm : 3 ≤ m) (hk : k.Coprime m) {q : ℕ} (hq : 0 < q) (hq' : q < m) :
    let β := π * q / m
    exp (((2 * β : ℝ) : ℂ) * I) ^ m = 1 ∧ exp (((2 * β : ℝ) : ℂ) * I) ^ k ≠ 1 := by
  intro β
  have hω := isPrimitiveRoot_factor (by omega : m ≠ 0)
  have he : exp (((2 * β : ℝ) : ℂ) * I) = (Letter.factor m .a ^ q)⁻¹ := by
    rw [Letter.factor, ← exp_nat_mul, ← exp_neg]
    unfold β
    push_cast
    ring_nf
  rw [he, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm q m, mul_comm q k,
    pow_mul, pow_mul, hω.pow_eq_one, one_pow, inv_one, inv_ne_one]
  exact ⟨rfl, (hω.pow_of_coprime k hk).pow_ne_one_of_pos_of_lt hq.ne' hq'⟩

/-- Turning counterclockwise by `⌊m/7⌋` steps gives twice a half-angle
in the required interval, and its conjugate is nontrivial. -/
theorem exists_rotation (hm : 7 ≤ m) (hk : k.Coprime m) :
    ∃ β : ℝ, π / 14 ≤ β ∧ β ≤ π / 7 ∧
      exp (((2 * β : ℝ) : ℂ) * I) ^ m = 1 ∧ exp (((2 * β : ℝ) : ℂ) * I) ^ k ≠ 1 := by
  let q := m / 7
  let β := π * q / m
  have hm' : (0 : ℝ) < m := by positivity
  have hq : m ≤ 14 * q := by unfold q; omega
  have hq' : 7 * q ≤ m := by unfold q; omega
  refine ⟨β, ?_, ?_, ?_⟩
  · unfold β
    rw [le_div_iff₀ hm']
    have h : (m : ℝ) ≤ 14 * q := by exact_mod_cast hq
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  · unfold β
    rw [div_le_iff₀ hm']
    have h : 7 * (q : ℝ) ≤ m := by exact_mod_cast hq'
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  exact rotation_root (by omega) hk (by unfold q; omega) (by unfold q; omega)

end TDCSG.Supercritical.Height.Mixed
