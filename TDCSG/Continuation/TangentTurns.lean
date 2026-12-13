/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RadiusEndpoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Two explicit rotations of different orders
-/

@[expose] public section

open scoped ComplexConjugate

namespace TDCSG.Continuation.Tangent

noncomputable section

def q : ℂ := ⟨-399 / 401, 40 / 401⟩
def b : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
def seed : ℂ := ⟨-1 / 10, 0⟩
def shift (x : ℂ) : ℂ := x + (conj b - 1) * (q - q ^ 3)

@[simp] theorem norm_q : ‖q‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num [q]

@[simp] theorem norm_b : ‖b‖ = 1 := by
  have h : Complex.normSq b = 1 := by
    rw [Complex.normSq_apply]
    unfold b
    dsimp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [Complex.norm_def, h, Real.sqrt_one]

theorem order_b : orderOf b = 8 := by
  have hb : b ^ 2 = Complex.I := by
    rw [sq]
    apply Complex.ext <;> simp [b]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h : b ^ 2 ^ 2 = -1 := by rw [show (2 : ℕ) ^ 2 = 2 * 2 by rfl, pow_mul, hb, Complex.I_sq]
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · rw [h]
    norm_num
  · rw [pow_succ (2 : ℕ), pow_mul, h]
    norm_num

def left : Circle := ⟨q, mem_sphere_zero_iff_norm.mpr norm_q⟩

theorem pow_ne_one {n : ℕ} (hn : 0 < n) : left ^ n ≠ 1 := by
  intro h
  have he : q ^ n = 1 := by
    rw [show q = (left : ℂ) by rfl, ← Circle.coe_pow, h, Circle.coe_one]
  have hi : IsIntegral ℤ q := .of_pow hn (by rw [he]; exact isIntegral_one)
  have hj : IsIntegral ℤ (conj q) := .of_pow hn (by
    rw [← map_pow, he, map_one]
    exact isIntegral_one)
  obtain ⟨k, hk⟩ := (hi.add hj).mem_range_ratCast_iff.mp
    ⟨-798 / 401, by push_cast; apply Complex.ext <;> norm_num [q]⟩
  have hr := congrArg Complex.re hk
  norm_num [q] at hr
  have h₁ : (-2 : ℤ) < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith)
  have h₂ : k < (-1 : ℤ) := by exact_mod_cast (show (k : ℝ) < -1 by linarith)
  omega

theorem order_left : orderOf left = 0 := by
  by_contra h
  exact pow_ne_one (Nat.pos_of_ne_zero h) (pow_orderOf_eq_one _)

theorem avoid (k : ℤ) : q ^ k ≠ -1 := by
  intro h
  have he : left ^ (k * 2) = 1 := by
    apply Subtype.ext
    rw [zpow_mul, zpow_ofNat, Circle.coe_pow, Circle.coe_zpow]
    change (q ^ k) ^ 2 = 1
    rw [h]
    norm_num
  rw [zpow_eq_one_iff_modEq, order_left] at he
  simp [Int.ModEq] at he
  norm_num [he] at h

theorem dense_left : DenseRange (fun k : ℤ ↦ left ^ k) := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨x, hx⟩ := e.surjective left
  rw [AddCircle.homeomorphCircle_apply] at hx
  have ho : addOrderOf x = 0 := by
    by_contra h
    apply pow_ne_one (Nat.pos_of_ne_zero h)
    rw [← hx, ← AddCircle.toCircle_nsmul, addOrderOf_nsmul_eq_zero, AddCircle.toCircle_zero]
  have hd := e.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr ho) e.continuous
  simpa [Function.comp_def, e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
    hx] using hd

end
end TDCSG.Continuation.Tangent

end
