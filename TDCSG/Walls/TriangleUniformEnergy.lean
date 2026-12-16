/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformAction
public import TDCSG.Walls.TriangleUniformGrid

/-!
# Uniform dyadic bounds in the original translation action
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {K n U : ℝ} {P : Poly} {u v w : ℂ} {a b c : ℝ}

private theorem integrate {L r : ℕ} {d W z : ℝ} {R : Poly}
    (hL : 0 < L) (hr : 2 * r < L) (hp : Inside P r)
    (hn : 0 < n) (hu : 0 < U) (hz : 0 ≤ z)
    (hm : n * U * ∑ j ∈ grid L, ‖sample hL j R‖ ≤ K * L ^ 2)
    (hc : ∀ j, Control (sample hL j) d W P (z * ‖sample hL j R‖)) :
    n * U * energy d W P ≤ 3000 ^ 2 * K * z := by
  apply le_of_mul_le_mul_right _ (show 0 < (L : ℝ) ^ 2 by positivity)
  rw [mul_assoc, weighted_parseval hL hr hp]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hc j)
    (by positivity : 0 ≤ n * U)).trans ?_
  rw [← mul_sum, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hm hz]

/-- Anisotropic Parseval controls at both widths. -/
theorem energies (hc : 0 < c) (hcb : c ≤ b)
    (hg : a < b + c) (hs : a + b + c = 1)
    (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c)
    (k : ℕ) (hm : ∀ L : ℕ, ∀ hL : 0 < L, 8 * 2 ^ k ≤ L →
      let n : ℝ := (2 ^ k : ℕ)
      n * width n a b c *
        ∑ j ∈ grid L, ‖sample hL j (remainder (symbol u v w) (dual u v w) k)‖ ≤ K * L ^ 2) :
    let n : ℝ := (2 ^ k : ℕ)
    let U := width n a b c
    n * U * energy 0 (1 + n * c) (half (symbol u v w) (dual u v w) k) ≤ 3000 ^ 2 * K ∧
      n * U * energy (c / b) U (inverseStep (symbol u v w) (dual u v w) k) ≤
        3000 ^ 2 * K * n ^ 2 := by
  intro n U
  have hn : 0 < n := by unfold n; positivity
  have hU : 0 < U := by unfold U width; positivity
  let L := 72 * 2 ^ k + 1
  have hL : 0 < L := Nat.succ_pos _
  have hr : 2 * (36 * 2 ^ k) < L := by unfold L; omega
  have hmean := hm L hL (by unfold L; omega)
  have hP (j : ℕ × ℕ) : ‖sample hL j (symbol u v w)‖ ≤ 1 := symbol_bound hu hv hw hs
  constructor
  · rw [← mul_one (3000 ^ 2 * K)]
    refine integrate hL hr (half_inside (inside_symbol ..) (inside_dual ..) k)
      hn hU zero_le_one hmean ?_
    intro j
    rw [one_mul]
    apply (controls (hP j) dual_ev norm_diff_dual k (show 0 < 1 + n * c by positivity) ?_).1
    rw [diff_symbol, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, hw, norm_root hL,
      mul_one]
    change n * c ≤ 2 * (1 + n * c) * (1 + n * ‖sample hL j (symbol u v w)‖)
    exact le_trans (by nlinarith : n * c ≤ 2 * (1 + n * c))
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine integrate hL hr (inverse_inside (inside_symbol ..) (inside_dual ..) k)
      hn hU (sq_nonneg _) hmean ?_
    intro j
    exact (controls (hP j) dual_ev norm_diff_dual k hU
      (tilt_scale hn.le hc hg (norm_nonneg _) (tilt hc hcb hu hv hw))).2

/-- A bound linear in the dyadic scale for inverse coefficient mass. -/
theorem inverse_mass {k : ℕ} (hk : 0 < K) (hU : 1 ≤ U)
    (hp : Inside P (36 * 2 ^ k))
    (he : ((2 ^ k : ℕ) : ℝ) * U * energy c U P ≤ K * ((2 ^ k : ℕ) : ℝ) ^ 2) :
    ∑ i ∈ P.coeff.support, ‖P.coeff i‖ ≤ 584 * (K + 1) * ((2 ^ k : ℕ) : ℝ) := by
  let n : ℝ := (2 ^ k : ℕ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))
  have hu : 0 < U := by linarith
  have hm := mass (d := c) hU hp
  rw [Nat.cast_mul, Nat.cast_ofNat] at hm
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  apply hm.trans
  have h : (2 * (36 * n) + 1) * (8 * U) ≤ 584 * (n * U) := by nlinarith
  refine (mul_le_mul_of_nonneg_left h (energy_nonneg ..)).trans ?_
  have hK : 584 * K ≤ (584 * (K + 1)) ^ 2 := by nlinarith [sq_nonneg K]
  linarith only [he, mul_le_mul_of_nonneg_right hK (sq_nonneg n)]

/-- The two widths differ by at most the square root of the scale. -/
theorem width_comparison {R : ℝ} (hr : 1 ≤ R) (hn : n = R ^ 2)
    (hc : 0 < c) (hc' : c ≤ 1) :
    1 + n * c ≤ R * width n a b c := by
  have hn' : 0 < n := by rw [hn]; positivity
  have h : n * c ≤ R * √(n * c) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow R, Real.sq_sqrt (by positivity), ← hn]
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hn'.le hc') (show 0 ≤ n * c by positivity)]
  unfold width
  linarith only [h, hr, show 0 ≤ R * n * √(c * (b + c - a)) by positivity]

theorem half_act {p q : ℂ} {f : ℂ → ℂ} {M R : ℝ}
    (hp : p ≠ 0) (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M) (x : ℂ)
    {r : ℕ} (hi : Inside P r) (hr : 1 ≤ R) (hn : n = R ^ 2)
    (hc : 0 < c) (hc' : c ≤ 1)
    (he : n * width n a b c * energy 0 (1 + n * c) P ≤ K) :
    ‖act p q (P ^ 2) f x‖ ≤ 8 * K * (M / R) := by
  have hn' : 0 < n := by rw [hn]; positivity
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have hw : 1 ≤ 1 + n * c := le_add_of_nonneg_right (by positivity)
  apply (square_act hw hi hp hf hm x).trans
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right
    (width_comparison (a := a) (b := b) hr hn hc hc') (show 0 ≤ R by linarith)
  rw [mul_right_comm R, ← sq, ← hn] at hh
  have ht := (mul_le_mul_of_nonneg_right hh (energy_nonneg 0 (1 + n * c) P)).trans he
  linarith only [mul_le_mul_of_nonneg_right ht hM]
end

end TDCSG.Walls.TriangleUniform
