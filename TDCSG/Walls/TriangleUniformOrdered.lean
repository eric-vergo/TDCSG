/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformEnergy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Uniform cubic bound for three ordered magnitudes
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

/-- The even dyadic levels provide every dyadic balancing length. -/
theorem dyadic : ∃ C : ℝ, 0 < C ∧
    ∀ {u v w p q : ℂ}, p ≠ 0 → 0 < ‖w‖ → ‖w‖ ≤ ‖v‖ → ‖v‖ ≤ ‖u‖ →
      ‖u‖ < ‖v‖ + ‖w‖ → ‖u‖ + ‖v‖ + ‖w‖ = 1 →
      ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
        (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
        ∀ x, ∀ k : ℕ, ‖f x‖ ≤ C * (M / (2 : ℝ) ^ k + ((2 : ℝ) ^ k) ^ 2 * ε) := by
  obtain ⟨K, hk, h⟩ := mean
  let B := 3000 ^ 2 * K
  let C := 584 * (B + 1)
  have hb : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro u v w p q hp hc hcb hba hg hs f M ε hf hm he x k
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have h₁ (j : ℕ) := energies hc hcb hg hs (u := u) (v := v) (w := w) rfl rfl rfl j
    (h hc hcb hba hg hs rfl rfl rfl j)
  have h₂ (j : ℕ) :
      ∑ i ∈ (inverseStep (symbol u v w) (dual u v w) j).coeff.support,
        ‖(inverseStep (symbol u v w) (dual u v w) j).coeff i‖ ≤ C * ((2 ^ j : ℕ) : ℝ) := by
    refine inverse_mass hb ?_ (inverse_inside (inside_symbol ..) (inside_dual ..) j) (h₁ j).2
    unfold width
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have h₃ : ∀ z, ‖act p q (symbol u v w) f z‖ ≤ ε := by simpa only [symbol_act] using he
  have herr := error hC h₃ h₂ x (k + k)
  have hr : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hn : ((2 ^ (k + k) : ℕ) : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [pow_add, ← sq]
    push_cast
    rfl
  have hrem := half_act (q := q) hp hf hm x
    (half_inside (inside_symbol ..) (inside_dual ..) (k + k)) hr hn hc
    (by linarith [norm_nonneg u, norm_nonneg v]) (h₁ (k + k)).1
  rw [hn] at herr
  refine (norm_le_norm_sub_add (f x) _).trans ((add_le_add herr hrem).trans ?_)
  have h₄ : 8 * B ≤ C := by unfold C; linarith
  linarith only [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ M / (2 : ℝ) ^ k by positivity)]

/-- Balancing a first-order tail against a second-order noise term. -/
theorem cubic {x M ε C : ℝ} (hx : 0 ≤ x) (hm : x ≤ M) (he : 0 ≤ ε) (hc : 0 < C)
    (h : ∀ k : ℕ, x ≤ C * (M / (2 : ℝ) ^ k + ((2 : ℝ) ^ k) ^ 2 * ε)) :
    x ^ 3 ≤ 2 * C * (4 * (C + 1)) ^ 2 * M ^ 2 * ε := by
  have hM := hx.trans hm
  rcases hx.eq_or_lt with hz | hx'
  · rw [← hz]
    norm_num
    positivity
  have hratio : 1 ≤ 2 * (C + 1) * M / x := by
    rw [le_div_iff₀ hx']
    nlinarith
  obtain ⟨k, hl, hu⟩ := exists_nat_pow_near hratio (show (1 : ℝ) < 2 by norm_num)
  rw [le_div_iff₀ hx'] at hl
  rw [div_lt_iff₀ hx'] at hu
  let R : ℝ := 2 ^ (k + 1)
  have hr : 0 < R := by unfold R; positivity
  have ht : 2 * C * (M / R) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ hr]
    change 2 * (C + 1) * M < R * x at hu
    linarith
  have h₁ : x ≤ 2 * C * R ^ 2 * ε := by
    have hk : x ≤ C * (M / R + R ^ 2 * ε) := h (k + 1)
    linarith
  have h₂ : R * x ≤ 4 * (C + 1) * M := by unfold R; rw [pow_succ]; linarith
  calc
    x ^ 3 ≤ 2 * C * R ^ 2 * ε * x ^ 2 := by
      rw [show x ^ 3 = x * x ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = 2 * C * (R * x) ^ 2 * ε := by ring
    _ ≤ 2 * C * (4 * (C + 1) * M) ^ 2 * ε := by gcongr
    _ = _ := by ring

/-- One cubic constant over the open ordered triangle, allowing arbitrary
phases and arbitrary relations between the two displacements. -/
theorem ordered : ∃ K : ℝ, 0 < K ∧ Ordered K := by
  obtain ⟨C, hc, h⟩ := dyadic
  refine ⟨2 * C * (4 * (C + 1)) ^ 2, by positivity, ?_⟩
  intro u v w p q hp hw hv hu hg hs f M ε hf hm he x
  exact cubic (norm_nonneg _) ((hf.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm)
    ((norm_nonneg _).trans (he x)) hc (h hp hw hv hu hg hs hf hm he x)
end

end TDCSG.Walls.TriangleUniform
