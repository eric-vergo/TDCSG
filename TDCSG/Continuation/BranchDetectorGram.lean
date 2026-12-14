/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

/-!
# A Gram recursion on a compact set of unit vectors
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace TDCSG.Continuation.AnalyticPath.BranchDetector

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {c : ℝ}

/-- Positive entries propagate, and each next entry is at most the previous
one times the adjacent overlap. No determinant or fractional exponent is needed. -/
theorem gram_ratio {a : ℕ → ℕ → ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hd : ∀ i, a i i = 1) (ha : ∀ i, a i (i + 1) = Real.sqrt c)
    (hr : ∀ i j, a i (j + 1) * a (i + 1) j = c * a i j * a (i + 1) (j + 1)) (i n : ℕ) :
    0 < a i (i + n) ∧ a i (i + (n + 1)) ≤ Real.sqrt c * a i (i + n) ∧ 0 < a i (i + (n + 1)) := by
  induction n generalizing i with
  | zero => simp [hd, ha, Real.sqrt_pos.2 hc]
  | succ n ih =>
    obtain ⟨hp, hb, hq⟩ := ih (i + 1)
    rw [Nat.add_right_comm i 1 n] at hp hb
    rw [Nat.add_right_comm i 1 (n + 1)] at hb hq
    have hu := (ih i).2.2
    have he := hr i (i + n + 1)
    simp only [← Nat.add_assoc] at hb hq hu ⊢
    refine ⟨hu, (mul_le_mul_iff_left₀ hp).mp ?_, pos_of_mul_pos_left ?_ hp.le⟩
    · rw [he]
      calc
        _ ≤ 1 * a i (i + n + 1) * (Real.sqrt c * a (i + 1) (i + n + 1)) := by gcongr
        _ = _ := by ring
    · rw [he]
      exact mul_pos (mul_pos hc hu) hq

/-- The recursion has no relatively compact infinite unit-vector solution
with constant transition probability strictly between zero and one. -/
theorem no_compact_chain {u : ℕ → E} (hc : 0 < c) (hc' : c < 1)
    (hu : ∀ n, ‖u n‖ = 1) {K : Set E} (hK : IsCompact K) (hm : ∀ n, u n ∈ K)
    (hr : ∀ i j, ⟪u i, u (j + 1)⟫_ℂ * ⟪u (i + 1), u j⟫_ℂ =
      (c : ℂ) * ⟪u i, u j⟫_ℂ * ⟪u (i + 1), u (j + 1)⟫_ℂ) : False := by
  let a := fun i j ↦ ‖⟪u i, u j⟫_ℂ‖
  have hd (i) : a i i = 1 := by simp [a, inner_self_eq_norm_sq_to_K, hu]
  have hrec (i j) : a i (j + 1) * a (i + 1) j = c * a i j * a (i + 1) (j + 1) := by
    simpa [a, norm_mul, abs_of_pos hc] using congrArg norm (hr i j)
  have ha (i) : a i (i + 1) = Real.sqrt c := by
    have he := hrec i i
    have hsym : a (i + 1) i = a i (i + 1) := norm_inner_symm _ _
    rw [hsym, hd, hd, mul_one, mul_one, ← sq] at he
    exact (Real.sqrt_eq_iff_mul_self_eq hc.le (norm_nonneg _)).mpr
      (by rw [← sq, he]) |>.symm
  have hb (i j) (h : i < j) : a i j ≤ Real.sqrt c := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show i  +  1 ≤ j from h)
    rw [Nat.add_right_comm i 1 n]
    refine (gram_ratio hc hc'.le hd ha hrec i n).2.1.trans (mul_le_of_le_one_right
      (Real.sqrt_nonneg _) ?_)
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by simp [hu])
  obtain ⟨v, _, φ, hφ, hl⟩ := hK.tendsto_subseq hm
  have hv : ‖v‖ = 1 := tendsto_nhds_unique hl.norm (by simp [hu])
  have ht := (hl.inner (𝕜 := ℂ) (hl.comp (tendsto_add_atTop_nat 1))).norm
  have hl' := le_of_tendsto ht (Eventually.of_forall fun n ↦ hb _ _ (hφ (Nat.lt_succ_self n)))
  have hs : Real.sqrt c < 1 := by simpa using Real.sqrt_lt_sqrt hc.le hc'
  exact hs.not_ge (by simpa [inner_self_eq_norm_sq_to_K, hv] using hl')

end

end TDCSG.Continuation.AnalyticPath.BranchDetector
