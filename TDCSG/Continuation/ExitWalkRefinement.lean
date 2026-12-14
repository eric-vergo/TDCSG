/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ExitWalk

/-!
# Refining the walk substitutes a midpoint exit clock

For every positive integer refinement, the fine generating function is the
coarse one evaluated at the midpoint generating function of a single cell.
-/

@[expose] public section

open TDCSG.Continuation.ReturnResolvent

namespace TDCSG.Continuation.ExitWalk

noncomputable section

variable {N j l : ℕ} {w : ℝ}

theorem hasSum_interval (hj : j ≤ N) (hw : 0 ≤ w) :
    HasSum (fun t ↦ mass N j t * (2 * w / (1 + w ^ 2)) ^ t) (kernel N j w) := by
  have hz : 2 * w / (1 + w ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (w - 1)]
  have hr := (mul_le_of_le_one_left (rate_nonneg N) hz).trans_lt (rate_lt_one N)
  have hd : 1 + (w : ℂ) ^ N ≠ 0 := by exact_mod_cast (show 1 + w ^ N ≠ 0 by positivity)
  have he : 2 * w / (1 + w ^ 2) * (1 + w ^ 2) = 2 * w :=
    div_mul_cancel₀ _ (by positivity)
  have hs := hasSum_kernel hj (by positivity) hr hd (by exact_mod_cast he)
  simpa only [kernel, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_div, Complex.ofReal_re] using hs

/-- The clock transform of an individual coarse step. -/
theorem hasSum_midpoint (l : ℕ) (hw : 0 ≤ w) :
    HasSum (fun t ↦ mass (2 * l) l t * (2 * w / (1 + w ^ 2)) ^ t)
      (2 * w ^ l / (1 + (w ^ l) ^ 2)) := by
  have hs := hasSum_interval (N := 2 * l) (j := l) (by omega) hw
  rw [kernel, show 2 * l - l = l by omega, ← two_mul, mul_comm 2 l, pow_mul] at hs
  simpa only [mul_comm 2 l] using hs

/-- Exact composition of probability generating functions. The zero refinement
also obeys this identity, with the entire fine interval reduced to one point. -/
theorem hasSum_refinement (hj : j ≤ N) (l : ℕ) (hw : 0 ≤ w) :
    let z := 2 * w / (1 + w ^ 2)
    HasSum (fun t ↦ mass (l * N) (l * j) t * z ^ t)
      (∑' s, mass N j s * (∑' t, mass (2 * l) l t * z ^ t) ^ s) := by
  dsimp only
  simp_rw [(hasSum_midpoint l hw).tsum_eq, (hasSum_interval hj (pow_nonneg hw l)).tsum_eq]
  simpa only [kernel, ← Nat.mul_sub, pow_mul] using
    hasSum_interval (Nat.mul_le_mul_left l hj) hw

end

end TDCSG.Continuation.ExitWalk
