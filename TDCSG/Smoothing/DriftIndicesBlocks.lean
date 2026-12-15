/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Smoothing.DriftIndicesBasic

/-!
# Forced disagreements on arbitrary prefixes with a single switch
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.DriftIndices

open Finset Walls.PulseDuration

/-- Only one of the four short rows can switch, and it switches at most once. -/
def tally (a b : ℕ) (r n : Bool) (k L : ℕ) :=
  count L (fun i ↦ forced a b r n k i = true)

variable (a : Fin 4) (b : Fin 8) (r n : Bool)

private theorem ends (k : Fin 9) :
    (if n then 0 else 1) ≤ tally a b r n k 7 ∧ 1 ≤ tally a b r n k 8 ∧
      (k.val = 0 ∨ k.val = 8 → 2 ≤ tally a b r n k 8) := by
  revert a b r n k
  decide +kernel

private theorem split_tally (k L R : ℕ) :
    tally a b r n k (L + R) = tally a b r n k L +
      tally ((L + a) % 4) ((L + b) % 8) r n (k - L) R := by
  unfold tally
  rw [count_sum, sum_range_add, count_sum, count_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have he : forced a b r n k (L + i) =
      forced ((L + a) % 4) ((L + b) % 8) r n (k - L) i := by
    simp only [forced, shortRow, Nat.add_mod_mod,
      show L + i + a = i + (L + a) by omega, show L + i + b = i + (L + b) by omega,
      show L + i < k ↔ i < k - L by omega]
  simp only [he]

private theorem cap (k L : ℕ) (hk : 8 ≤ k) (hL : L ≤ 8) :
    tally a b r n k L = tally a b r n 8 L := by
  unfold tally count
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  apply and_congr_right
  intro hi
  simp [forced, show i < k by omega, show i < 8 by omega]

/-- Remove a whole constant block on the side of the switch where one fits. -/
theorem peel (t k L : ℕ) (hL : L = 7 ∨ L = 8) :
    2 * t + (if n ∧ L = 7 then 0 else 1) ≤ tally a b r n k (8 * t + L) := by
  induction t generalizing k with
  | zero =>
    have h₀ : (if n ∧ L = 7 then 0 else 1) ≤ tally a b r n (min k 8) L := by
      have h := ends a b r n ⟨min k 8, by omega⟩
      rcases hL with rfl|rfl
      · simpa using h.1
      simpa using h.2.1
    simp only [Nat.mul_zero, zero_add]
    rcases le_or_gt k 8 with hk|hk
    · rwa [min_eq_left hk] at h₀
    rw [min_eq_right hk.le] at h₀
    rwa [cap a b r n k L hk.le (by omega)]
  | succ t ih =>
    rcases le_or_gt 8 k with hk|hk
    · rw [show 8 * (t + 1) + L = 8 + (8 * t + L) by omega, split_tally,
        cap a b r n k 8 hk le_rfl, show (8 + a.val) % 4 = a by omega,
        show (8 + b.val) % 8 = b by omega]
      have hu : 2 ≤ tally a b r n 8 8 := (ends a b r n 8).2.2 (.inr rfl)
      specialize ih (k - 8)
      omega
    let u := 8 * t + L
    rw [show 8 * (t + 1) + L = u + 8 by unfold u; omega, split_tally,
      Nat.sub_eq_zero_of_le (show k ≤ u by unfold u; omega)]
    have hu : 2 ≤ tally ((u + a) % 4) ((u + b) % 8) r n 0 8 :=
      (ends ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩ r n 0).2.2 (.inl rfl)
    specialize ih k
    unfold u at *
    omega

end TDCSG.Smoothing.DriftIndices
