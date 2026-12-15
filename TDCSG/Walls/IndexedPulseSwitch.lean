/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Walls.IndexedPulseFinite

/-!
# Return of the adjacent term at the even cutoffs
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset PulseDuration EdgeCrossover PulseCutoff

variable {h : ℕ}

private theorem square_mod (h : ℕ) : h * h % 4 = h % 2 := by
  have hv : ∀ i : Fin 4, i.val * i.val % 4 = i.val % 2 := by decide
  rw [Nat.mul_mod, hv ⟨h % 4, by omega⟩]
  exact Nat.mod_mod_of_dvd h (by decide : 2 ∣ 4)

private theorem block (hh : 4 ≤ h) :
    let t := h * h / 4
    (4 * (t - 1) + 1).sqrt = h - 1 ∧ (4 * t + 1).sqrt = h := by
  intro t
  have hq := Nat.mul_le_mul_right h hh
  have hr := square_mod h
  have hs : (h - 1) * (h - 1) = h * h - h - (h - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
  have hs' : (h + 1) * (h + 1) = h * h + h + (h + 1) := by
    rw [Nat.succ_mul, Nat.mul_succ]
  unfold t
  constructor
  · apply le_antisymm _ (Nat.le_sqrt.mpr (by omega))
    have : ¬h ≤ (4 * (h * h / 4 - 1) + 1).sqrt := by rw [Nat.le_sqrt]; omega
    omega
  apply le_antisymm _ (Nat.le_sqrt.mpr (by omega))
  have : ¬h + 1 ≤ (4 * (h * h / 4) + 1).sqrt := by rw [Nat.le_sqrt]; omega
  omega

/-- At budget `⌊h² / 4⌋` the adjacent expression comes back
from below exactly at these even cutoffs. The adjacent term owns ties. -/
theorem return_iff (hh : 4 ≤ h) :
    let t := h * h / 4
    (adjacent (2 * h) (t - 1) < 8 * (t - 1) + 7 ∧ 8 * t + 7 ≤ adjacent (2 * h) t) ↔
      h = 13 ∨ h = 15 ∨ 17 ≤ h := by
  by_cases hsmall : h < 17
  · have hv : ∀ i : Fin 17, 4 ≤ i.val →
        let t := i.val * i.val / 4
        (adjacent (2 * i.val) (t - 1) < 8 * (t - 1) + 7 ∧
          8 * t + 7 ≤ adjacent (2 * i.val) t) ↔ i.val = 13 ∨ i.val = 15 ∨ 17 ≤ i.val := by
      decide +kernel
    exact hv ⟨h, hsmall⟩ hh
  obtain ⟨ha, hb⟩ := block hh
  have hq := Nat.mul_le_mul_right h hh
  have hr := square_mod h
  have hs : (h - 1) * (h - 1) = h * h - h - (h - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_one, Nat.one_mul]
  have hl : h * (2 * h - 1) = 2 * (h * h) - h := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm]
  have hu : (h - 1) * (2 * h - 1) = 2 * (h * h) - h - (2 * h - 1) := by
    rw [Nat.sub_mul, hl, Nat.one_mul]
  dsimp only [adjacent]
  rw [ha, hb, Nat.sub_add_cancel (by omega : 1 ≤ h), hs, hl, hu]
  rw [ite_eq_right (by omega : ¬2 * (h * h / 4 - 1 - (h * h - h - (h - 1)) / 4) < h / 2),
    ite_eq_left (by omega : 2 * (h * h / 4 - h * h / 4) < (h + 1) / 2)]
  clear ha hb hs hl hu
  refine iff_of_true ⟨?_, ?_⟩ (by omega)
  · omega
  by_cases odd : h % 2 = 1
  · rw [odd] at hr
    split <;> omega
  have even : h % 2 = 0 := by omega
  rw [even] at hr
  rw [ite_eq_right (by simp [odd] : ¬ (h % 2 = 1 ∧ 2 * h % 3 = 0))]
  omega

end TDCSG.Walls.IndexedPulse
