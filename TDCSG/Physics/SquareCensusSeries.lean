/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusCapacity

/-!
# Capacity from the extremal counts

For the full projective label the smallest free rank controls the
capacity. Each upper bound uses one explicit sorted witness.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset

namespace TDCSG.Physics.ActionReadout.Square.Census

/-- A witness to equality in the arithmetic lower bound makes it exact. -/
theorem optimum {k q : ℕ} (h : FloorTest k q) (a b c d e : Fin 4)
    (hs : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e)
    (hp : (a.val + b.val + c.val + d.val + e.val) % 2 = k % 2)
    (he : rank k 3 [0, a.val, b.val, c.val, d.val, e.val] = q) :
    IsGreatest {m | Achievable projective k m} (q / 120) := by
  constructor
  · exact (projective_iff_free (fun _ : Fin k ↦ 0) _).mpr fun ψ ↦
      (Nat.mul_div_le q 120).trans (h.bound _ _ ψ)
  · intro m hm
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have hu := (projective_iff k m).mp hm a b c d e h1 h2 h3 h4 hp
    rw [he] at hu
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 120)).mpr (by rwa [mul_comm])

/-- Even one logical column is impossible through eight parallel queries. -/
theorem no_short {k : ℕ} (hk : k ≤ 8) : ¬Achievable projective k 1 := by
  have h : ∀ n : Fin 9, ¬FloorTest n.val 120 := by
    unfold FloorTest
    decide +kernel
  rw [projective_iff]
  exact h ⟨k, Nat.lt_succ_of_le hk⟩

theorem free_10 : FloorTest 10 48240 := by
  unfold FloorTest
  decide +kernel

theorem capacity_10 : IsGreatest {b | Achievable projective 10 b} 402 :=
  optimum free_10 0 0 0 1 1 (by decide) (by decide) (by decide +kernel)

theorem free_11 : FloorTest 11 344256 := by
  unfold FloorTest
  decide +kernel

theorem capacity_11 : IsGreatest {b | Achievable projective 11 b} 2868 :=
  optimum free_11 0 0 1 1 1 (by decide) (by decide) (by decide +kernel)

theorem free_12 : FloorTest 12 2390784 := by
  unfold FloorTest
  decide +kernel

theorem capacity_12 : IsGreatest {b | Achievable projective 12 b} 19923 :=
  optimum free_12 0 0 0 3 3 (by decide) (by decide) (by decide +kernel)

theorem free_13 : FloorTest 13 15375360 := by
  unfold FloorTest
  decide +kernel

theorem capacity_13 : IsGreatest {b | Achievable projective 13 b} 128128 :=
  optimum free_13 0 0 0 0 3 (by decide) (by decide) (by decide +kernel)

theorem free_14 : FloorTest 14 92252160 := by
  unfold FloorTest
  decide +kernel

theorem capacity_14 : IsGreatest {b | Achievable projective 14 b} 768768 :=
  optimum free_14 0 0 0 0 0 (by decide) (by decide) (by decide +kernel)

theorem free_15 : FloorTest 15 707266560 := by
  unfold FloorTest
  decide +kernel

theorem capacity_15 : IsGreatest {b | Achievable projective 15 b} 5893888 :=
  optimum free_15 0 0 0 0 1 (by decide) (by decide) (by decide +kernel)

theorem free_16 : FloorTest 16 4674109440 := by
  unfold FloorTest
  decide +kernel

theorem capacity_16 : IsGreatest {b | Achievable projective 16 b} 38950912 :=
  optimum free_16 0 0 0 1 1 (by decide) (by decide) (by decide +kernel)

theorem free_17 : FloorTest 17 29437624320 := by
  unfold FloorTest
  decide +kernel

theorem capacity_17 : IsGreatest {b | Achievable projective 17 b} 245313536 :=
  optimum free_17 0 0 1 1 1 (by decide) (by decide) (by decide +kernel)

end TDCSG.Physics.ActionReadout.Square.Census
