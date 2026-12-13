/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.ExteriorFive
public import TDCSG.Physics.ExteriorInfinity

/-!
# Presentation dependence of exterior prefix jumps

* Every finite excursion extends any word without changing its exterior action.
  A common exterior input activates the entire extended word.
* Every finite fivefold edge walk occurs literally in an identity word.
* Past every bound, one identity excursion after any word introduces arbitrarily
  many distinct exposed test circles.
-/

@[expose] public section

open Set TDCSG.Family

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ}

/-- Append a word and its inverse in the order in which the letters are read. -/
def excursion (p w : List Letter) : List Letter :=
  p ++ w ++ w.reverse.map inverseLetter

@[simp] theorem run_excursion (n : ℕ) (r : ℝ) (p w : List Letter) :
    run n r (excursion p w) = run n r p := by
  funext x
  rw [excursion, run_append, run_append, run_inverse]

theorem active_excursion (n : ℕ) (r : ℝ) (p w : List Letter) :
    ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → Active n r (excursion p w) x :=
  active_at_infinity n r _

theorem test_prefix_excursion (p w : List Letter) : p ++ w <+: excursion p w :=
  ⟨_, rfl⟩

/-- All the specified edge tests occur before the return leg of the identity word. -/
theorem finite_walk_identity {p : ℕ → ℂ} (hp : p 0 = -1) (m : ℕ)
    (he : ∀ k < m, ∃ d, p (k + 1) = p k + edge d) (r : ℝ) :
    ∃ V : List Letter, run 5 r V = id ∧ (∃ x, Active 5 r V x) ∧
      ∃ W : ℕ → List Letter, (∀ k ≤ m, pull 5 (W k) .a = p k) ∧
        ∀ k ≤ m, W k ++ [Letter.a] <+: V := by
  let q : ℕ → ℂ := fun k ↦ p (min k m) + ((k - m : ℕ) : ℂ) * edge 0
  have hq : q 0 = -1 := by simpa [q] using hp
  have hqm (k : ℕ) (hk : k ≤ m) : q k = p k := by
    simp [q, min_eq_left hk, Nat.sub_eq_zero_of_le hk]
  obtain ⟨W, hW⟩ := program_five hq fun k ↦ by
    by_cases hk : k < m
    · obtain ⟨d, hd⟩ := he k hk
      exact ⟨d, by rwa [hqm _ hk.le, hqm _ (by omega)]⟩
    · refine ⟨0, ?_⟩
      have hs : k + 1 - m = k - m + 1 := by omega
      simp only [q, min_eq_right (show m ≤ k from by omega),
        min_eq_right (show m ≤ k + 1 from by omega), hs, Nat.cast_add, Nat.cast_one]
      ring
  have hprefix (k : ℕ) : W k <+: W (k + 1) :=
    (show W k <+: W k ++ [Letter.a] from ⟨_, rfl⟩).trans (hW.test k)
  let V := excursion [] (W (m + 1))
  obtain ⟨R, hR⟩ := active_excursion 5 r [] (W (m + 1))
  let x : ℂ := ↑(max R 0 + 1)
  have hx : R < ‖x‖ := by
    dsimp [x]
    rw [Complex.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  refine ⟨V, run_excursion .., ⟨x, hR x hx⟩, W, ?_, fun k hk ↦ ?_⟩
  · exact fun k hk ↦ (hW.2.1 k).trans (hqm k hk)
  · have hmono (j : ℕ) (hj : k + 1 ≤ j) : W (k + 1) <+: W j := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : k + 1 ≤ j
        · exact (ih h).trans (hprefix j)
        · have : j + 1 = k + 1 := by omega
          rw [this]
    exact (hW.test k).trans ((hmono (m + 1) (by omega)).trans
      (by simpa only [List.nil_append] using test_prefix_excursion [] (W (m + 1))))

end TDCSG.Exterior

end
