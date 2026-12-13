/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Descent
public import TDCSG.Supercritical.Obstructions
public import TDCSG.Supercritical.TranslationDensity

/-!
# An explicit radius for density of every orbit

For noncrystallographic common order and neither generator a half-turn, the small
translations give density on the core. Descent transfers this conclusion to the full
closed union and to every seed in it.
-/

@[expose] public section

open Metric Set

namespace TDCSG.Supercritical

/-- Orders at least three with noncrystallographic least common multiple. -/
def Admissible (m n : ℕ) : Prop :=
  3 ≤ m ∧ 3 ≤ n ∧ Nat.lcm m n ∉ ({1, 2, 3, 4, 6} : Finset ℕ)

/-- A common upper bound for the four orbit properties on all three seed domains. -/
noncomputable def upperBound (m n : ℕ) : ℝ :=
  29 + 8 / (1 - ‖1 - contraction (m.lcm n)‖)

variable {m n : ℕ} {r : ℝ}

theorem Admissible.left_le (h : Admissible m n) : 3 ≤ m := h.1

theorem Admissible.right_le (h : Admissible m n) : 3 ≤ n := h.2.1

theorem Admissible.orders (h : Admissible m n) : m ≠ 3 ∨ n ≠ 3 := by
  by_contra! he
  exact h.2.2 (by simp [he.1, he.2])

theorem Admissible.lcm (h : Admissible m n) : m.lcm n = 5 ∨ 7 ≤ m.lcm n := by
  have hp := Nat.lcm_pos (show 0 < m by linarith [h.left_le])
    (show 0 < n by linarith [h.right_le])
  have hnot := h.2.2
  generalize m.lcm n = k at hp hnot ⊢
  simp at hnot
  omega

theorem two_le_upperBound (h : Admissible m n) : 2 ≤ upperBound m n := by
  have hd := sub_pos.mpr (contraction_spec h.lcm).2.2
  unfold upperBound
  linarith [div_pos (by norm_num : (0 : ℝ) < 8) hd]

/-- Every point of the closed union has a dense orbit from the explicit bound onward. -/
theorem allDense_of_upperBound_le (h : Admissible m n) (hr : upperBound m n ≤ r) :
    AllDense m n r (closedUnion r) :=
  allDense_of_core h.left_le h.right_le h.orders ((two_le_upperBound h).trans hr)
    fun _ hx ↦ core_subset_closure_orbit h.left_le h.right_le h.lcm hr hx

/-- Every seed domain is inhabited and satisfies both the existential and universal
forms of infinitude and density at or above the bound. -/
theorem all_properties_of_upperBound_le (h : Admissible m n) (hr : upperBound m n ≤ r)
    (D : Set ℂ) (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    HasInfinite m n r D ∧ AllInfinite m n r D ∧ HasDense m n r D ∧ AllDense m n r D := by
  have hr' := (two_le_upperBound h).trans hr
  have hp : 0 < r := by linarith
  have hd := allDense_of_upperBound_le h hr
  have hall : AllDense m n r D := by
    rcases hD with rfl | rfl | rfl
    · exact hd
    · exact ⟨openUnion_nonempty hp, fun p h ↦ hd.2 p (openUnion_subset_closedUnion r h)⟩
    · refine ⟨⟨0, ?_⟩, fun p h ↦ hd.2 p (overlap_subset_closedUnion r h)⟩
      simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter] using
        (show (1 : ℝ) ≤ r by linarith)
  obtain ⟨p, hpd⟩ := hall.1
  have hex : HasDense m n r D := ⟨p, hpd, hall.2 p hpd⟩
  exact ⟨hex.hasInfinite hp, hall.allInfinite hp, hex, hall⟩

end TDCSG.Supercritical
