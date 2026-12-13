/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Pentagrid
public import TDCSG.Walls.PenroseSlice

/-!
# The generic Penrose window and the pentagrid
-/

@[expose] public section

namespace TDCSG.Five.Label

/-- Projected cell labels of the five line families. -/
def pentagrid (u : ℂ) : Set ℂ := {z | ∃ a : Label, proj a = z ∧ ∃ x : ℂ, GridCell u x a}

/-- The generic four-window set is exactly the projected cell labels. -/
theorem GenericShift.penroseWindow_eq_pentagrid {u : ℂ} (hu : GenericShift u) :
    penroseWindow u = pentagrid u := by
  ext z
  rw [hu.mem_penroseWindow_iff]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ (exists_gridCell_iff u a).symm

theorem GenericShift.gridClosed_weight {u x : ℂ} (hu : GenericShift u) {a : Label}
    (ha : GridClosed u x a) : 0 < weight a ∧ weight a < 5 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, ∀ m : ℤ, gridHeight u x i ≠ m := by
    by_contra! h
    exact hu.no_three_gridLines x (by decide) (by decide) (by decide) (h 0) (h 1) (h 2)
  have hlo : 0 < (a i : ℝ) - gridHeight u x i :=
    sub_pos.mpr (lt_of_le_of_ne (ha i).2 (hi _))
  have hhi : (a i : ℝ) - gridHeight u x i < 1 := by
    have h := hi (a i - 1)
    push_cast at h
    linarith [lt_of_le_of_ne (ha i).1 (Ne.symm h)]
  have ht : (∑ j, ((a j : ℝ) - gridHeight u x j)) = (weight a : ℝ) := by
    rw [Finset.sum_sub_distrib, sum_gridHeight, sub_zero, weight_apply, Int.cast_sum]
  have hp : (∑ _ : Fin 5, (0 : ℝ)) < ∑ j, ((a j : ℝ) - gridHeight u x j) :=
    Finset.sum_lt_sum (fun j _ ↦ sub_nonneg.mpr (ha j).2) ⟨i, Finset.mem_univ _, hlo⟩
  have hq : (∑ j, ((a j : ℝ) - gridHeight u x j)) < ∑ _ : Fin 5, (1 : ℝ) :=
    Finset.sum_lt_sum (fun j _ ↦ by linarith [(ha j).1]) ⟨i, Finset.mem_univ _, hhi⟩
  rw [ht] at hp hq
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hp hq
  have hu : (weight a : ℝ) < 5 := by simpa using hq
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hu⟩

/-- Under the arithmetic genericity hypothesis every closed-strip label occurs
on an open cell as well. -/
theorem GenericShift.exists_gridCell_of_closed {u x : ℂ} (hu : GenericShift u) {a : Label}
    (ha : GridClosed u x a) : ∃ y : ℂ, GridCell u y a := by
  obtain ⟨hl, hh⟩ := hu.gridClosed_weight ha
  have hn : (weight a : ℝ) = 1 ∨ (weight a : ℝ) = 2 ∨
      (weight a : ℝ) = 3 ∨ (weight a : ℝ) = 4 := by
    exact_mod_cast (show weight a = 1 ∨ weight a = 2 ∨ weight a = 3 ∨ weight a = 4 by omega)
  rw [exists_gridCell_iff]
  exact (hu.mem_openCubeSlice_iff a hn).mpr ((exists_gridClosed_iff u a).mp ⟨x, ha⟩)

theorem GenericShift.proj_mem_penroseWindow {u x : ℂ} (hu : GenericShift u) {a : Label}
    (ha : GridClosed u x a) : proj a ∈ penroseWindow u := by
  rw [hu.penroseWindow_eq_pentagrid]
  exact ⟨a, rfl, hu.exists_gridCell_of_closed ha⟩

end TDCSG.Five.Label

end
