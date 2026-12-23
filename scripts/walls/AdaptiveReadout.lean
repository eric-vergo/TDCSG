/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

/-! # Downstream controls for the six-translation experiment -/

open TDCSG TDCSG.CriticalRadius TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.AdaptiveReadout TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.AdaptiveReadoutReview

theorem one_infinite_orbit :
    (orbit 5 5 radius radius 0).Infinite ∧
      ∀ i : Fin 6, observation i =
        (fun u ↦ u + internal (translationLabel i)) '' sample 0 0 radius :=
  ⟨infinite_zero_orbit, fun _ ↦ rfl⟩

theorem exact_table (j : Fin 3) (i : Fin 6) :
    probe j ∈ observation i ↔ answerTable j i = true := by
  rw [← probeAnswer_eq_table, probeAnswer_iff]

theorem bounded_probes (j : Fin 3) : ‖probe j‖ < 9 :=
  norm_probe_lt_nine j

theorem crop_search_complete {a : Five.Label} (ha : weight a = 0)
    (i : Fin 6) (h : inCrop i a = true) : ∀ j, |a j| ≤ 5 := by
  obtain ⟨ho, hi⟩ := (inCrop_iff ha i).mp h
  exact abs_le_five_of_mem_crop ha ho hi

open Classical in
theorem adaptive (i : Fin 6) :
    Even i.val ↔ if probe 0 ∈ observation i then probe 1 ∈ observation i
      else probe 2 ∉ observation i :=
  adaptive_decodes i

theorem branch_only_collision (j : Fin 2) :
    (probe j.succ ∈ observation 0 ↔ probe j.succ ∈ observation 1) ∧
      (Even (0 : ℕ) ∧ ¬ Even (1 : ℕ)) := by
  have h : ∀ k : Fin 2, answerTable k.succ 0 = answerTable k.succ 1 := by decide +kernel
  rw [exact_table, exact_table, h]
  exact ⟨Iff.rfl, by decide⟩

theorem fixed_pair (u : Fin 2 → ℂ) (decode : (Fin 2 → Prop) → Prop) :
    ∃ i : Fin 6, ¬ (Even i.val ↔ decode (fun l ↦ u l ∈ observation i)) := by
  simpa only [not_forall] using no_fixed_pair_decoder u decode

theorem fixed_menu {n m : ℕ} {r : ℝ} (hr : necklaceRadius 5 ≤ r)
    {x : Fin (n + 1) → ℝ} (hx : Monotone x) (hspan : ∀ i j, x i - x j < 2)
    (u : Fin m → ℂ) (hm : 2 * m < n) :
    ∃ i : Fin n, (¬ (Even i.castSucc.val ↔ Even i.succ.val)) ∧
      ∀ l, u l ∈ row r (x i.castSucc) ↔ u l ∈ row r (x i.succ) := by
  have hc : 2 * m < (changeEdges (fun i : Fin (n + 1) ↦ Even i.val)).card := by
    simpa only [changeEdges_even, Finset.card_univ, Fintype.card_fin] using hm
  simpa only [mem_changeEdges] using
    exists_adjacent_agree_of_lt_changes hr hx hspan u (fun i ↦ Even i.val) hc

#print axioms one_infinite_orbit
#print axioms exact_table
#print axioms bounded_probes
#print axioms crop_search_complete
#print axioms adaptive
#print axioms branch_only_collision
#print axioms fixed_pair
#print axioms fixed_menu

end TDCSG.AdaptiveReadoutReview
