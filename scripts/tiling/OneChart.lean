/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Downstream checks for translated triples at the fivefold necklace radius -/

open TDCSG.Supercritical TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel TDCSG.Tiling TDCSG.Tiling.TripleCode

namespace TDCSG.OneChartChecks

local notation "R" => necklaceRadius 5

/-- All nine-qubit support words on a common list outside any prescribed disk. -/
theorem nine :
    ∃ u : Site ↪ ℂ, ∀ (z : ℂ) (d : ℝ),
      ∃ b : (Fin 3 → Bool) → Label, (∀ p, -(2 * proj (b p)) ∈ orbit 5 5 R R 0) ∧
        (∀ p j, d < dist (u j - internal (b p)) z) ∧
        ∀ y, (∃ i, column i y ≠ 0) ↔
          ∃ p, ∀ j, u j ∈ sample (-(2 * proj (b p))) 0 R ↔ y j = true := by
  obtain ⟨u, hu⟩ := OneChart.support (r := R) le_rfl 3
  refine ⟨u, fun z d ↦ ?_⟩
  obtain ⟨b, hb, hm, hs⟩ := hu (Metric.closedBall z d) Metric.isBounded_closedBall
  refine ⟨b, fun p ↦ (hb p).2.1, fun p j ↦ lt_of_not_ge (hm p j), fun y ↦ ?_⟩
  exact (hs y).trans (exists_congr fun p ↦ forall_congr' fun j ↦
    iff_congr ((hb p).2.2 (u j)) Iff.rfl)

/-- Two distinct registered six-site readings become identical after exchanging
the first two pairs. The inputs are different with addresses attached. -/
theorem unordered :
    ∃ (u : Addr 2 ↪ ℂ) (b c : Label), OneChart.Registered R b ∧ OneChart.Registered R c ∧
      u (0, 0) - internal b ∈ sample 0 0 R ∧ u (0, 0) - internal c ∉ sample 0 0 R ∧
      ∀ j, u j - internal b ∈ sample 0 0 R ↔
        u (Equiv.swap 0 1 j.1, j.2) - internal c ∈ sample 0 0 R := by
  obtain ⟨a, -, hi, ht⟩ := OneChart.repeated (r := R) le_rfl 2
  obtain ⟨_, -, h₁⟩ := ht (fun k ↦ decide (k = 0))
  obtain ⟨_, -, h₂⟩ := ht (fun k ↦ decide (k = 1))
  obtain ⟨_, ⟨b, hb, rfl, hp⟩, -⟩ := h₁ 0
  obtain ⟨_, ⟨c, hc, rfl, hq⟩, -⟩ := h₂ 0
  refine ⟨⟨internal ∘ a, hi⟩, b, c, hb, hc, (hp _).mpr (by decide),
    fun h ↦ (by decide : ¬ decide ((0 : Fin 3) = 1) = true) ((hq (0, 0)).mp h), fun j ↦ ?_⟩
  refine (hp j).trans (Iff.trans ?_ (hq (Equiv.swap 0 1 j.1, j.2)).symm)
  exact (by decide : ∀ k : Fin 3, decide (k = 0) = true ↔
    decide (Equiv.swap 0 1 k = 1) = true) j.1

/-- On the very same six sites that realize every code word, some unrestricted
module shift produces a word with zero amplitude in both columns. -/
theorem six :
    ∃ u : Addr 2 ↪ ℂ,
      (∀ y, (∃ i, encode 2 i y ≠ 0) → ∃ b, OneChart.Registered R b ∧
        ∀ j, u j - internal b ∈ sample 0 0 R ↔ y j = true) ∧
      ∃ b : Label, weight b = 0 ∧ ∃ y : Addr 2 → Bool, (∀ i, encode 2 i y = 0) ∧
        ∀ j, u j - internal b ∈ sample 0 0 R ↔ y j = true := by
  obtain ⟨a, ha, hi, ht⟩ := OneChart.repeated (r := R) le_rfl 2
  refine ⟨⟨internal ∘ a, hi⟩, fun y hy ↦ ?_, OneChart.outside_support le_rfl le_rfl a ha hi⟩
  obtain ⟨p, hp⟩ := (support_encode_iff y).mp hy
  obtain ⟨_, -, hd⟩ := ht p
  obtain ⟨_, ⟨b, hb, rfl, hm⟩, -⟩ := hd 0
  exact ⟨b, hb, fun j ↦ (hm j).trans (Bool.eq_iff_iff.mp (hp j).symm)⟩

#print axioms OneChart.registered
#print axioms OneChart.repeated
#print axioms OneChart.support_outside
#print axioms OneChart.support
#print axioms OneChart.outside_support
#print axioms nine
#print axioms unordered
#print axioms six

end TDCSG.OneChartChecks
