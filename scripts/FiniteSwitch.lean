/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tensor.FiniteSwitch

/-! # Downstream tests for the finite fivefold switch -/

open TDCSG TDCSG.Five TDCSG.Tiling.PatternSynthesis
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch
open scoped Real goldenRatio

namespace FiniteSwitchChecks

local notation "ζ" => zeta

theorem rim : ‖2 - ζ‖ = radius := by
  have hsq : ‖2 - ζ‖ ^ 2 = 6 - √5 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofNat,
      ← Complex.sq_norm, norm_zeta]
    simp [Complex.mul_re, re_zeta, Real.goldenRatio]
    ring
  rw [radius, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Evaluate all ten words in the fixed basis and compare against the displayed points. -/
theorem display (i : Fin 10) :
    (tenSites i).embed =
      ![-(1 - 2 * ζ ^ 4 + ζ ^ 3), 1 - ζ, 1 - 2 * ζ ^ 2 + ζ ^ 3, 1 - ζ ^ 2,
        1 - 2 * ζ ^ 2 + ζ, 1 - 2 * ζ ^ 3 + ζ ^ 4, 1 - ζ ^ 3, 1 - 2 * ζ ^ 3 + ζ ^ 2,
        1 - ζ ^ 4, -(1 - 2 * ζ + ζ ^ 2)] i := by
  have hc : ∀ j : Fin 10, tenSites j =
      ![⟨-3, -2, -2, -3⟩, ⟨1, -1, 0, 0⟩, ⟨1, 0, -2, 1⟩, ⟨1, 0, -1, 0⟩, ⟨1, 1, -2, 0⟩,
        ⟨0, -1, -1, -3⟩, ⟨1, 0, 0, -1⟩, ⟨1, 0, 1, -2⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 2, -1, 0⟩] j := by
    decide
  have h4 : ζ ^ 4 = -1 - ζ - ζ ^ 2 - ζ ^ 3 := by linear_combination one_add_zeta_add
  rw [hc, h4]
  fin_cases i <;> norm_num [Cyc.embed] <;> ring

theorem same_sites (e : Fin 4 × Bool ≃ Fin 8) (v : Word 4) :
    Set.range (antipodal e v p) = Set.range p ∪ Set.range (-p) := by
  ext z
  constructor
  · rintro ⟨⟨j, a, c⟩, rfl⟩
    unfold antipodal
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
    · exact ⟨(j, a, a && v j), by simp [antipodal]⟩
    · exact ⟨(j, a, !(a && v j)), by simp [antipodal, -Bool.not_and]⟩

theorem four_copies (e : Fin 4 × Bool ≃ Fin 8) (v : Word 4) :
    Function.Injective (antipodal e v p) ∧
      (∀ x, antipodal e v p x ∈ orbit 5 5 radius radius 0) ∧
      (∀ u, Realizable (antipodal e v p) u ↔ ∃ i : Fin 8, u = walk e v i.val) := by
  obtain ⟨hz, ht⟩ := four e v
  exact ⟨ht.at_center.1, hz, ht.at_center.2⟩

theorem thirteen :
    ∃ z : Fin 13 × Site → ℂ, Function.Injective z ∧
      (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧ StableTable z (row (m := 13)) := by
  obtain ⟨hz, ht⟩ := menu (m := 13) (by decide) (by decide) (twice 13) (fun _ ↦ false)
  simp only [twice_walk] at ht
  exact ⟨_, ht.at_center.1, hz, ht⟩

theorem fourteen :
    (∃ z : Fin 14 × Site → ℂ, Function.Injective z ∧ ∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
    ¬∃ z : Fin 14 × Site → ℂ, (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
      StableTable z (row (m := 14)) := by
  refine ⟨sites_at_iff.mpr (by decide), ?_⟩
  rintro ⟨_, hz, ht⟩
  exact (by decide : ¬14 ≤ 13) (stable_bound hz (row_injective 14) ht)

theorem too_small {r : ℝ} (hr : r < radius) :
    ¬∃ z : Fin 3 × Site → ℂ, Function.Injective z ∧ ∀ x, z x ∈ orbit 5 5 r r 0 :=
  mt (sites_iff (by decide) (by decide)).mp hr.not_ge

#print axioms rim
#print axioms display
#print axioms same_sites
#print axioms four_copies
#print axioms thirteen
#print axioms fourteen
#print axioms too_small
#print axioms subcritical
#print axioms at_switch
#print axioms menu_iff
#print axioms all_walks_iff
#print axioms centered_bound

end FiniteSwitchChecks
