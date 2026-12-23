/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tensor.MovableCut

/-! # Sharp comparisons at the first fivefold switch -/

open TDCSG TDCSG.Tiling.PatternSynthesis
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

namespace MovableCutChecks

theorem same_bank (e : Fin 16 × Bool ≃ Fin 32) (v : Word 16) :
    Set.range (movablePlate (m := 16) le_rfl ∘ linkLabel e v) = Set.range (Five.Cyc.embed ∘ linkSite) :=
  (linkLabel e v).surjective.range_comp _

theorem sixteen :
    (∃ z : Fin 16 × Site → ℂ, (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
      MovableTable z (row (m := 16))) ∧
    ¬∃ z : Fin 16 × Site → ℂ, (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
      StableTable z (row (m := 16)) := by
  obtain ⟨hz, ht⟩ := movable_menu (by decide) le_rfl (twice 16) (fun _ ↦ false)
  simp only [twice_walk] at ht
  refine ⟨⟨_, hz, ht⟩, ?_⟩
  rintro ⟨_, ho, hc⟩
  exact (by decide : ¬16 ≤ 13) (stable_bound ho (row_injective 16) hc)

theorem seventeen :
    (∃ z : Fin 17 × Site → ℂ, Function.Injective z ∧ ∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
    ¬∃ z : Fin 17 × Site → ℂ, Function.Injective z ∧
      (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧ ∀ i, Realizable z (row i) := by
  refine ⟨sites_at_iff.mpr le_rfl, ?_⟩
  rintro ⟨_, hi, ho, hr⟩
  exact (by decide : ¬17 ≤ 16) (movable_bound (by decide) hi ho (row_injective 17) hr)

theorem too_small {r : ℝ} (hr : r < radius)
    (e : Fin 15 × Bool ≃ Fin 30) (v : Word 15) :
    ¬∃ z, (∀ x, z x ∈ orbit 5 5 r r 0) ∧ MovableTable z (fun i ↦ walk e v i.val) :=
  mt (movable_menu_iff (by decide) (by decide) e v).mp hr.not_ge

theorem retracing (v : Word 17) :
    (Set.range (Retrace.table v)).encard = 18 ∧
    (∀ x, Retrace.placement v x ∈ orbit 5 5 radius radius 0) ∧
    MovableTable (Retrace.placement v) (fun i ↦ walk Retrace.order v i.val) :=
  ⟨Retrace.rows v, Retrace.seventeen v⟩

#print axioms retracing
#print axioms movable_of_order
#print axioms movable_some_walk_iff
#print axioms Sweep.movable
#print axioms sweep
#print axioms movable_menu_iff
#print axioms movable_bound
#print axioms movable_distinct_iff
#print axioms movable_all_walks_iff
#print axioms same_bank
#print axioms sixteen
#print axioms seventeen
#print axioms too_small

end MovableCutChecks
