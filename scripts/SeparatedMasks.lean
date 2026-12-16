/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tensor

open TDCSG TDCSG.Tensor TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.SeparatedMasks
open TDCSG.Tensor.Laminar (Recovery)
open TDCSG.Tensor.Laminar.CrossingExample (reading)

example :
    ∃ z : Fin 2 × Site → ℂ, Function.Injective z ∧
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) 0) ∧
      Realizable z ![true, false] ∧ ¬ Realizable z ![false, true] := by
  have hs : (0 : ℂ) ∈ closedUnion (necklaceRadius 5) := by
    left
    change dist (0 : ℂ) leftCenter ≤ necklaceRadius 5
    have hd : dist (0 : ℂ) leftCenter = 1 := by simp [leftCenter, dist_eq_norm]
    linarith [two_lt_necklaceRadius_five]
  obtain ⟨z, hz, hO, hm⟩ := exists_orbit_menu 2 0 hs
  refine ⟨z, hz, hO, (hm _).mpr ⟨1, by decide⟩, ?_⟩
  rw [hm _]
  decide

example (c : Bool) :
    reading (term ![true, false]) (repeatedCut 2 c) =
      reading (term ![false, true]) (repeatedCut 2 c) := by
  cases c <;> rw [repeatedCut, term_rank, term_rank] <;> decide

example :
    reading (term ![true, false]) (mask (prefixWord (1 : Fin 3))) = 1 ∧
      reading (term ![false, true]) (mask (prefixWord (1 : Fin 3))) = 16 := by
  rw [term_rank, term_rank]
  decide

example {z : Fin 2 × Site → ℂ} (hz : ExactMenu z) :
    Nat.card {v : Word 2 // Realizable z v} = 3 ∧
      Recovery (target 2) term (fun v : {v // Realizable z v} ↦ mask v.val) 1 := by
  refine ⟨hz.card, ?_⟩
  rw [hz.recovery_iff]
  norm_num

example {z : Fin 3 × Site → ℂ} (hz : ExactMenu z) :
    Recovery (target 3) term (fun v : {v // Realizable z v} ↦ mask v.val) (1 / 2) ∧
      ¬ Recovery (target 3) term (fun v : {v // Realizable z v} ↦ mask v.val) 1 := by
  simp only [hz.recovery_iff]
  norm_num

example :
    ¬ Recovery (target 2) term (@mask 2) 1 := by
  rw [independent_recovery_iff]
  norm_num

example {z : Fin 3 × Site → ℂ} (hz : ExactMenu z) (w u : Word 3)
    (h : ∀ v, Realizable z v → reading (term w) (mask v) = reading (term u) (mask v)) : w = u :=
  prefix_rank_profile_injective 3 (funext fun k ↦ h _ ((hz _).mpr ⟨k, rfl⟩))

#print axioms planarDet_proj
#print axioms exists_orbit_placement
#print axioms exists_orbit_menu
#print axioms ExactMenu.card
#print axioms ExactMenu.raw_iff
#print axioms ExactMenu.recovery_iff
#print axioms mismatches_prefix_step
#print axioms alternating_mismatches
#print axioms term_rank_prefix_lt_iff
#print axioms prefix_rank_profile_injective
