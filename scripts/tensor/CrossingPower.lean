/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tensor

open TDCSG.Tensor TDCSG.Tensor.CrossingPower
open TDCSG.Tensor.Laminar (Recovery)
open TDCSG.Tensor.Laminar.CrossingExample (reading)

example (c : Bool) : reading (target 2) (repeatedCut 2 c) = 16 :=
  target_rank (fun _ ↦ c)

example (c : Bool) : reading (term ![false, true]) (repeatedCut 2 c) = 4 := by
  rw [repeatedCut, term_rank]
  have h : mismatches ![false, true] (fun _ ↦ c) = 1 := by cases c <;> decide
  rw [h]
  norm_num

example : Recovery (target 2) term (repeatedCut 2) 1 := by
  rw [repeated_recovery_iff]
  norm_num

example (c : Bool) : reading (target 3) (repeatedCut 3 c) = 64 :=
  target_rank (fun _ ↦ c)

example : reading (term ![false, false, true]) (repeatedCut 3 false) = 4 := by
  rw [repeatedCut, term_rank]
  rw [show mismatches ![false, false, true] (fun _ ↦ false) = 1 by decide]
  norm_num

example : reading (term ![false, false, true]) (repeatedCut 3 true) = 16 := by
  rw [repeatedCut, term_rank]
  rw [show mismatches ![false, false, true] (fun _ ↦ true) = 2 by decide]
  norm_num

example : Recovery (target 3) term (repeatedCut 3) (1 / 2) ∧
    ¬ Recovery (target 3) term (repeatedCut 3) 1 := by
  simp only [repeated_recovery_iff]
  norm_num

example : reading (term ![false, false, true]) (mask ![false, false, true]) = 1 := by
  rw [term_rank]
  rw [show mismatches ![false, false, true] ![false, false, true] = 0 by decide]
  norm_num

example : Recovery (target 3) term (@mask 3) (1 / 8) ∧
    ¬ Recovery (target 3) term (@mask 3) (1 / 2) := by
  simp only [independent_recovery_iff]
  norm_num

open Classical in
example (c : Bool) :
    (flatten (bundle (target 2)) (Laminar.CrossingExample.cut c)).rank = 16 :=
  (rank_bundle (target 2) (Laminar.CrossingExample.cut c)).trans (target_rank (fun _ ↦ c))

example {R : Setoid ℂ} {z : Site → ℂ} {a h : Bool → ℝ}
    (H : OrbitCrossing.Realization R z a h) :
    ¬ ∃ t s, above (replicateSites 2 z) t s = mask ![false, true] := by
  rw [mask_plane_iff H]
  rintro ⟨c, hc⟩
  have h₀ : false = c := congrFun hc 0
  have h₁ : true = c := congrFun hc 1
  simp [← h₀] at h₁

#print axioms exact_sum
#print axioms rank_tensorProduct
#print axioms single_rank
#print axioms target_rank
#print axioms term_rank
#print axioms coefficients_eq_one
#print axioms repeated_weighted_iff
#print axioms repeated_raw_iff
#print axioms repeated_recovery_iff
#print axioms independent_weighted_iff
#print axioms independent_raw_iff
#print axioms independent_recovery_iff
#print axioms rank_bundle
#print axioms above_replicateSites
#print axioms mask_plane_iff
#print axioms plane_recovery_iff
