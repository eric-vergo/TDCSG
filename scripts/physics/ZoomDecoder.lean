/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.ZoomDecoderConverse
import TDCSG.Physics.ZoomDecoderLocation

open TDCSG.Physics.ZoomDecoder

#print axioms Preparation.encode_split
#print axioms Preparation.erasure_entries
#print axioms Preparation.overlap_group
#print axioms Preparation.decoded_entries
#print axioms Preparation.decoder_reference_le
#print axioms Preparation.histogramFidelity_eq_gram
#print axioms histogram_center
#print axioms fiber_channel
#print axioms branch_rank_le
#print axioms trace_sq_le_rank_weight
#print axioms dimension_bound
#print axioms singleton_infidelity
#print axioms Location.correctable
#print axioms Location.anonymous_entries
#print axioms Location.anonymous_collision

-- Rows in (letter, sample) order, with site zero first.
#eval ([false, true].flatMap fun i ↦ [false, true].map fun a ↦
  (List.finRange 3).map (Location.word i a))

-- Cut a horizontal diameter of a square window. Internal coordinates use
-- quarter units. At the left endpoint only a positive transverse perturbation
-- stays in the window, while the same perturbation exits at the right endpoint.
def tieWord (closed : Bool) (i : Bool) (j : Fin 3) : Bool :=
  let x : ℤ := (if i then 2 else 0) + (if j = 0 then -4 else if j = 1 then 4 else 3)
  decide (-4 ≤ x ∧ (if closed then x ≤ 4 else x < 4))

#eval ([true, false].map fun closed ↦ [false, true].map fun i ↦
  (List.finRange 3).map (tieWord closed i))

def tieLoss : Finset (Fin 3) := {0, 1}

example (closed : Bool) : Function.Injective (kept tieLoss ∘ tieWord closed) := by
  intro i j h
  have hb := congrFun h ⟨2, by decide⟩
  cases closed <;> cases i <;> cases j <;> first | rfl | exact False.elim (by contradiction)

example : lost tieLoss (tieWord true false) ≠ lost tieLoss (tieWord true true) := by decide
example : lost tieLoss (tieWord false false) = lost tieLoss (tieWord false true) := by decide

noncomputable def tiePreparation : Preparation Bool Bool where
  letter := id
  amplitude := fun _ ↦ 1
  normalized i := by cases i <;> simp

private theorem tie_slice (closed i : Bool) (e : Lost tieLoss) :
    tiePreparation.histogram (tieWord closed) tieLoss i e =
      if lost tieLoss (tieWord closed i) = e then 1 else 0 := by
  classical
  by_cases h : lost tieLoss (tieWord closed i) = e <;> cases i <;>
    simp [Preparation.histogram, Preparation.slice, tiePreparation, h]

example : tiePreparation.gram (tieWord true) tieLoss false true = 0 := by
  classical
  unfold Preparation.gram
  apply Finset.sum_eq_zero
  intro e _
  simp only [tie_slice]
  have h : lost tieLoss (tieWord true false) ≠ lost tieLoss (tieWord true true) := by decide
  by_cases he : lost tieLoss (tieWord true false) = e
  · simp [he, show lost tieLoss (tieWord true true) ≠ e from fun h' ↦ h (he.trans h'.symm)]
  · simp [he]

example : tiePreparation.gram (tieWord false) tieLoss false true = 1 := by
  classical
  unfold Preparation.gram
  rw [Finset.sum_eq_single (lost tieLoss (tieWord false false))]
  · have h : lost tieLoss (tieWord false true) = lost tieLoss (tieWord false false) := by decide
    simp [tie_slice, h]
  · intro e _ he
    simp [tie_slice, Ne.symm he]
  · simp
