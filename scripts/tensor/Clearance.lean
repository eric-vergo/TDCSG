/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Endpoint clearance controls -/

open Set Real TDCSG TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tensor
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

namespace ClearanceChecks

/-- One logical dimension needs no endpoints. -/
theorem trivial_message : FitsWith (∅ : Set ℂ) 0 1 1 := by
  let V := fun (_ : Fin 1) (_ : Word 0) ↦ (1 : ℂ)
  refine ⟨fun _ ↦ 0, fun x ↦ Fin.elim0 x.1, fun x ↦ Fin.elim0 x.1, V, ?_, ?_, fun t ↦ Fin.elim0 t⟩
  · intro i j
    simp [V, Physics.Code.overlap, Subsingleton.elim i j]
  · exact fun _ _ _ ↦ ⟨0, 0, fun _ ↦ false, fun p ↦ Fin.elim0 p.1⟩

/-- Repeating the same diameter on both links attains clearance one. -/
theorem coincident :
    Witness (m := 1) (fun p ↦ if p.2.2 then -1 else 1) 0 0
      (fun _ ↦ false) (fun _ ↦ false) 1 := by
  rintro ⟨i, a, b⟩
  cases b <;> simp [proj]

/-- The first nontrivial boundary, at every width. -/
theorem no_qubit (m : ℕ) :
    ¬FitsWith (Metric.closedBall 0 1) m 2 (sin (π / 8)) := by
  intro hf
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < π / 8 by positivity) (by linarith [pi_pos])
  have := hf.lt (Subset.refl _) one_pos hp (by decide)
  norm_num at this

/-- The four-qubit encoder meets the two-slice bound. -/
theorem support_sharp :
    Nat.card {w // ∃ i, PatternCapacity.column 4 i w ≠ 0} = 4 := by
  classical
  apply le_antisymm
  · let T := {w // ∃ i, PatternCapacity.column 4 i w ≠ 0}
    have hp (x : T) : ∃ y : Fin (4 / 2) × Bool, x.val = PatternCapacity.word 4 y.1 y.2 := by
      obtain ⟨i, hi⟩ := x.property
      unfold PatternCapacity.column at hi
      split at hi
      · rename_i h
        exact h.elim (fun h ↦ ⟨(i, false), h⟩) (fun h ↦ ⟨(i, true), h⟩)
      contradiction
    choose f hf using hp
    have hi : Function.Injective f := by
      intro x y h
      exact Subtype.ext ((hf x).trans (by rw [h, ← hf y]))
    exact (Nat.card_le_card_of_injective f hi).trans (by simp)
  · exact occupied (PatternCapacity.isCode 4) (PatternCapacity.recoverable (by decide)) (by decide)

/-- With a free choice of positive clearance the original model is recovered.
Moving each cut into a finite gap works even for ties on the negative side. -/
theorem some_margin {m k : ℕ} {S : Set ℂ} :
    Fits S m k ↔ ∃ ε > 0, FitsWith S m k ε := by
  classical
  refine ⟨?_, fun ⟨_, he, hf⟩ ↦ hf.fits he⟩
  rintro ⟨z, hi, hz, V, hc, hw, hr⟩
  let T := {w // ∃ i, V i w ≠ 0}
  have ha (x : T) : ∃ θ h b, above z θ h = oriented x.val b := by
    obtain ⟨i, hi⟩ := x.property
    exact hw i _ hi
  choose θ h b hb using ha
  let U := {a : T × (Fin m × Site) // a.2 ∈ above z (θ a.1) (h a.1)}
  let d (a : U) := proj (θ a.val.1) (z a.val.2) - h a.val.1
  obtain ⟨ε, he, hd⟩ : ∃ ε > (0 : ℝ), ∀ a, 2 * ε ≤ d a := by
    by_cases hu : Nonempty U
    · obtain ⟨a, _, hm⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
      have hp : 0 < d a := sub_pos.mpr a.property
      exact ⟨d a / 2, by positivity, fun u ↦ by linarith [hm u (Finset.mem_univ _)]⟩
    · exact ⟨1, one_pos, fun a ↦ (hu ⟨a⟩).elim⟩
  refine ⟨ε, he, z, hi, hz, V, hc, ?_, hr⟩
  intro i w hi
  let x : T := ⟨w, i, hi⟩
  refine ⟨θ x, h x + ε, b x, fun p ↦ ?_⟩
  have hx : p ∈ oriented w (b x) ↔ h x < proj (θ x) (z p) :=
    Set.ext_iff.mp (hb x).symm p
  rw [hx]
  constructor
  · intro hp
    have hu : 2 * ε ≤ proj (θ x) (z p) - h x := hd ⟨(x, p), hp⟩
    linarith
  · intro hp
    linarith

/-- Positive clearance at minimum width occurs already on two integer rows. -/
theorem lattice {k : ℕ} (hk : 2 ≤ k) :
    ∃ ε > 0, FitsWith {z : ℂ | ∃ n : ℤ, z.re = n ∧ (z.im = 0 ∨ z.im = 1)} (2 * k) k ε :=
  some_margin.mp ⟨OffLine.placement _, OffLine.strip_injective.comp
    (linkLabel _ _).injective, OffLine.lattice, OffLine.strip_encodes (by omega)⟩

end ClearanceChecks

#print axioms witness_iff
#print axioms Clearance.occupied
#print axioms packing
#print axioms FitsWith.lt
#print axioms ClearanceChecks.support_sharp
#print axioms ClearanceChecks.some_margin
#print axioms ClearanceChecks.lattice
#print axioms ClearanceChecks.no_qubit
#print axioms ClearanceChecks.coincident
#print axioms ClearanceChecks.trivial_message
