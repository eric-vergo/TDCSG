/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionGraph

/-!
# A missing colour makes equal-order tables indistinguishable

In two coordinates a change of the underlying set gives a permutation of
the microscopic states preserving both tested equalities. Thus all three
weights are necessary for a gap.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionGraph

open Fintype Tetrahedron Tetrahedron.Colour

variable (w : Colour → ℚ) (H A B : Type*) [Fintype H] [AddGroup A] [AddGroup B]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- With any coefficient zero the weighted matrices agree up to one
permutation of the states. The groups can be noncommutative. -/
theorem pair_equiv (h : card A = card B) (hw : ∃ k, w k = 0) :
    ∃ e : State A H ≃ State B H, ∀ x y,
      blend w (projection A H) x y = blend w (projection B H) (e x) (e y) := by
  obtain ⟨k, hk⟩ := hw
  obtain ⟨i, j, hij, hall⟩ : ∃ i j : Colour, i ≠ j ∧ ∀ t, t = k ∨ t = i ∨ t = j := by
    cases k
    · exact ⟨column, difference, by decide, fun t => by cases t <;> simp⟩
    · exact ⟨row, difference, by decide, fun t => by cases t <;> simp⟩
    · exact ⟨row, column, by decide, fun t => by cases t <;> simp⟩
  let f := Fintype.equivOfCardEq h
  let a := Equiv.ofBijective _ (pair_bijective A H i j hij)
  let b := Equiv.ofBijective _ (pair_bijective B H i j hij)
  let e := (a.trans (f.prodCongr (f.prodCongr (Equiv.refl H)))).trans b.symm
  have he (x : State A H) :
      (label i (e x), label j (e x), (e x).2.2) =
        (f (label i x), f (label j x), x.2.2) :=
    b.apply_symm_apply _
  have hi (x) : label i (e x) = f (label i x) := congrArg Prod.fst (he x)
  have hj (x) : label j (e x) = f (label j x) := congrArg Prod.fst (congrArg Prod.snd (he x))
  refine ⟨e, fun x y => ?_⟩
  simp only [blend, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro t _
  rcases hall t with rfl | rfl | rfl
  · simp [hk]
  · simp [projection, hi, h]
  · simp [projection, hj, h]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (d : E → V × V)

/-- The same signed mixture on two groups of the same order ties on every
graph if even one of the three colours is absent. -/
theorem missing (h : card A = card B) (hw : ∃ k, w k = 0) :
    read d (blend w (projection A H)) = read d (blend w (projection B H)) := by
  obtain ⟨e, he⟩ := pair_equiv w H A B h hw
  rw [read, read, card_congr e]
  congr 1
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => e)
  intro q
  exact Finset.prod_congr rfl fun _ _ => he _ _

/-- For nonnegative weights, the uncoloured sixteen-entry graph separates
precisely when all three colours occur. -/
theorem wiring_iff [Nonempty H] (hw : ∀ k, 0 ≤ w k) :
    read wiring (blend w (projection (ZMod 49) H)) ≠
      read wiring (blend w (projection (ZMod 7 × ZMod 7) H)) ↔ ∀ k, 0 < w k := by
  refine ⟨fun h k => (hw k).lt_of_ne ?_, fun h => (blend_sharp w H h).2⟩
  intro hk
  exact h (missing w H _ _ wiring (by simp [ZMod.card]) ⟨k, hk.symm⟩)

end TDCSG.Physics.TorsionGraph
