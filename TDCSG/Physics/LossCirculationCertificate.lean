/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.LossCirculation
import Mathlib.Tactic

/-!
# A direct checker for weighted deletion orders

Charge a row to its earlier endpoint. The tally is a linear pass over these
charges and is independent of the algorithm used to propose the order.
-/

@[expose] public section

open scoped Matrix

namespace TDCSG.Physics.LossCirculation

variable {n m : ℕ} {L R : Type*}

/-- The earlier endpoint of a row in the candidate deletion order. -/
def earlier (time : Fin m → ℕ) (edge : Fin m × Fin m) : Fin m :=
  if time edge.1 < time edge.2 then edge.1 else edge.2

/-- Count how many rows are charged to each vertex. -/
def tally (charges : List (Fin m)) : Vector ℕ m :=
  charges.foldl (fun counts i ↦ counts.set i.val (counts.get i + 1) i.isLt)
    (Vector.replicate m 0)

private theorem fold_increase_get (charges : List (Fin m)) (counts : Vector ℕ m) (v : Fin m) :
    (charges.foldl (fun c i ↦ c.set i.val (c.get i + 1) i.isLt) counts).get v =
      counts.get v + charges.countP (· == v) := by
  induction charges generalizing counts with
  | nil => simp
  | cons i tail ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    by_cases h : i = v
    · subst i
      change (counts.set v.val (counts.get v + 1) v.isLt)[v.val] + _ = _
      rw [Vector.getElem_set_self]
      simp
      omega
    · have hv : i.val ≠ v.val := fun he ↦ h (Fin.ext he)
      change (counts.set i.val (counts.get i + 1) i.isLt)[v.val] + _ = _
      rw [Vector.getElem_set_ne _ _ hv]
      simp [h, Vector.get]

/-- The mutable-array tally counts exactly the rows charged to a vertex. -/
theorem tally_get (charges : List (Fin m)) (v : Fin m) :
    (tally charges).get v = charges.countP (· == v) := by
  rw [tally, fold_increase_get]
  simp [Vector.get]

/-- The maximum forward load reported by the replay. -/
def tallyMaximum (charges : List (Fin m)) : ℕ :=
  (tally charges).toList.max?.getD 0

private theorem tally_get_le_maximum (charges : List (Fin m)) (v : Fin m) :
    (tally charges).get v ≤ tallyMaximum charges := by
  apply List.le_max?_getD_of_mem
  rw [Vector.mem_toList_iff]
  exact Vector.getElem_mem v.isLt

/-- The row is counted at precisely its earlier endpoint for distinct
vertex ranks. -/
theorem forwardRows_eq_charge (lost : Fin n → L × R) (index : L ⊕ R ↪ Fin m)
    (priority : Fin m → ℕ) (injective : Function.Injective priority) (v : L ⊕ R) :
    (forwardRows lost (priority ∘ index) v).card =
      (tally ((List.finRange n).map fun x ↦
        earlier priority (index (.inl (lost x).1), index (.inr (lost x).2)))).get (index v) := by
  classical
  rw [tally_get, List.countP_map, List.countP_eq_length_filter]
  simp only [earlier]
  have h (x : Fin n) :
      Incident lost v x ∧ (priority ∘ index) v ≤ (priority ∘ index) (.inl (lost x).1) ∧
        (priority ∘ index) v ≤ (priority ∘ index) (.inr (lost x).2) ↔
      (if priority (index (.inl (lost x).1)) < priority (index (.inr (lost x).2))
        then index (.inl (lost x).1) else index (.inr (lost x).2)) = index v := by
    have hne : priority (index (.inl (lost x).1)) ≠ priority (index (.inr (lost x).2)) :=
      fun he ↦ by cases index.injective (injective he)
    cases v with
    | inl l =>
      by_cases hs : priority (index (.inl (lost x).1)) < priority (index (.inr (lost x).2))
      · constructor
        · intro hv
          simpa [hs] using congrArg index (congrArg Sum.inl hv.1)
        · intro he
          simp only [hs, ↓reduceIte] at he
          have hl := Sum.inl.inj (index.injective he)
          simpa [Incident, ← hl] using hs.le
      · have hlt := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hne)
        constructor
        · rintro ⟨he, _, hr⟩
          have hEq : (lost x).1 = l := he
          rw [← hEq] at hr
          exact (not_le_of_gt hlt hr).elim
        · simp [hs, index.injective.eq_iff]
    | inr r =>
      by_cases hs : priority (index (.inl (lost x).1)) < priority (index (.inr (lost x).2))
      · constructor
        · rintro ⟨he, hl, _⟩
          have hEq : (lost x).2 = r := he
          rw [← hEq] at hl
          exact (not_le_of_gt hs hl).elim
        · simp [hs, index.injective.eq_iff]
      · constructor
        · intro hv
          simpa [hs] using congrArg index (congrArg Sum.inr hv.1)
        · intro he
          simp only [hs, ↓reduceIte] at he
          have hr := Sum.inr.inj (index.injective he)
          simpa [Incident, ← hr] using le_of_not_gt hs
  have hfilter :
      (forwardRows lost (priority ∘ index) v) =
      ((List.finRange n).filter fun x ↦
        ((if priority (index (.inl (lost x).1)) < priority (index (.inr (lost x).2))
          then index (.inl (lost x).1) else index (.inr (lost x).2)) == index v)).toFinset := by
    ext x
    simpa [forwardRows] using h x
  rw [hfilter, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  rfl

/-- The executable forward tally yields a dimension upper bound for every
nonzero branch whose tagged erased effects compress to scalars. -/
theorem card_le_of_tally {I : Type*} [Fintype I] [DecidableEq I]
    (lost : Fin n → L × R) (index : L ⊕ R ↪ Fin m)
    (priority : Fin m → ℕ) (injective : Function.Injective priority)
    (A : Matrix (Fin n) I ℂ) (hA : A ≠ 0)
    (scalar : ∀ v, ∃ c : ℂ, Aᴴ * erasedEffect lost v * A = Matrix.diagonal fun _ ↦ c) :
    Fintype.card I ≤ tallyMaximum ((List.finRange n).map fun x ↦
      earlier priority (index (.inl (lost x).1), index (.inr (lost x).2))) := by
  apply card_le_of_deletion_order lost (priority ∘ index) _ _ A hA scalar
  intro v
  rw [forwardRows_eq_charge lost index priority injective v]
  exact tally_get_le_maximum _ (index v)

end TDCSG.Physics.LossCirculation
