/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Code
public import TDCSG.Tensor.Orbit

/-!
# Phase equations

Edge gains are subtracted in the direction of transport. Labels are formal basis
vectors, even if their holomorphic representatives span only one dimension.
-/

@[expose] public section

namespace TDCSG.Tensor

noncomputable section

variable {F A : Type*} [AddCommGroup A] (e : F → F → A → Prop)

/-- Connected components of the undirected graph obtained by forgetting the gains. -/
def components : Setoid F where
  r := Relation.EqvGen (fun i j ↦ ∃ k, e i j k)
  iseqv := ⟨.refl, .symm _ _, .trans _ _ _⟩

/-- Equations for all selected arrows, including parallel arrows and loops. -/
def Solves (a : F → A) : Prop := ∀ i j k, e i j k → a j + k = a i

open Classical in
/-- Indicator tensor of solutions. -/
def phaseTensor (a : F → A) : ℂ := if Solves e a then 1 else 0

/-- Homogeneous equations, with one free gain per component. -/
def phaseCode : AddSubgroup (F → A) where
  carrier := {a | ∀ i j, (components e).r i j → a i = a j}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun h g i j hij ↦ congrArg₂ (· + ·) (h i j hij) (g i j hij)
  neg_mem' := fun h i j hij ↦ congrArg Neg.neg (h i j hij)

theorem solves_iff {d : F → A} (hd : Solves e d) (a : F → A) :
    Solves e a ↔ a - d ∈ phaseCode e := by
  constructor
  · intro ha i j hij
    change Relation.EqvGen _ i j at hij
    induction hij with
    | rel i j h =>
      obtain ⟨k,hk⟩ := h
      simp only [Pi.sub_apply, ← ha i j k hk, ← hd i j k hk, add_sub_add_right_eq_sub]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h i j k hk
    have he := h i j (.rel i j ⟨k,hk⟩)
    simp only [Pi.sub_apply, ← hd i j k hk] at he
    rw [sub_eq_iff_eq_add.mp he]
    abel

theorem phaseTensor_eq_code {d : F → A} (hd : Solves e d) :
    phaseTensor e = codeTensor (phaseCode e) d := by
  funext a
  by_cases h : Solves e a
  · exact (ite_eq_left h).trans (ite_eq_left ((solves_iff e hd a).mp h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right ((solves_iff e hd a).not.mp h)).symm

theorem phaseTensor_eq_zero_iff : phaseTensor e = 0 ↔ ¬ ∃ a, Solves e a := by
  simp [funext_iff, phaseTensor]

theorem phaseTensor_zero_of_loop {i : F} {k : A} (h : e i i k) (hk : k ≠ 0) :
    phaseTensor e = 0 := by
  rw [phaseTensor_eq_zero_iff]
  rintro ⟨a,ha⟩
  exact hk (add_left_cancel ((ha _ _ _ h).trans (add_zero _).symm))

variable [Fintype F] [Fintype A]

open Classical in
theorem rank_phaseTensor {d : F → A} (hd : Solves e d) (U : Set F) :
    (flatten (phaseTensor e) U).rank = (flatten (orbitTensor (components e) A) U).rank := by
  have h0 : codeTensor (phaseCode e) 0 = orbitTensor (components e) A := by
    funext a
    simp only [codeTensor, sub_zero, orbitTensor]
    rfl
  rw [phaseTensor_eq_code e hd, ← h0]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := phaseCode e))
  exact (rank_codeTensor _ _ U).trans (rank_codeTensor (phaseCode e) 0 U).symm

open Classical in
/-- Each consistent component contributes a diagonal of dimension the group order. -/
theorem cutValue_phaseTensor {d : F → A} (hd : Solves e d) (z : F → ℂ) :
    cutValue z (phaseTensor e) =
      ∑ i : Quotient (components e), delta (sites z (Quotient.mk (components e)) i) *
        Real.logb 2 (Fintype.card A) := by
  rw [← cutValue_orbitTensor]
  simp only [cutValue, logRank, rank_phaseTensor e hd]

end

end TDCSG.Tensor
