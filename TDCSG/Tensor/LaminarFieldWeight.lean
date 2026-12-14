/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarFieldAction
public import Mathlib.Algebra.Order.Group.PiLex

/-!
# One lexicographic order for all cuts of a shared tensor
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Arithmetic

open Finset Matrix

noncomputable section

variable {F I : Type*} [Fintype F] (p : F → I) (L : I → Type*) [∀ i, Fintype (L i)]

/-- One component per ordered pair of occurrences. -/
abbrev Weight (F : Type*) [Fintype F] := Lex (Fin (Fintype.card (F × F)) → ℤ)

open Classical in
/-- Compare the two values of a common label. -/
def differences (f : F → ℤ) : Weight F :=
  toLex fun i ↦
    let xy := (Fintype.equivFin (F × F)).symm i
    if p xy.1 = p xy.2 then f xy.1 - f xy.2 else 0

def labelCode (i : I) (x : L i) : ℤ := ((Fintype.equivFin _ x).val : ℤ)

/-- Total weight of a physical address. -/
def weight (a : ∀ x, L (p x)) : Weight F := differences p fun x ↦ labelCode L _ (a x)

open Classical in
/-- Contribution from just the occurrences on one side. -/
def rowWeight (U : Set F) (r : Side (fun x ↦ L (p x)) U) : Weight F :=
  differences p fun x ↦ if h : x ∈ U then labelCode L _ (r ⟨_, h⟩) else 0

/-- The occupied physical address of an assignment, ignoring unused labels. -/
def address (d : ∀ i, L i) (x : F) : L (p x) := d (p x)

theorem weight_address (d : ∀ i, L i) : weight p L (address p L d) = 0 := by
  classical
  apply ofLex.injective
  funext i
  simp only [weight, differences, address, ofLex_toLex, ofLex_zero, Pi.zero_apply]
  split
  · next h => rw [h, sub_self]
  · rfl

variable {U : Set F}

theorem weight_replace (r : Side (fun x ↦ L (p x)) U) (a : ∀ x, L (p x)) :
    weight p L (replaceSide r a) - weight p L a =
      rowWeight p L U r - rowWeight p L U (fun i ↦ a i) := by
  classical
  apply ofLex.injective
  funext i
  simp only [weight, rowWeight, differences, ofLex_sub, ofLex_toLex, Pi.sub_apply]
  generalize (Fintype.equivFin (F × F)).symm i = xy
  by_cases hx : xy.1 ∈ U <;> by_cases hy : xy.2 ∈ U <;>
    simp [replaceSide, merge, hx, hy] <;> split <;> ring

private theorem agree {d e : ∀ i, L i}
    (h : rowWeight p L U (fun x ↦ address p L d x) =
      rowWeight p L U (fun x ↦ address p L e x)) (i : I) (hi : Split p U i) :
    d i = e i := by
  classical
  rcases hi with ⟨⟨x, hx, rfl⟩, y, hy, he⟩
  have hxy := congrFun (congrArg ofLex h) (Fintype.equivFin (F × F) (x, y))
  change y ∉ U at hy
  simp only [rowWeight, differences, ofLex_toLex] at hxy
  rw [Equiv.symm_apply_apply] at hxy
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  simpa [address, he.symm, hx, hy, labelCode] using hxy

variable [Fintype I]

open Classical in
/-- A tie with any one pivot accounts for at most one crossing assignment.
The extra labels, including unused ones, are sampled independently. -/
theorem card_ties (U : Set F) (w : Weight F) :
    #{d : ∀ i, L i | rowWeight p L U (fun x ↦ address p L d x) = w} *
      Fintype.card (Crossing p L U) ≤ Fintype.card (∀ i, L i) := by
  let B := {d : ∀ i, L i | rowWeight p L U (fun x ↦ address p L d x) = w}
  let f (a : B × Crossing p L U) (i : I) :=
    if hi : Split p U i then a.2 ⟨i, hi⟩ else a.1.val i
  have hf : Function.Injective f := by
    rintro ⟨⟨d, hd⟩, k⟩ ⟨⟨e, he⟩, l⟩ h
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) ?_
    · by_cases hi : Split p U i
      · exact agree p L (hd.trans he.symm) i hi
      · simpa [f, hi] using congrFun h i
    · funext ⟨i, hi⟩
      simpa [f, hi] using congrFun h i
  simpa [B, Fintype.card_prod, Fintype.card_subtype] using Fintype.card_le_of_injective _ hf

end

end TDCSG.Tensor.Laminar.Arithmetic
