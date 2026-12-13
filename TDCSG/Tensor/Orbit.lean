/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Cut

/-!
# Tensors of finite orbit samples

Restrict the equivalence relation after taking ambient reachability.
Intermediate points do not have to occur in the sample.
-/

@[expose] public section

namespace TDCSG.Tensor

noncomputable section

variable {F I X : Type*} (s : Setoid F) (D : Type*)

open Classical in
/-- Indicator tensor of configurations constant on related pairs. -/
def orbitTensor (a : F → D) : ℂ :=
  if ∀ x y, s.r x y → a x = a y then 1 else 0

theorem orbitTensor_eq_shared [Nonempty D] (p : F → I) (hp : ∀ x y, p x = p y ↔ s.r x y) :
    orbitTensor s D = shared ℂ p (fun _ ↦ D) := by
  classical
  funext a
  have he : (∀ x y, s.r x y → a x = a y) ↔ ∃ d : I → D, ∀ x, d (p x) = a x := by
    constructor
    · intro h
      have hf : Function.FactorsThrough a p := fun x y hxy ↦ h x y ((hp x y).mp hxy)
      exact ⟨_, hf.extend_apply (fun _ ↦ Classical.arbitrary D)⟩
    · rintro ⟨d, hd⟩ x y h
      rw [← hd x, ← hd y, (hp x y).mpr h]
  simp only [orbitTensor, shared, he]

variable [Fintype F] [Fintype D] [Nonempty D]

open Classical in
/-- One independent index per class that meets both sides. -/
theorem rank_orbitTensor (U : Set F) :
    (flatten (orbitTensor s D) U).rank =
      Fintype.card D ^ Fintype.card {i // Split (Quotient.mk s) U i} := by
  rw [orbitTensor_eq_shared s D (Quotient.mk s) (fun _ _ ↦ Quotient.eq)]
  simpa using rank_shared ℂ (Quotient.mk s) (fun _ ↦ D) U

open Classical in
theorem cutValue_orbitTensor (z : F → ℂ) :
    cutValue z (orbitTensor s D) =
      ∑ i : Quotient s, delta (sites z (Quotient.mk s) i) * Real.logb 2 (Fintype.card D) := by
  rw [orbitTensor_eq_shared s D (Quotient.mk s) (fun _ _ ↦ Quotient.eq)]
  exact cutValue_shared ℂ z (Quotient.mk s) (fun _ ↦ D)

/-- Binary orbit tensor pulled back along the sample positions. -/
def bits (r : Setoid X) (z : F → X) := orbitTensor (Setoid.comap z r) Bool

variable (r : Setoid ℂ) (z : F → ℂ)

theorem cutValue_bits_of_related (h : ∀ x y, r.r (z x) (z y)) :
    cutValue z (bits r z) = delta (Finset.univ.image z) := by
  rw [bits, orbitTensor_eq_shared _ _ (fun _ ↦ ()) (fun x y ↦ ⟨fun _ ↦ h x y, fun _ ↦ rfl⟩)]
  refine (cutValue_shared ℂ z (fun _ ↦ ()) (fun _ ↦ Bool)).trans ?_
  simp [sites, Real.logb, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem cutValue_bits_of_separated (h : ∀ x y, r.r (z x) (z y) → x = y) :
    cutValue z (bits r z) = 0 := by
  classical
  rw [bits, orbitTensor_eq_shared _ _ (id : F → F)
    (fun x y ↦ ⟨fun e ↦ (show x = y from e) ▸ (Setoid.comap z r).refl x, h x y⟩)]
  refine (cutValue_shared ℂ z id (fun _ ↦ Bool)).trans ?_
  have he (i : F) : sites z id i = {z i} := by
    ext w
    simp [sites, eq_comm]
  simp [he]

/-- Two marked positions, allowing coincidence. -/
def pair (x y : ℂ) (i : Bool) : ℂ := if i then y else x

/-- Measured on the actual two-point coefficient tensor. -/
def pairValue (x y : ℂ) : ℝ := cutValue (pair x y) (bits r (pair x y))

open Classical in
theorem pairValue_eq (x y : ℂ) :
    pairValue r x y = if r.r x y then dist x y else 0 := by
  unfold pairValue
  split
  next h =>
    rw [cutValue_bits_of_related]
    · have he : Finset.univ.image (pair x y) = {x, y} := by
        ext w
        simp [pair, or_comm, eq_comm]
      rw [he, delta_pair]
    · rintro (_ | _) (_ | _)
      · exact r.refl _
      · exact h
      · exact r.symm h
      · exact r.refl _
  next h =>
    apply cutValue_bits_of_separated
    rintro (_ | _) (_ | _) e
    · rfl
    · exact (h e).elim
    · exact (h (r.symm e)).elim
    · rfl

theorem pairValue_pos_iff {x y : ℂ} (hne : x ≠ y) : 0 < pairValue r x y ↔ r.r x y := by
  classical
  by_cases h : r.r x y <;> simp [pairValue_eq, h, hne]

end

end TDCSG.Tensor
