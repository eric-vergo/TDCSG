/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Shared
public import TDCSG.Tensor.RobustCut

/-!
# Two simultaneous errors in a product of shared indices

The original coordinate grid and energy bound feed every cut at once.
-/

@[expose] public section

namespace TDCSG.Tensor

noncomputable section

variable {F I : Type*} [Fintype F]

open Classical in
/-- Flattening only reorders coefficients. -/
theorem sum_merge {D : F → Type*} [∀ x, Fintype (D x)] {R : Type*} [AddCommMonoid R]
    (f : (∀ x, D x) → R) (U : Set F) :
    ∑ a, f a = ∑ b : (∀ x : U, D x), ∑ c : (∀ x : ↥Uᶜ, D x), f (merge U b c) := by
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ U) D).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

open Classical in
theorem energy_flatten {D : F → Type*} [∀ x, Fintype (D x)] (T : (∀ x, D x) → ℝ) (U : Set F) :
    energy (flatten T U) = ∑ a, T a ^ 2 :=
  (sum_merge (fun a ↦ T a ^ 2) U).symm

open Classical in
/-- The two-error rank bound for every cut of the same tensor decomposition. -/
theorem robust_shared [Finite I] (p : F → I) (L : I → Type*)
    [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)] (Z G E : (∀ x, L (p x)) → ℝ)
    {b q : ℕ} {ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε) (hε' : ε < 1)
    (h : shared ℝ p L = Z + G + E)
    (hZ : ∀ a, ∃ z : ℤ, Z a = ((2 : ℝ) ^ b)⁻¹ * z)
    (hG : ∀ a, ∃ z : ℤ, G a = (2 : ℝ) ^ q * z)
    (he : ∑ a, E a ^ 2 ≤ ε ^ 2 * ∑ a, shared ℝ p L a ^ 2) (U : Set F) :
    retained b q ε * (flatten (shared ℝ p L) U).rank ≤ ((flatten Z U).rank : ℝ) := by
  let := Fintype.ofFinite I
  have H := shared_blocks ℝ p L U
  rw [H.rank]
  refine robust_cut _ _ _ H.row_inj H.col_inj H.minor H.energy_eq
    (flatten Z U) (flatten G U) (flatten E U) b q ε hq hε hε' ?_ ?_ ?_ ?_
  · rw [h]; rfl
  · exact fun a c ↦ hZ (merge U a c)
  · exact fun a c ↦ hG (merge U a c)
  · exact (energy_flatten E U).trans_le (he.trans_eq
      (congrArg (ε ^ 2 * ·) (energy_flatten (shared ℝ p L) U).symm))

end

end TDCSG.Tensor
