/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SpectralOperations

/-!
# Spectral points from nontrivial cuts

All tensors are given in coordinates, with one finite basis per site.
-/

@[expose] public section

open Function Real

namespace TDCSG.Tensor

noncomputable section

variable {K : Type*} [Field K] {P : Type} [Fintype P]

/-- The semiring and restriction laws of a spectral point on a fixed finite set of sites. -/
structure SpectralPoint (P : Type) [Fintype P] (K : Type*) [Field K] where
  val : ∀ {D : P → Type} [∀ p, Fintype (D p)], ((∀ p, D p) → K) → ℝ
  nonneg : ∀ {D : P → Type} [∀ p, Fintype (D p)] (T : (∀ p, D p) → K), 0 ≤ val T
  zero : ∀ (D : P → Type) [∀ p, Fintype (D p)], val (0 : (∀ p, D p) → K) = 0
  one : val (fun _ : P → Unit ↦ (1 : K)) = 1
  mono : ∀ {D E : P → Type} [∀ p, Fintype (D p)] [∀ p, Fintype (E p)]
    {T : (∀ p, D p) → K} {V : (∀ p, E p) → K}, Restricts id T id V → val V ≤ val T
  add : ∀ {D E : P → Type} [∀ p, Fintype (D p)] [∀ p, Fintype (E p)]
    (T : (∀ p, D p) → K) (V : (∀ p, E p) → K), val (directSum T V) = val T + val V
  mul : ∀ {D E : P → Type} [∀ p, Fintype (D p)] [∀ p, Fintype (E p)]
    (T : (∀ p, D p) → K) (V : (∀ p, E p) → K), val (groupedProduct T V) = val T * val V

/-- Prescribe the value of every single shared label over a placed subset.
The complementary sites receive one-dimensional factors. -/
def label (K : Type*) [Field K] (S : Set P) (q : ℕ) :=
  shared K (fun p ↦ @decide (p ∈ S) (Classical.propDecidable _))
    (fun b ↦ Fin (if b then q else 1))

/-- The planar calibration problem for one finite set at positive scale. -/
def PlanarCalibration (K : Type*) [Field K] (z : P → ℂ) : Prop :=
  ∃ φ : SpectralPoint P K, ∀ (s : Finset P) (q : ℕ), 0 < q →
    delta (Finset.univ.image z) * logb 2 (φ.val (label K (s : Set P) q)) =
      delta (s.image z) * logb 2 q

open Classical in
theorem rank_label (K : Type*) [Field K] (S U : Set P) {q : ℕ} (hq : 0 < q) :
    (flatten (label K S q) U).rank =
      if (∃ p ∈ S, p ∈ U) ∧ (∃ p ∈ S, p ∉ U) then q else 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  let : ∀ b : Bool, Nonempty (Fin (if b then q else 1)) := by
    intro b
    cases b
    · exact ⟨⟨0, Nat.zero_lt_one⟩⟩
    · exact ⟨⟨0, hq⟩⟩
  let a (p : P) := @decide (p ∈ S) (Classical.propDecidable _)
  rw [label, rank_shared K a (fun b ↦ Fin (if b then q else 1)) U]
  simp only [Fintype.card_fin]
  have he : (∏ i : {b // Split a U b}, if i.val then q else 1) =
      ∏ i : Bool, if Split a U i then (if i then q else 1) else 1 := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (Split a U)]
    simp [Subtype.property, show ∀ i : {b // ¬ Split a U b}, ¬ Split a U i from fun i ↦ i.2]
  rw [he, Fintype.prod_bool]
  simp [Split, a, and_comm]

open Classical in
/-- The spectral point of a nontrivial cut, over any field. -/
def cutPoint (K : Type*) [Field K] (U : Set P) [Nonempty U] [Nonempty ↥Uᶜ] :
    SpectralPoint P K where
  val T := (flatten T U).rank
  nonneg _ := Nat.cast_nonneg _
  zero D _ := by
    change ((0 : Matrix (∀ p : U, D p) (∀ p : ↥Uᶜ, D p) K).rank : ℝ) = 0
    simp
  one := by
    have he : (fun _ : P → Unit ↦ (1 : K)) =
        shared K (fun _ : P ↦ ()) (fun _ ↦ Unit) := by
      funext x
      exact (ite_eq_left ⟨fun _ ↦ (), fun _ ↦ rfl⟩).symm
    rw [he, rank_shared K (fun _ : P ↦ ()) (fun _ ↦ Unit) U]
    simp
  mono h := Nat.cast_le.mpr (h.rank_le U)
  add T V := by rw [rank_directSum, Nat.cast_add]
  mul T V := by rw [rank_groupedProduct, Nat.cast_mul]

open Classical in
theorem cutPoint_label (K : Type*) [Field K] (U : Set P) [Nonempty U] [Nonempty ↥Uᶜ]
    (S : Set P) {q : ℕ} (hq : 0 < q) :
    (cutPoint K U).val (label K S q) =
      if (∃ p ∈ S, p ∈ U) ∧ (∃ p ∈ S, p ∉ U) then (q : ℝ) else 1 := by
  change ((flatten (label K S q) U).rank : ℝ) = _
  rw [rank_label _ _ _ hq]
  split <;> simp

/-- Exact calibration on any placement of two sites, even when they coincide. -/
theorem planarCalibration_bool (K : Type*) [Field K] (z : Bool → ℂ) :
    PlanarCalibration K z := by
  let U : Set Bool := {true}
  have : Nonempty U := ⟨⟨true,rfl⟩⟩
  have : Nonempty ↥Uᶜ := ⟨⟨false,Bool.false_ne_true⟩⟩
  refine ⟨cutPoint K U, fun s q hq ↦ ?_⟩
  rw [cutPoint_label _ _ _ hq]
  have hs : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Finset.univ := by
    by_cases h : true ∈ s <;> by_cases k : false ∈ s
    · exact .inr (.inr (.inr (by ext b; cases b <;> simp [h,k])))
    · exact .inr (.inl (by ext b; cases b <;> simp [h,k]))
    · exact .inr (.inr (.inl (by ext b; cases b <;> simp [h,k])))
    · exact .inl (by ext b; cases b <;> simp [h,k])
  rcases hs with rfl|rfl|rfl|rfl <;> simp [U, delta, width]

end

end TDCSG.Tensor
