/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SpectralMatrix

/-!
# Tensor products and direct sums at the sites of a cut
-/

@[expose] public section

open Matrix Function
open scoped Kronecker

namespace TDCSG.Tensor

noncomputable section

variable {K X Y Z W : Type*} [Field K]

/-- A submatrix which contains all nonzero entries retains full rank. -/
theorem rank_supported [Finite X] [Fintype Y] [Fintype W] (A : Matrix Z W K)
    {r : X → Z} {c : Y → W} (hr : Injective r) (hc : Injective c)
    (hs : ∀ x y, A x y ≠ 0 → x ∈ Set.range r ∧ y ∈ Set.range c) :
    A.rank = (A.submatrix r c).rank := by
  classical
  let := Fintype.ofFinite X
  let L : Matrix Z X K := of fun z x ↦ if r x = z then 1 else 0
  let R : Matrix Y W K := of fun y w ↦ if c y = w then 1 else 0
  refine le_antisymm (MatrixRestriction.rank_le ⟨L, R, ?_⟩) (rank_submatrix_le ..)
  ext z w
  by_cases hz : z ∈ Set.range r
  · obtain ⟨x, rfl⟩ := hz
    by_cases hw : w ∈ Set.range c
    · obtain ⟨y, rfl⟩ := hw
      simp [L, R, Matrix.mul_apply, hr.eq_iff, hc.eq_iff]
    · have hw' : ∀ y, c y ≠ w := fun y he ↦ hw ⟨y,he⟩
      have ha : A (r x) w = 0 := by_contra fun h ↦ hw (hs _ _ h).2
      simp [Matrix.mul_apply, R, hw', ha]
  · have hz' : ∀ x, r x ≠ z := fun x he ↦ hz ⟨x,he⟩
    have ha : A z w = 0 := by_contra fun h ↦ hz (hs _ _ h).1
    simp [Matrix.mul_apply, L, hz', ha]

variable {P : Type*} {D E : P → Type*}

/-- Tensor product grouped site by site. -/
def groupedProduct (T : (∀ p, D p) → K) (V : (∀ p, E p) → K)
    (x : ∀ p, D p × E p) : K :=
  T (fun p ↦ (x p).1) * V (fun p ↦ (x p).2)

private def paired : ((∀ p, D p) × (∀ p, E p)) ≃ (∀ p, D p × E p) where
  toFun x p := (x.1 p, x.2 p)
  invFun x := (fun p ↦ (x p).1, fun p ↦ (x p).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inclusion of the two uniform blocks in the product of local sums. -/
def tag : ((∀ p, D p) ⊕ (∀ p, E p)) → (∀ p, D p ⊕ E p)
  | .inl x => fun p ↦ .inl (x p)
  | .inr y => fun p ↦ .inr (y p)

theorem tag_injective [Nonempty P] : Injective (tag (D := D) (E := E)) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (funext fun i ↦ Sum.inl.inj (congrFun h i))
  · cases congrFun h p
  · cases congrFun h p
  · exact congrArg Sum.inr (funext fun i ↦ Sum.inr.inj (congrFun h i))

/-- All mixed local tags have coefficient zero. -/
def directSum (T : (∀ p, D p) → K) (V : (∀ p, E p) → K) : (∀ p, D p ⊕ E p) → K :=
  extend tag (Sum.elim T V) 0

variable [Fintype P] [∀ p, Fintype (D p)] [∀ p, Fintype (E p)]
  (T : (∀ p, D p) → K) (V : (∀ p, E p) → K) (U : Set P)

open Classical in
theorem rank_groupedProduct :
    (flatten (groupedProduct T V) U).rank = (flatten T U).rank * (flatten V U).rank := by
  rw [← rank_product, ← rank_submatrix (flatten (groupedProduct T V) U) paired paired]
  congr 1
  ext x y
  simp only [submatrix_apply, flatten, of_apply, groupedProduct, kroneckerMap_apply]
  congr 2 <;> funext p <;> by_cases h : p ∈ U <;> simp [merge, h, paired]

open Classical in
theorem rank_directSum [Nonempty U] [Nonempty ↥Uᶜ] :
    (flatten (directSum T V) U).rank = (flatten T U).rank + (flatten V U).rank := by
  have : Nonempty P := ⟨(Classical.arbitrary U).val⟩
  rw [rank_supported (flatten (directSum T V) U) (tag_injective
    (D := fun p : U ↦ D p) (E := fun p : U ↦ E p)) (tag_injective
    (D := fun p : ↥Uᶜ ↦ D p) (E := fun p : ↥Uᶜ ↦ E p)), ← rank_blocks]
  · congr 1
    ext (x|x) (y|y)
    · have h : merge U (tag (.inl x)) (tag (.inl y)) =
          tag (E := E) (.inl (merge U x y)) := by
        funext p
        by_cases hp : p ∈ U <;> simp [merge, hp, tag]
      simp [flatten, directSum, h, tag_injective.extend_apply]
    · have h : ¬∃ a, tag a = merge (D := fun p ↦ D p ⊕ E p) U (tag (.inl x)) (tag (.inr y)) := by
        rintro ⟨(a|a),ha⟩
        · obtain ⟨⟨p,hp⟩⟩ := ‹Nonempty ↥Uᶜ›
          change p ∉ U at hp
          simpa [merge, hp, tag] using congrFun ha p
        · obtain ⟨⟨p,hp⟩⟩ := ‹Nonempty U›
          simpa [merge, hp, tag] using congrFun ha p
      simp [flatten, directSum, extend_apply' _ _ _ h]
    · have h : ¬∃ a, tag a = merge (D := fun p ↦ D p ⊕ E p) U (tag (.inr x)) (tag (.inl y)) := by
        rintro ⟨(a|a),ha⟩
        · obtain ⟨⟨p,hp⟩⟩ := ‹Nonempty U›
          simpa [merge, hp, tag] using congrFun ha p
        · obtain ⟨⟨p,hp⟩⟩ := ‹Nonempty ↥Uᶜ›
          change p ∉ U at hp
          simpa [merge, hp, tag] using congrFun ha p
      simp [flatten, directSum, extend_apply' _ _ _ h]
    · have h : merge U (tag (.inr x)) (tag (.inr y)) =
          tag (D := D) (.inr (merge U x y)) := by
        funext p
        by_cases hp : p ∈ U <;> simp [merge, hp, tag]
      simp [flatten, directSum, h, tag_injective.extend_apply]
  · intro x y h
    have he : ∃ a, tag a = merge (D := fun p ↦ D p ⊕ E p) U x y := by
      by_contra hn
      exact h (extend_apply' _ _ _ hn)
    obtain ⟨a,ha⟩ := he
    cases a with
    | inl a =>
      refine ⟨⟨.inl (fun p ↦ a p), ?_⟩, ⟨.inl (fun p ↦ a p), ?_⟩⟩
      · funext p
        simpa [merge, p.2, tag] using congrFun ha p
      · funext p
        simpa [merge, show p.val ∉ U from p.2, tag] using congrFun ha p
    | inr a =>
      refine ⟨⟨.inr (fun p ↦ a p), ?_⟩, ⟨.inr (fun p ↦ a p), ?_⟩⟩
      · funext p
        simpa [merge, p.2, tag] using congrFun ha p
      · funext p
        simpa [merge, show p.val ∉ U from p.2, tag] using congrFun ha p

end

end TDCSG.Tensor
