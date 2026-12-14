/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Basic

/-!
# Cut rank of a matrix

The cross block sends a vector on the chosen sites to its response outside them.
Its nullity counts inputs whose response stays inside the chosen sites.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.PrimeTensor

open Matrix Finset Module

variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K]

/-- Columns in the chosen set and rows in its complement. -/
def cut (H : Matrix α α K) (s : Finset α) : Matrix ↥(sᶜ : Finset α) s K :=
  H.submatrix Subtype.val Subtype.val

private def inside (H : Matrix α α K) (s : Finset α) : Submodule K (α → K) where
  carrier := {x | ∀ i ∉ s, x i = 0 ∧ (H *ᵥ x) i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp [mulVec_add, (hx i hi).1, (hx i hi).2, (hy i hi).1, (hy i hi).2]
  smul_mem' := by
    intro c x hx i hi
    simp [mulVec_smul, (hx i hi).1, (hx i hi).2]

private theorem cut_mulVec (H : Matrix α α K) (s : Finset α) (x : α → K)
    (hx : ∀ i ∉ s, x i = 0) (i : ↥(sᶜ : Finset α)) :
    (cut H s *ᵥ (fun j => x j)) i = (H *ᵥ x) i := by
  change (∑ j : s, H i j * x j) = ∑ j, H i j * x j
  rw [← sum_subtype s (p := fun j => j ∈ s) (fun _ => Iff.rfl) (fun j => H i j * x j)]
  exact sum_subset (subset_univ _) fun j _ hj => by rw [hx j hj, mul_zero]

private theorem rank_add_inside (H : Matrix α α K) (s : Finset α) :
    (cut H s).rank + finrank K (inside H s) = s.card := by
  let r : inside H s →ₗ[K] (s → K) :=
    { toFun := fun x j => x.val j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective r := by
    intro x y hxy
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ s
    · exact congrFun hxy ⟨j, hj⟩
    · exact (x.property j hj).1.trans (y.property j hj).1.symm
  have hr : LinearMap.range r = LinearMap.ker (cut H s).mulVecLin := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      exact (cut_mulVec H s x.val (fun j hj => (x.property j hj).1) i).trans
        (x.property i (mem_compl.mp i.property)).2
    · intro hv
      let x : α → K := fun j => if h : j ∈ s then v ⟨j, h⟩ else 0
      have hx : ∀ i ∉ s, x i = 0 := fun i hi => dite_eq_right hi
      have he : (fun j : s => x j) = v := by funext j; simp [x]
      refine ⟨⟨x, ?_⟩, he⟩
      intro i hi
      refine ⟨hx i hi, ?_⟩
      let k : ↥(sᶜ : Finset α) := ⟨i, mem_compl.mpr hi⟩
      have h := cut_mulVec H s x hx k
      rw [he] at h
      exact h.symm.trans (congrFun (LinearMap.mem_ker.mp hv) k)
  rw [← LinearMap.finrank_range_of_inj inj, hr, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker, finrank_pi, Fintype.card_coe]

/-- Cut rank is submodular, without a symmetry assumption. -/
theorem cut_submodular (H : Matrix α α K) (s t : Finset α) :
    (cut H (s ∩ t)).rank + (cut H (s ∪ t)).rank ≤ (cut H s).rank + (cut H t).rank := by
  have mono {u v : Finset α} (h : u ⊆ v) : inside H u ≤ inside H v :=
    fun _ hx i hi => hx i (fun hi' => hi (h hi'))
  have h₁ := Submodule.finrank_mono (sup_le (mono (subset_union_left (s₁ := s) (s₂ := t)))
    (mono subset_union_right))
  have h₂ : inside H s ⊓ inside H t ≤ inside H (s ∩ t) := by
    intro x hx i hi
    by_cases hs : i ∈ s
    · exact hx.2 i (fun ht => hi (mem_inter.mpr ⟨hs, ht⟩))
    · exact hx.1 i hs
  have := Submodule.finrank_mono h₂
  have := Submodule.finrank_sup_add_finrank_inf_eq (inside H s) (inside H t)
  have := card_inter_add_card_union s t
  have := rank_add_inside H s
  have := rank_add_inside H t
  have := rank_add_inside H (s ∩ t)
  have := rank_add_inside H (s ∪ t)
  omega

/-- A nonzero cross entry gives positive cut rank. -/
theorem rank_pos {H : Matrix α α K} {s : Finset α} {i j : α}
    (hi : i ∉ s) (hj : j ∈ s) (h : H i j ≠ 0) : 0 < (cut H s).rank := by
  rw [rank_eq_finrank_span_cols, finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨(cut H s).col ⟨j, hj⟩, Submodule.subset_span (Set.mem_range_self _)⟩, ?_⟩
  exact fun he => h (congrFun (congrArg Subtype.val he) ⟨i, mem_compl.mpr hi⟩)

/-- Swapping the sides of a Hermitian cut preserves its rank. -/
theorem cut_compl {H : Matrix α α ℂ} (h : ∀ i j, H i j = star (H j i)) (s : Finset α) :
    (cut H sᶜ).rank = (cut H s).rank := by
  open scoped ComplexOrder in
  rw [← rank_conjTranspose (cut H s)]
  let e : ↥(sᶜᶜ : Finset α) ≃ s :=
    (Equiv.refl α).subtypeEquiv fun _ => by simp
  rw [← rank_submatrix (cut H s)ᴴ e (Equiv.refl _)]
  congr 1
  ext i j
  exact h i j

end TDCSG.Physics.PrimeTensor
