/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# The quantum Singleton bound by ranks

Two disjoint erased blocks have scalar matrix-unit compressions. The remaining
block bounds the dimension of the code, even when both erased marginals are
rank deficient.
-/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace TDCSG.Physics.CollectiveMemory

variable {L A B C : Type*}

/-- Coefficients of the logical columns across three physical factors. -/
abbrev Coefficients (L A B C : Type*) := L → A → B → C → ℂ

/-- Flatten the coefficients across the reference and first physical factor. -/
def cutA (ψ : Coefficients L A B C) : Matrix (L × A) (B × C) ℂ :=
  of fun (i, a) (b, c) ↦ ψ i a b c

/-- Flatten the coefficients with the second physical factor on its own. -/
def siteB (ψ : Coefficients L A B C) : Matrix B (L × A × C) ℂ :=
  of fun b (i, a, c) ↦ ψ i a b c

/-- Interchange the first two physical factors. -/
def swapAB (ψ : Coefficients L A B C) : Coefficients L B A C :=
  fun i b a c ↦ ψ i a b c

variable [Fintype L] [Fintype A] [Fintype B] [Fintype C] [DecidableEq L]

/-- A diagonal block matrix with one copy of the same matrix per logical index. -/
def repeatedBlock (D : Matrix A A ℂ) : Matrix (L × A) (L × A) ℂ :=
  of fun (i, a) (j, b) ↦ if i = j then D a b else 0

/-- The matrix-unit erasure test for the first factor, in row Gram form. -/
def ErasesA (ψ : Coefficients L A B C) : Prop :=
  ∃ D : Matrix A A ℂ, cutA ψ * (cutA ψ)ᴴ = repeatedBlock (L := L) D

private theorem rank_repeated_block (D : Matrix A A ℂ) :
    (repeatedBlock (L := L) D).rank = Fintype.card L * D.rank := by
  classical
  let W := LinearMap.range D.mulVecLin
  let M := repeatedBlock (L := L) D
  let V := LinearMap.range M.mulVecLin
  let slice (x : L × A → ℂ) (i : L) (a : A) := x (i, a)
  have hmul (x : L × A → ℂ) (i : L) (a : A) :
      (M *ᵥ x) (i, a) = (D *ᵥ slice x i) a := by
    simp [M, mulVec, dotProduct, Fintype.sum_prod_type, repeatedBlock, ite_mul, slice]
  have hmem (x : V) (i : L) : slice x i ∈ W := by
    obtain ⟨y, hy⟩ := x.property
    use slice y i
    funext a
    exact (hmul y i a).symm.trans (congrFun hy (i, a))
  let f : V →ₗ[ℂ] (L → W) :=
    { toFun := fun x i ↦ ⟨slice x i, hmem x i⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext p
      exact congrFun (congrArg Subtype.val (congrFun h p.1)) p.2
    · intro y
      choose x hx using fun i ↦ (y i).property
      let z : L × A → ℂ := fun p ↦ x p.1 p.2
      use ⟨M *ᵥ z, ⟨z, rfl⟩⟩
      funext i
      apply Subtype.ext
      funext a
      exact (hmul z i a).trans (congrFun (hx i) a)
  change Module.finrank ℂ V = Fintype.card L * Module.finrank ℂ W
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi_fintype]
  simp

omit [DecidableEq L] in
private theorem rank_cut_le (ψ : Coefficients L A B C) :
    (cutA ψ).rank ≤ (siteB ψ).rank * Fintype.card C := by
  classical
  let W := Submodule.span ℂ (Set.range (siteB ψ).col)
  let V := Submodule.span ℂ (Set.range (cutA ψ).row)
  let f (c : C) : (B × C → ℂ) →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun x b ↦ x (b, c)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf (x : V) (c : C) : f c x ∈ W := by
    have hx := x.property
    refine Submodule.span_induction (p := fun y _ ↦ f c y ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨i, a⟩, rfl⟩
      exact Submodule.subset_span ⟨(i, a, c), rfl⟩
    · simp
    · intro u v _ _ hu hv
      simpa only [map_add] using W.add_mem hu hv
    · intro r u _ hu
      simpa only [map_smul] using W.smul_mem r hu
  let g : V →ₗ[ℂ] (C → W) :=
    { toFun := fun x c ↦ ⟨f c x, hf x c⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext p
    exact congrFun (congrArg Subtype.val (congrFun h p.2)) p.1
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_cols]
  change Module.finrank ℂ V ≤ Module.finrank ℂ W * Fintype.card C
  simpa [Module.finrank_pi_fintype, Nat.mul_comm] using LinearMap.finrank_le_finrank_of_injective hg

omit [Fintype A] in
private theorem rank_gram_of_erase [Nonempty L] [Finite A]
    (ψ : Coefficients L A B C) (h : ErasesA ψ) :
    (cutA ψ).rank = Fintype.card L * (siteB (swapAB ψ)).rank := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨D, hD⟩ := h
  have hD' : siteB (swapAB ψ) * (siteB (swapAB ψ))ᴴ = (Fintype.card L : ℂ) • D := by
    ext a a'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, siteB, of_apply,
      swapAB]
    trans ∑ i : L, D a a'
    · apply Finset.sum_congr rfl
      intro i _
      have hd := congrFun (congrFun hD (i, a)) (i, a')
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, cutA, conjTranspose_apply, repeatedBlock]
      using hd
    · simp
  have hcard : (Fintype.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hr : (siteB (swapAB ψ)).rank = D.rank := by
    rw [← rank_self_mul_conjTranspose (siteB (swapAB ψ)), hD',
      rank_smul_of_mem_nonZeroDivisors D (mem_nonZeroDivisors_of_ne_zero hcard)]
  rw [← rank_self_mul_conjTranspose (cutA ψ), hD, rank_repeated_block, hr]

private theorem rank_pos_of_entry {R S : Type*} [Fintype S]
    (M : Matrix R S ℂ) (r : R) (s : S) (h : M r s ≠ 0) : 0 < M.rank := by
  classical
  let N := M.submatrix (fun _ : Fin 1 ↦ r) (fun _ : Fin 1 ↦ s)
  have hn : N.det ≠ 0 := by simpa [N, Matrix.det_fin_one] using h
  exact (by simp [rank_of_det_ne_zero hn] : 0 < N.rank).trans_le
    (rank_submatrix_le _ _ _)

/-- If either block can be erased and the coefficients are nonzero, the third
block must have room for the entire logical register. -/
theorem singleton_by_ranks (ψ : Coefficients L A B C)
    (hA : ErasesA ψ) (hB : ErasesA (swapAB ψ)) (hψ : ψ ≠ 0) :
    Fintype.card L ≤ Fintype.card C := by
  classical
  have hn : ∃ i a b c, ψ i a b c ≠ 0 := by
    by_contra! hn
    exact hψ (by ext i a b c; exact hn i a b c)
  obtain ⟨i, a, b, c, hn⟩ := hn
  have : Nonempty L := ⟨i⟩
  let dA := (siteB (swapAB ψ)).rank
  let dB := (siteB ψ).rank
  have hda : 0 < dA := rank_pos_of_entry _ a (i, b, c) hn
  have hdb : 0 < dB := rank_pos_of_entry _ b (i, a, c) hn
  have ha : Fintype.card L * dA ≤ dB * Fintype.card C :=
    (rank_gram_of_erase ψ hA).symm.le.trans (rank_cut_le ψ)
  have hb : Fintype.card L * dB ≤ dA * Fintype.card C :=
    (rank_gram_of_erase (swapAB ψ) hB).symm.le.trans (rank_cut_le (swapAB ψ))
  by_contra! h
  have hh := Nat.mul_le_mul ha hb
  rw [show (Fintype.card L * dA) * (Fintype.card L * dB) =
      (Fintype.card L * Fintype.card L) * (dA * dB) by ac_rfl,
    show (dB * Fintype.card C) * (dA * Fintype.card C) =
      (Fintype.card C * Fintype.card C) * (dA * dB) by ac_rfl] at hh
  have h' := Nat.le_of_mul_le_mul_right hh (Nat.mul_pos hda hdb)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_lt_of_lt h h)) h'

end TDCSG.Physics.CollectiveMemory
