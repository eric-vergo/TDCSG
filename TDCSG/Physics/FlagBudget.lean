/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Ancilla dimension for a readable recovery flag

Columns of the visible coefficient matrix are indexed by erased basis
coordinate and logical letter. Their Gram matrix is block diagonal in the
letter. A decoder is one isometry into logical output and orthogonal success
and failure ancilla sectors. Measurement reads that ancilla partition.
-/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace ComplexOrder

namespace TDCSG.Physics.FlagBudget

variable {ι e v : Type*} [Fintype ι] [Fintype e] [Fintype v]
  [DecidableEq ι] [DecidableEq e] [DecidableEq v]

/-- The coefficient Gram matrix, in the convention with the conjugate in
the first argument. The erased density matrix is its transpose. -/
abbrev gram {m n : Type*} [Fintype m] (A : Matrix m n ℂ) : Matrix n n ℂ := Aᴴ * A

/-- An isometric decoder on all visible inputs, with one common success
amplitude per letter and a success marginal given by its Gram matrix. -/
def Achievable (V : Matrix v (e × ι) ℂ) (S : Matrix e e ℂ) (s f : ℕ) : Prop :=
  ∃ (U : Matrix ((Fin s × ι) ⊕ (Fin f × ι)) v ℂ) (C : Matrix (Fin s) e ℂ),
    gram U = 1 ∧ gram C = S ∧ toRows₁ (U * V) = blockDiagonal (fun _ : ι ↦ C)

section Gram

variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq l]

omit [Fintype n] [DecidableEq m] [DecidableEq n] [DecidableEq l] in
private theorem gram_mul (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    gram (A * B) = Bᴴ * gram A * B := by
  simp only [gram, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype n] [DecidableEq m] [DecidableEq n] [DecidableEq l] in
private theorem gram_fromRows (A : Matrix m n ℂ) (B : Matrix l n ℂ) :
    gram (fromRows A B) = gram A + gram B := by
  rw [gram, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem gram_blockDiagonal (B : ι → Matrix m n ℂ) :
    gram (blockDiagonal B) = blockDiagonal (fun i ↦ gram (B i)) := by
  simp only [gram, blockDiagonal_conjTranspose, blockDiagonal_mul]

omit [DecidableEq l] in
private theorem gram_embedding (h : Fintype.card m ≤ Fintype.card l) :
    ∃ J : Matrix l m ℂ, gram J = 1 := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Matrix.of (fun x y ↦ if x = j y then 1 else 0), ?_⟩
  apply Matrix.ext
  intro a b
  simp only [gram, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp [apply_ite, Finset.sum_ite_eq', Finset.mem_univ]
  · rw [ite_eq_right hab]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = j a
    · subst x
      simp [show j a ≠ j b from fun hj ↦ hab (j.injective hj)]
    · simp [hx]

private theorem spectral_matrix {M : Matrix n n ℂ} (h : M.IsHermitian) :
    M = (h.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i ↦ (h.eigenvalues i : ℂ)) *
        (h.eigenvectorUnitary : Matrix n n ℂ)ᴴ := h.spectral_theorem

omit [DecidableEq m] [DecidableEq n] in
/-- A Gram factor exists in a given row space precisely when the matrix is
positive semidefinite and its rank fits in that space. -/
theorem exists_gram_iff (M : Matrix n n ℂ) :
    (∃ A : Matrix m n ℂ, gram A = M) ↔ M.PosSemidef ∧ M.rank ≤ Fintype.card m := by
  classical
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨posSemidef_conjTranspose_mul_self A,
      (rank_conjTranspose_mul_self A).trans_le A.rank_le_card_height⟩
  · rintro ⟨hM, hr⟩
    let U : Matrix n n ℂ := hM.1.eigenvectorUnitary
    let d (i : n) : ℂ := Real.sqrt (hM.1.eigenvalues i)
    let R : Matrix n n ℂ := diagonal d * Uᴴ
    let q (i : n) := hM.1.eigenvalues i ≠ 0
    let A : Matrix {i // q i} n ℂ := R.submatrix Subtype.val id
    have hR : gram R = M := by
      have hd : (diagonal d)ᴴ = diagonal d := by simp [d]
      have hdd : diagonal d * diagonal d =
          diagonal (fun i ↦ (hM.1.eigenvalues i : ℂ)) := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext i
        dsimp only [d]
        exact_mod_cast Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
      dsimp only [gram, R]
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hd,
        Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal d), hdd]
      exact (Matrix.mul_assoc ..).symm.trans (spectral_matrix hM.1).symm
    have hA : gram A = M := by
      refine Eq.trans ?_ hR
      apply Matrix.ext
      intro i j
      simp only [gram, Matrix.mul_apply, conjTranspose_apply, A, submatrix_apply, id_eq]
      rw [← Finset.sum_subtype (Finset.univ.filter q) (by simp)
        (fun x ↦ star (R x i) * R x j), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : q x
      · exact ite_eq_left hx
      · change ¬ hM.1.eigenvalues x ≠ 0 at hx
        simp [not_not.mp hx, R, diagonal_mul, d]
    obtain ⟨J, hJ⟩ := gram_embedding (m := {i // q i}) (l := m)
      (hM.1.rank_eq_card_non_zero_eigs ▸ hr)
    exact ⟨J * A, by rw [gram_mul, hJ, Matrix.mul_one]; exact hA⟩

set_option linter.unusedFintypeInType false in
omit [DecidableEq n] in
private theorem exists_gram_isometry_same (A B : Matrix m n ℂ) (h : gram A = gram B) :
    ∃ U : Matrix m m ℂ, gram U = 1 ∧ U * A = B := by
  classical
  let a := A.toEuclideanLin
  let b := B.toEuclideanLin
  have hab : a.adjoint ∘ₗ a = b.adjoint ∘ₗ b := by
    simpa only [gram, toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint] using
      congrArg toEuclideanLin h
  have hker : a.ker = b.ker := by
    rw [← a.ker_adjoint_comp_self, ← b.ker_adjoint_comp_self, hab]
  let L₀ := (a.ker.liftQ b hker.le).comp a.quotKerEquivRange.symm.toLinearMap
  have hL₀ (x) : L₀ ⟨a x, LinearMap.mem_range_self a x⟩ = b x := by
    simp [L₀, LinearMap.quotKerEquivRange_symm_apply_image]
  let L : a.range →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    ⟨L₀, by
      rintro ⟨_, x, rfl⟩
      rw [hL₀]
      change ‖b x‖ = ‖a x‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ,
        ← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right]
      exact congrArg (fun T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n ↦
        (⟪x, T x⟫_ℂ).re) hab.symm⟩
  let U : Matrix m m ℂ := toEuclideanLin.symm L.extend.toLinearMap
  refine ⟨U, ?_, ?_⟩
  · apply toEuclideanLin.injective
    simpa only [gram, toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint,
      toLpLin_one, U, LinearEquiv.apply_symm_apply] using L.extend.adjoint_comp_self'
  · apply toEuclideanLin.injective
    rw [toLpLin_mul_same]
    dsimp only [U]
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change L.extend (a x) = b x
    exact (L.extend_apply ⟨a x, LinearMap.mem_range_self a x⟩).trans (hL₀ x)

set_option linter.unusedFintypeInType false in
omit [DecidableEq n] [DecidableEq l] in
/-- Two families with equal Gram matrices are related by an isometry on the
whole source space, provided the whole source fits in the target. -/
theorem exists_gram_isometry (A : Matrix m n ℂ) (B : Matrix l n ℂ)
    (h : gram A = gram B) (hd : Fintype.card m ≤ Fintype.card l) :
    ∃ U : Matrix l m ℂ, gram U = 1 ∧ U * A = B := by
  classical
  obtain ⟨J, hJ⟩ := gram_embedding hd
  obtain ⟨W, hW, hWA⟩ := exists_gram_isometry_same (J * A) B
    (by rw [gram_mul, hJ, Matrix.mul_one]; exact h)
  exact ⟨W * J, by rw [gram_mul, hW, Matrix.mul_one]; exact hJ, by rw [Matrix.mul_assoc, hWA]⟩

end Gram


section Blocks

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedFintypeInType false in
omit [DecidableEq n] in
private theorem posSemidef_blockDiagonal_iff (R : ι → Matrix n n ℂ) :
    (blockDiagonal R).PosSemidef ↔ ∀ i, (R i).PosSemidef := by
  constructor
  · intro h i
    convert h.submatrix (fun j ↦ (j, i)) using 1
    ext
    simp
  · intro h
    choose B hB using fun i ↦ (exists_gram_iff (m := n) (R i)).mpr
      ⟨h i, (R i).rank_le_card_height⟩
    have hG : gram (blockDiagonal B) = blockDiagonal R := by
      rw [gram_blockDiagonal]
      exact congrArg blockDiagonal (funext hB)
    exact (exists_gram_iff (m := n × ι) _).mp ⟨_, hG⟩ |>.1

omit [DecidableEq n] in
/-- For positive semidefinite record blocks the dimension of their combined
coefficient span is the sum of their ranks. -/
theorem rank_blockDiagonal (R : ι → Matrix n n ℂ) (hR : ∀ i, (R i).PosSemidef) :
    (blockDiagonal R).rank = ∑ i, (R i).rank := by
  classical
  let U (i : ι) : Matrix n n ℂ := (hR i).1.eigenvectorUnitary
  let d (i : ι) (j : n) : ℂ := (hR i).1.eigenvalues j
  let D := diagonal (fun x : n × ι ↦ d x.2 x.1)
  have hspec : blockDiagonal R = blockDiagonal U * D * (blockDiagonal U)ᴴ := by
    dsimp only [D]
    rw [← blockDiagonal_diagonal d, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun i ↦ spectral_matrix (hR i).1)
  have hu : gram (blockDiagonal U) = (1 : Matrix (n × ι) (n × ι) ℂ) := by
    rw [gram_blockDiagonal, ← blockDiagonal_one]
    refine congrArg blockDiagonal (funext fun i ↦ ?_)
    exact Unitary.coe_star_mul_self (hR i).1.eigenvectorUnitary
  have hD : (blockDiagonal R).rank = D.rank := by
    apply le_antisymm
    · rw [hspec]
      exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    · have he : (blockDiagonal U)ᴴ * blockDiagonal R * blockDiagonal U = D := by
        rw [hspec]
        have hh : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := hu
        calc
          _ = ((blockDiagonal U)ᴴ * blockDiagonal U) * D *
              ((blockDiagonal U)ᴴ * blockDiagonal U) := by simp only [Matrix.mul_assoc]
          _ = D := by rw [hh, Matrix.one_mul, Matrix.mul_one]
      rw [← he]
      exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
  rw [hD]
  dsimp only [D]
  rw [rank_diagonal]
  let Q := {x : n × ι // d x.2 x.1 ≠ 0}
  let P := fun i : ι ↦ {j : n // (hR i).1.eigenvalues j ≠ 0}
  have eqv : Q ≃ Σ i, P i :=
    { toFun := fun x ↦ ⟨x.1.2, x.1.1, by simpa [d] using x.2⟩
      invFun := fun x ↦ ⟨(x.2.1, x.1), by simpa [d] using x.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  exact (Fintype.card_congr eqv).trans
    (Fintype.card_sigma.trans (Finset.sum_congr rfl fun i _ ↦
      (hR i).1.rank_eq_card_non_zero_eigs.symm))

end Blocks

omit [Fintype e] [DecidableEq e] in
private theorem failure_gram {s f : ℕ} (V : Matrix v (e × ι) ℂ)
    (U : Matrix ((Fin s × ι) ⊕ (Fin f × ι)) v ℂ) (C : Matrix (Fin s) e ℂ)
    (S : Matrix e e ℂ) (ρ : ι → Matrix e e ℂ)
    (hV : gram V = blockDiagonal ρ) (hU : gram U = 1) (hC : gram C = S)
    (hS : toRows₁ (U * V) = blockDiagonal (fun _ : ι ↦ C)) :
    gram (toRows₂ (U * V)) = blockDiagonal (fun i ↦ ρ i - S) := by
  have h : gram (toRows₁ (U * V)) + gram (toRows₂ (U * V)) = blockDiagonal ρ := by
    rw [← gram_fromRows, fromRows_toRows, gram_mul, hU, Matrix.mul_one]
    exact hV
  rw [hS, gram_blockDiagonal] at h
  simp_rw [hC] at h
  rw [show (fun i ↦ ρ i - S) = ρ - (fun _ ↦ S) from rfl, blockDiagonal_sub, ← h,
    add_sub_cancel_left]

omit [DecidableEq e] in
/-- Exact memory cost with a fixed split of the decoder ancilla. The
dimension bound on the full visible input also counts unused directions. -/
theorem achievable_iff [Nonempty ι] (V : Matrix v (e × ι) ℂ) (ρ : ι → Matrix e e ℂ)
    (hV : gram V = blockDiagonal ρ) (S : Matrix e e ℂ) (s f : ℕ) :
    Achievable V S s f ↔
      S.PosSemidef ∧ (∀ i, (ρ i - S).PosSemidef) ∧
        S.rank ≤ s ∧ (∑ i, (ρ i - S).rank) ≤ Fintype.card ι * f ∧
        Fintype.card v ≤ Fintype.card ι * (s + f) := by
  have hd : Fintype.card ((Fin s × ι) ⊕ (Fin f × ι)) = Fintype.card ι * (s + f) := by
    simp [Nat.mul_add, Nat.mul_comm]
  have hf : Fintype.card (Fin f × ι) = Fintype.card ι * f := by simp [Nat.mul_comm]
  constructor
  · rintro ⟨U, C, hU, hC, hS⟩
    have hc := (exists_gram_iff S).mp ⟨C, hC⟩
    have hF := (exists_gram_iff _).mp ⟨_, failure_gram V U C S ρ hV hU hC hS⟩
    have hp := (posSemidef_blockDiagonal_iff _).mp hF.1
    have hdim : Fintype.card v ≤ Fintype.card ((Fin s × ι) ⊕ (Fin f × ι)) := by
      exact ((rank_one (n := v) (R := ℂ)).symm.trans_le
        ((exists_gram_iff _).mp ⟨U, hU⟩).2)
    exact ⟨hc.1, hp, by simpa using hc.2,
      by simpa only [rank_blockDiagonal _ hp, hf] using hF.2, hd ▸ hdim⟩
  · rintro ⟨hS, hR, hs, hr, hv⟩
    obtain ⟨C, hC⟩ := (exists_gram_iff (m := Fin s) S).mpr ⟨hS, by simpa using hs⟩
    obtain ⟨F, hF⟩ := (exists_gram_iff (m := Fin f × ι) _).mpr
      ⟨(posSemidef_blockDiagonal_iff _).mpr hR,
        by simpa only [rank_blockDiagonal _ hR, hf] using hr⟩
    let B := fromRows (blockDiagonal (fun _ : ι ↦ C)) F
    have hB : gram B = gram V := by
      dsimp only [B]
      rw [gram_fromRows, gram_blockDiagonal, hF, hV]
      simp_rw [hC]
      rw [← blockDiagonal_add]
      exact congrArg blockDiagonal (funext fun i ↦ add_sub_cancel _ _)
    obtain ⟨U, hU, hUV⟩ := exists_gram_isometry V B hB.symm (hd ▸ hv)
    exact ⟨U, C, hU, hC, by rw [hUV]; rfl⟩


/-- A readable success branch using a decoder ancilla of total dimension b. -/
def AtBudget (V : Matrix v (e × ι) ℂ) (S : Matrix e e ℂ) (b : ℕ) : Prop :=
  ∃ s f, s + f = b ∧ Achievable V S s f

omit [DecidableEq e] in
/-- Use the smallest possible success sector and put the remaining budget
into the failure sector. The inequalities avoid dividing by the number of letters. -/
theorem atBudget_iff [Nonempty ι] (V : Matrix v (e × ι) ℂ) (ρ : ι → Matrix e e ℂ)
    (hV : gram V = blockDiagonal ρ) (S : Matrix e e ℂ) (b : ℕ) :
    AtBudget V S b ↔
      S.PosSemidef ∧ (∀ i, (ρ i - S).PosSemidef) ∧ S.rank ≤ b ∧
        (∑ i, (ρ i - S).rank) ≤ Fintype.card ι * (b - S.rank) ∧
        Fintype.card v ≤ Fintype.card ι * b := by
  constructor
  · rintro ⟨s, f, rfl, h⟩
    obtain ⟨hp, hR, hs, hf, hd⟩ := (achievable_iff V ρ hV S s f).mp h
    refine ⟨hp, hR, by omega, hf.trans (Nat.mul_le_mul_left _ ?_), hd⟩
    omega
  · rintro ⟨hp, hR, hs, hf, hd⟩
    have h : S.rank + (b - S.rank) = b := Nat.add_sub_of_le hs
    exact ⟨S.rank, b - S.rank, h,
      (achievable_iff V ρ hV S _ _).mpr ⟨hp, hR, le_rfl, hf, by simpa only [h] using hd⟩⟩

/-- A decoder whose failure coefficients also retain the input letter.
The decoder may mix unused directions when completing the isometry. -/
def RetainsOnCode (V : Matrix v (e × ι) ℂ) (S : Matrix e e ℂ) (s f : ℕ) : Prop :=
  ∃ (U : Matrix ((Fin s × ι) ⊕ (Fin f × ι)) v ℂ) (C : Matrix (Fin s) e ℂ)
    (F : ι → Matrix (Fin f) e ℂ), gram U = 1 ∧ gram C = S ∧
      U * V = fromRows (blockDiagonal fun _ : ι ↦ C) (blockDiagonal F)

omit [DecidableEq e] in
/-- Retaining the letter on the occupied span replaces the aggregate failure
rank bound by a separate failure rank bound at each letter. -/
theorem retainsOnCode_iff [Nonempty ι] (V : Matrix v (e × ι) ℂ)
    (ρ : ι → Matrix e e ℂ) (hV : gram V = blockDiagonal ρ) (S : Matrix e e ℂ) (s f : ℕ) :
    RetainsOnCode V S s f ↔
      S.PosSemidef ∧ (∀ i, (ρ i - S).PosSemidef ∧ (ρ i - S).rank ≤ f) ∧
        S.rank ≤ s ∧ Fintype.card v ≤ Fintype.card ι * (s + f) := by
  have hd : Fintype.card ((Fin s × ι) ⊕ (Fin f × ι)) = Fintype.card ι * (s + f) := by
    simp [Nat.mul_add, Nat.mul_comm]
  constructor
  · rintro ⟨U, C, F, hU, hC, hUV⟩
    have hc := (exists_gram_iff S).mp ⟨C, hC⟩
    have hF := failure_gram V U C S ρ hV hU hC (by rw [hUV]; rfl)
    rw [hUV, toRows₂_fromRows, gram_blockDiagonal] at hF
    have hFV := blockDiagonal_injective hF
    have hdim := (rank_one (n := v) (R := ℂ)).symm.trans_le
      ((exists_gram_iff _).mp ⟨U, hU⟩).2
    refine ⟨hc.1, fun i ↦ ?_, by simpa using hc.2, hd ▸ hdim⟩
    simpa using (exists_gram_iff _).mp ⟨F i, congrFun hFV i⟩
  · rintro ⟨hS, hR, hs, hv⟩
    obtain ⟨C, hC⟩ := (exists_gram_iff (m := Fin s) S).mpr ⟨hS, by simpa using hs⟩
    choose F hF using fun i ↦ (exists_gram_iff (m := Fin f) (ρ i - S)).mpr (by simpa using hR i)
    let B := fromRows (blockDiagonal (fun _ : ι ↦ C)) (blockDiagonal F)
    have hB : gram B = gram V := by
      dsimp only [B]
      rw [gram_fromRows, gram_blockDiagonal, gram_blockDiagonal, hV, ← blockDiagonal_add]
      exact congrArg blockDiagonal (funext fun i ↦ by
        change gram C + gram (F i) = ρ i
        rw [hC, hF, add_sub_cancel])
    obtain ⟨U, hU, hUV⟩ := exists_gram_isometry V B hB.symm (hd ▸ hv)
    exact ⟨U, C, F, hU, hC, hUV⟩

section FullLabels

variable {w : ι → Type*} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)]

/-- The direct sum of the individual isometries retains the label on
both occupied and unused visible directions. The success factor is shared. -/
def RetainsOnInput (V : ∀ i, Matrix (w i) e ℂ) (S : Matrix e e ℂ) (s f : ℕ) : Prop :=
  ∃ C : Matrix (Fin s) e ℂ, gram C = S ∧ ∀ i,
    ∃ U : Matrix (Fin s ⊕ Fin f) (w i) ℂ, gram U = 1 ∧ toRows₁ (U * V i) = C

omit [Fintype ι] [DecidableEq ι] [DecidableEq e] in
/-- Full input label retention tests each entire visible block dimension
separately, including unused rows. -/
theorem retainsOnInput_iff (V : ∀ i, Matrix (w i) e ℂ)
    (ρ : ι → Matrix e e ℂ) (hV : ∀ i, gram (V i) = ρ i)
    (S : Matrix e e ℂ) (s f : ℕ) :
    RetainsOnInput V S s f ↔
      S.PosSemidef ∧ S.rank ≤ s ∧ ∀ i, (ρ i - S).PosSemidef ∧
        (ρ i - S).rank ≤ f ∧ Fintype.card (w i) ≤ s + f := by
  constructor
  · rintro ⟨C, hC, h⟩
    have hc := (exists_gram_iff S).mp ⟨C, hC⟩
    refine ⟨hc.1, by simpa using hc.2, fun i ↦ ?_⟩
    obtain ⟨U, hU, hUV⟩ := h i
    have hF : gram (toRows₂ (U * V i)) = ρ i - S := by
      have he : gram (toRows₁ (U * V i)) + gram (toRows₂ (U * V i)) = ρ i := by
        rw [← gram_fromRows, fromRows_toRows, gram_mul, hU, Matrix.mul_one]
        exact hV i
      rw [hUV, hC] at he
      rw [← he, add_sub_cancel_left]
    have hf := (exists_gram_iff _).mp ⟨_, hF⟩
    have hdim := (rank_one (n := w i) (R := ℂ)).symm.trans_le
      ((exists_gram_iff _).mp ⟨U, hU⟩).2
    exact ⟨hf.1, by simpa using hf.2, by simpa using hdim⟩
  · rintro ⟨hS, hs, h⟩
    obtain ⟨C, hC⟩ := (exists_gram_iff (m := Fin s) S).mpr ⟨hS, by simpa using hs⟩
    refine ⟨C, hC, fun i ↦ ?_⟩
    obtain ⟨hR, hf, hv⟩ := h i
    obtain ⟨F, hF⟩ := (exists_gram_iff (m := Fin f) (ρ i - S)).mpr ⟨hR, by simpa using hf⟩
    have hB : gram (V i) = gram (fromRows C F) := by
      rw [hV, gram_fromRows, hC, hF, add_sub_cancel]
    obtain ⟨U, hU, hUV⟩ := exists_gram_isometry (V i) _ hB (by simpa using hv)
    exact ⟨U, hU, by rw [hUV]; rfl⟩

end FullLabels

end TDCSG.Physics.FlagBudget
