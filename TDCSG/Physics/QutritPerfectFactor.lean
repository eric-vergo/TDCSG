/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritGap
import Mathlib.Tactic

/-!
# Removing an exactly decoupled qubit

A perfect second cut forces all amplitudes to use a common ray of the second
qubit. The remaining isometry has the same first erased-reference marginal.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail.Perfect

open MemoryTail

variable {A B C I N : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype N]
  [DecidableEq N]

private lemma eigenline {D : Matrix N N ℂ} (hD : D.IsHermitian) (ht : D.trace = 1)
    (i : N) (hi : hD.eigenvalues i = 1) (hn : ∀ j, 0 ≤ hD.eigenvalues j) :
    ∃ b : N → ℂ, (∑ j, b j * star (b j)) = 1 ∧ D = vecMulVec b (star b) := by
  have hs : ∑ j, hD.eigenvalues j = 1 := by
    simpa [hD.trace_eq_sum_eigenvalues] using congrArg Complex.re ht
  have he : ∑ j ∈ univ.erase i, hD.eigenvalues j = 0 := by
    rw [sum_erase_eq_sub (mem_univ i), hs, hi, sub_self]
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp he
  let U : Matrix N N ℂ := hD.eigenvectorUnitary
  have hd : D = U * diagonal (fun j ↦ (hD.eigenvalues j : ℂ)) * Uᴴ := hD.spectral_theorem
  have hw : D = vecMulVec (fun j ↦ U j i) (star (fun j ↦ U j i)) := by
    rw [hd]
    ext j k
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)]
    · simp [hi, vecMulVec_apply]
    · intro l hl hli
      simp [hz l (mem_erase.mpr ⟨hli, hl⟩)]
  refine ⟨fun j ↦ U j i, ?_, hw⟩
  rw [hw] at ht
  exact ht

omit [DecidableEq N] in
open scoped Classical in
/-- A Hermitian projection of trace one has a unit generator. -/
theorem projection_line {D : Matrix N N ℂ} (hD : D.IsHermitian) (ht : D.trace = 1)
    (hp : D * D = D) :
    ∃ b : N → ℂ, (∑ j, b j * star (b j)) = 1 ∧ D = vecMulVec b (star b) := by
  have hpos : D.PosSemidef := by
    simpa only [hD.eq, hp] using posSemidef_self_mul_conjTranspose D
  obtain ⟨i, hi⟩ : ∃ i, hD.eigenvalues i ≠ 0 := by
    by_contra! hh
    simp [hD.trace_eq_sum_eigenvalues, hh] at ht
  let g := Unitary.conjStarAlgAut ℂ (Matrix N N ℂ) hD.eigenvectorUnitary
  let X := diagonal (fun j ↦ (hD.eigenvalues j : ℂ))
  have hx : D = g X := hD.spectral_theorem
  have hx' : X * X = X := by
    apply_fun g using g.injective
    rw [map_mul, ← hx, hp]
  have he : hD.eigenvalues i * hD.eigenvalues i = hD.eigenvalues i := by
    have := congrArg (fun M ↦ M i i) hx'
    simpa [X, diagonal_mul_diagonal, ← Complex.ofReal_mul] using this
  exact eigenline hD ht i (mul_left_cancel₀ hi (he.trans (mul_one _).symm))
    hpos.eigenvalues_nonneg

/-- A Hermitian difference with zero trace norm vanishes. -/
theorem eq_of_zero {D T : Matrix N N ℂ} (hd : D.IsHermitian) (ht : T.IsHermitian)
    (he : traceNorm (hd.sub ht) = 0) : D = T := by
  have h := hd.sub ht
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i ↦ |h.eigenvalues i|) (fun i _ ↦ abs_nonneg _)).mp he
  have ha : ∀ i, h.eigenvalues i = 0 := fun i ↦ abs_eq_zero.mp (hz i (mem_univ i))
  apply sub_eq_zero.mp
  exact h.spectral_theorem.trans (by simp [Function.comp_def, ha])

variable [DecidableEq I] [Nonempty I] [DecidableEq B] {V : Matrix (A × B × C) I ℂ}
  {τ : Matrix B B ℂ}

/-- The smaller target eigenvalue must vanish since the other cut has four survivors. -/
theorem second_pure (hV : Vᴴ * V = 1) (hB : Fintype.card B = 2)
    (hAC : Fintype.card (A × C) = 4) (hI : Fintype.card I = 3)
    (hτ : τ.PosSemidef) (ht : τ.trace = 1) (he : err (other V) hτ = 0) :
    ∃ b : B → ℂ, (∑ j, b j * star (b j)) = 1 ∧ τ = vecMulVec b (star b) := by
  obtain ⟨i, j, hij, hu⟩ := card_eq_two.mp ((card_univ (α := B)).trans hB)
  let r := hτ.isHermitian.eigenvalues
  have hs : r i + r j = 1 := by
    rw [hτ.isHermitian.trace_eq_sum_eigenvalues, hu, sum_pair hij] at ht
    simpa [r] using congrArg Complex.re ht
  have hh : ∀ k, min (r i) (r j) ≤ r k := by
    intro k
    have hk := mem_univ k
    rw [hu, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hb := rank_min_bound (other_isometry hV) hτ ht hh
  rw [he, hB, hI, hAC] at hb
  norm_num at hb
  rcases le_total (r i) (r j) with hi | hj
  · rw [min_eq_left hi] at hb
    exact eigenline hτ.isHermitian ht j
      (by change r j = 1; linarith [show 0 ≤ r i from hτ.eigenvalues_nonneg i])
      hτ.eigenvalues_nonneg
  · rw [min_eq_right hj] at hb
    exact eigenline hτ.isHermitian ht i
      (by change r i = 1; linarith [show 0 ≤ r j from hτ.eigenvalues_nonneg j])
      hτ.eigenvalues_nonneg

omit [DecidableEq B] [Nonempty I] [Fintype I] in
private lemma remove_ray (hV : Vᴴ * V = 1) {b : B → ℂ} (hb : (∑ j, b j * star (b j)) = 1)
    {W : Matrix (A × C) I ℂ} (hw : ∀ a j c i, V (a, j, c) i = b j * W (a, c) i) :
    Wᴴ * W = 1 := by
  have h : Vᴴ * V = Wᴴ * W := by
    ext i k
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hw]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ ↦ ?_
    simp_rw [show ∀ j, star (b j * W (a, c) i) * (b j * W (a, c) k) =
        (b j * star (b j)) * (star (W (a, c) i) * W (a, c) k) by
      intro j; rw [star_mul]; ring]
    rw [← sum_mul, hb, one_mul]
  exact h.symm.trans hV

omit [DecidableEq B] [Nonempty I] [DecidableEq I] [Fintype A] in
/-- A spectator in a fixed unit vector leaves the first marginal unchanged. -/
theorem erasedRef_factor {b : B → ℂ} (hb : (∑ j, b j * star (b j)) = 1)
    {W : Matrix (A × C) I ℂ} (hw : ∀ a j c i, V (a, j, c) i = b j * W (a, c) i) :
    erasedRef V = erasedRef W := by
  ext ⟨a, i⟩ ⟨d, k⟩
  simp only [erasedRef, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, reshape,
    of_apply, Fintype.sum_prod_type, hw]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun c _ ↦ ?_
  simp_rw [show ∀ j, b j * W (a, c) i * star (b j * W (d, c) k) =
      (b j * star (b j)) * (W (a, c) i * star (W (d, c) k)) by
    intro j; rw [star_mul]; ring]
  rw [← sum_mul, hb, one_mul]

/-- Drop the perfectly decoupled qubit, retaining every reference entry on the first cut. -/
theorem factor (hV : Vᴴ * V = 1) (hB : Fintype.card B = 2)
    (hAC : Fintype.card (A × C) = 4) (hI : Fintype.card I = 3)
    (hτ : τ.PosSemidef) (ht : τ.trace = 1) (he : err (other V) hτ = 0) :
    ∃ W : Matrix (A × C) I ℂ, Wᴴ * W = 1 ∧ erasedRef V = erasedRef W := by
  obtain ⟨b, hb, hτb⟩ := second_pure hV hB hAC hI hτ ht he
  let X := reshape (other V)
  let F : Matrix (B × I) I ℂ := of fun x i ↦ if x.2 = i then b x.1 else 0
  have hF : F * Fᴴ = τ ⊗ₖ (1 : Matrix I I ℂ) := by
    ext ⟨j, i⟩ ⟨k, l⟩
    simp [F, Matrix.mul_apply, ite_mul, hτb, Matrix.one_apply, eq_comm, vecMulVec_apply,
      apply_ite (starRingEnd ℂ)]
  have hx : X * Xᴴ = F * Fᴴ := by
    have h := eq_of_zero (erasedRef_posSemidef (other V)).isHermitian
      (decoupled_posSemidef hτ).isHermitian he
    rw [erasedRef, decoupled, kronecker_smul] at h
    rw [hF]
    exact smul_right_injective _ (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)) h
  have hi : Fᴴ * F = 1 := by
    ext i k
    by_cases hk : i = k
    · subst k
      simpa [F, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_comm] using hb
    · simp [F, Matrix.mul_apply, Fintype.sum_prod_type, hk, Ne.symm hk]
  have hf : F * (Fᴴ * X) = X := by
    have h : F * Fᴴ * F = F := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    rw [← Matrix.mul_assoc]
    simpa only [Matrix.mul_one] using Clip.supported (X := X) (U := F * Fᴴ) (G := 1) (by
      rw [Matrix.mul_one, ← Matrix.mul_assoc, h])
      (by rw [hx, sub_self]; exact PosSemidef.zero)
  let W := (Fᴴ * X)ᵀ
  have hw (a j c i) : V (a, j, c) i = b j * W (a, c) i := by
    change X (j, i) (a, c) = _
    conv_lhs => rw [← hf]
    rw [Matrix.mul_apply]
    change _ = b j * ((Fᴴ * X) i (a, c))
    simp [F, ite_mul]
  exact ⟨W, remove_ray hV hb hw, erasedRef_factor hb hw⟩

end TDCSG.Physics.SurplusMemory.JointTail.Perfect
