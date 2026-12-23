/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Physics.MemoryTailErasure
import Mathlib.Tactic

open Finset Matrix
open TDCSG.Physics.SurplusMemory TDCSG.Physics.SurplusMemory.MemoryTail
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

noncomputable section

#print axioms rank_bound
#print axioms spectralTail_le_traceNorm
#print axioms two_mul_spectralTail_le_traceNorm
#print axioms exists_rank_bound_eq
#print axioms erasedBlock_rank_bound
#print axioms erasedBlock_two_mul_spectralTail
#print axioms erasedRef_two_mul_spectralTail
#print axioms decoupled_posSemidef
#print axioms spectralTail_diagonal_const
#print axioms traceNorm_sub_diagonal_const

private abbrev Q := Fin 2

private def rotation : Matrix Q Q ℂ :=
  !![(3 : ℂ) / 5, -4 / 5; 4 / 5, 3 / 5]

private def rotationU : unitaryGroup Q ℂ := ⟨rotation, by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [rotation, Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Matrix.one_apply]⟩

private def joint : unitaryGroup (Q × Q) ℂ :=
  ⟨rotation ⊗ₖ (1 : Matrix Q Q ℂ), by
    have h (u : unitaryGroup Q ℂ) : ((u : Matrix Q Q ℂ) ⊗ₖ (1 : Matrix Q Q ℂ))ᴴ =
        (star u : Matrix Q Q ℂ) ⊗ₖ (1 : Matrix Q Q ℂ) := by
      simp [Matrix.conjTranspose_kronecker, Matrix.star_eq_conjTranspose]
    change (star (rotation ⊗ₖ (1 : Matrix Q Q ℂ)) *
      (rotation ⊗ₖ (1 : Matrix Q Q ℂ)) = 1) ∧
      ((rotation ⊗ₖ (1 : Matrix Q Q ℂ)) *
        star (rotation ⊗ₖ (1 : Matrix Q Q ℂ)) = 1)
    change (star ((rotationU : Matrix Q Q ℂ) ⊗ₖ (1 : Matrix Q Q ℂ)) *
      ((rotationU : Matrix Q Q ℂ) ⊗ₖ (1 : Matrix Q Q ℂ)) = 1) ∧
      (((rotationU : Matrix Q Q ℂ) ⊗ₖ (1 : Matrix Q Q ℂ)) *
        star ((rotationU : Matrix Q Q ℂ) ⊗ₖ (1 : Matrix Q Q ℂ)) = 1)
    have hm : (rotationU : Matrix Q Q ℂ) * star (rotationU : Matrix Q Q ℂ) = 1 :=
      Unitary.coe_mul_star_self rotationU
    simp only [Matrix.star_eq_conjTranspose ((rotationU : Matrix Q Q ℂ) ⊗ₖ (1 : Matrix Q Q ℂ)),
      h, ← mul_kronecker_mul, Unitary.coe_star_mul_self, hm,
      one_mul, one_kronecker_one, and_self]⟩

private def σ : Matrix Q Q ℂ :=
  rotation * diagonal ![(3 : ℂ) / 4, 1 / 4] * rotationᴴ

private theorem σ_psd : σ.PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply posSemidef_diagonal_iff.mpr
  intro i
  fin_cases i <;>
    norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem σ_offdiag : σ 0 1 = (6 : ℂ) / 25 := by
  rw [σ, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  apply Complex.ext <;>
    norm_num [σ, rotation, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem σ_trace : σ.trace = 1 := by
  change (((rotationU : Matrix Q Q ℂ) * diagonal ![(3 : ℂ) / 4, 1 / 4]) *
    (star rotationU : Matrix Q Q ℂ)).trace = 1
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal, Fin.sum_univ_two]
  norm_num

private abbrev target : Matrix (Q × Q) (Q × Q) ℂ := decoupled σ

private theorem target_psd : target.PosSemidef := decoupled_posSemidef σ_psd

private def targetValues (i : Q × Q) : ℝ := if i.1 = 0 then 3 / 8 else 1 / 8
private def sortedValues : Fin 4 → ℝ := ![3 / 8, 3 / 8, 1 / 8, 1 / 8]

private theorem rotated_decoupled (v : Q → ℂ) :
    (decoupled (rotation * diagonal v * rotationᴴ) : Matrix (Q × Q) (Q × Q) ℂ) =
      (joint : Matrix (Q × Q) (Q × Q) ℂ) * diagonal (fun i ↦ v i.1 * (2 : ℂ)⁻¹) *
        (star joint : Matrix (Q × Q) (Q × Q) ℂ) := by
  have h : diagonal v ⊗ₖ ((2 : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)) =
      diagonal (fun i ↦ v i.1 * (2 : ℂ)⁻¹) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_kronecker_diagonal]
    simp [smul_eq_mul]
  unfold decoupled
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [← h]
  have hstar : (star joint : Matrix (Q × Q) (Q × Q) ℂ) =
      rotationᴴ ⊗ₖ (1 : Matrix Q Q ℂ) := by
    change star (rotation ⊗ₖ (1 : Matrix Q Q ℂ)) = _
    rw [Matrix.star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
  have hval : (joint : Matrix (Q × Q) (Q × Q) ℂ) = rotation ⊗ₖ (1 : Matrix Q Q ℂ) := rfl
  rw [hstar, hval, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]

private theorem target_conj :
    target = (joint : Matrix (Q × Q) (Q × Q) ℂ) *
      diagonal (fun i ↦ (targetValues i : ℂ)) * (star joint : Matrix (Q × Q) (Q × Q) ℂ) := by
  change (decoupled (rotation * diagonal ![(3 : ℂ) / 4, 1 / 4] * rotationᴴ) :
    Matrix (Q × Q) (Q × Q) ℂ) = _
  rw [rotated_decoupled]
  have hd : (fun i : Q × Q ↦ ![(3 : ℂ) / 4, 1 / 4] i.1 * (2 : ℂ)⁻¹) =
      (fun i ↦ (targetValues i : ℂ)) := by
    funext i
    rcases i with ⟨i, j⟩
    fin_cases i <;> norm_num [targetValues]
  rw [hd]

private theorem target_tail : spectralTail target_psd.isHermitian 2 = 1 / 4 := by
  have hc : (Fintype.card (Q × Q)) = 4 := by simp
  let a : Fin (Fintype.card (Q × Q)) → ℝ :=
    sortedValues ∘ (Fin.castOrderIso hc)
  have ha : Antitone a := by
    apply Antitone.comp_monotone _ (Fin.castOrderIso hc).monotone
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [sortedValues] at *
  let e : Q × Q ≃ Fin (Fintype.card (Q × Q)) :=
    finProdFinEquiv.trans (Fin.castOrderIso hc.symm).toEquiv
  have he (i : Q × Q) : a (e i) = targetValues i := by
    rcases i with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  have hchar : target.charpoly = (diagonal (fun i ↦ (a i : ℂ))).charpoly := by
    rw [target_conj, charpoly_unitary_conjugate, ← charpoly_reindex e]
    congr 1
    rw [reindex_apply, submatrix_diagonal_equiv]
    congr 1
    funext j
    simpa only [e.apply_symm_apply, Function.comp_apply] using
      congrArg Complex.ofReal (he (e.symm j)).symm
  rw [spectralTail, eigenvalues₀_of_charpoly_diagonal _ _ ha hchar, sum_filter]
  change ∑ i, (if 2 ≤ i.val then sortedValues (Fin.castOrderIso hc i) else 0) = 1 / 4
  calc
    _ = ∑ i : Fin 4, (if 2 ≤ i.val then sortedValues i else 0) :=
      Fintype.sum_equiv (Fin.castOrderIso hc).toEquiv _ _ (fun _ ↦ rfl)
    _ = _ := by norm_num [sortedValues, Fin.sum_univ_succ]

private def encoder : Matrix (Q × Q) Q ℂ :=
  of fun p i ↦ rotation p.1 0 * (1 : Matrix Q Q ℂ) p.2 i

private theorem encoder_isometry : encoderᴴ * encoder = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [encoder, rotation, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Matrix.one_apply]

private theorem encoder_erased :
    erasedRef encoder =
      decoupled (rotation * diagonal ![(1 : ℂ), 0] * rotationᴴ) := by
  classical
  have hrot (e f : Q) :
      (rotation * diagonal ![(1 : ℂ), 0] * rotationᴴ) e f =
        rotation e 0 * conj (rotation f 0) := by
    rw [Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Fin.sum_univ_two, conjTranspose_apply]
  have hgram (e f i j : Q) :
      (reshape encoder * (reshape encoder)ᴴ) (e, i) (f, j) =
        (rotation e 0 * conj (rotation f 0)) * (1 : Matrix Q Q ℂ) i j := by
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, reshape, encoder, of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rw [sum_eq_single i]
      · simp
      · intro s _ hs
        simp [hs]
      · simp
    · rw [ite_eq_right hij, mul_zero]
      apply sum_eq_zero
      intro s _
      by_cases hsi : s = i
      · subst s
        simp [hij]
      · simp [hsi]
  ext ⟨e, i⟩ ⟨f, j⟩
  simp only [erasedRef, decoupled, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    hrot, hgram]
  ring

private def diffValues (i : Q × Q) : ℝ := if i.1 = 0 then 1 / 8 else -1 / 8

private theorem physical_norm_exact :
    traceNorm ((erasedRef_posSemidef encoder).isHermitian.sub target_psd.isHermitian) = 1 / 2 := by
  have he : erasedRef encoder =
      (joint : Matrix (Q × Q) (Q × Q) ℂ) *
        diagonal (fun i ↦ ![(1 : ℂ), 0] i.1 * (2 : ℂ)⁻¹) *
        (star joint : Matrix (Q × Q) (Q × Q) ℂ) := by
    rw [encoder_erased, rotated_decoupled]
  have hd : (fun i : Q × Q ↦ ![(1 : ℂ), 0] i.1 * (2 : ℂ)⁻¹ - (targetValues i : ℂ)) =
      (fun i ↦ (diffValues i : ℂ)) := by
    funext i
    rcases i with ⟨i, j⟩
    fin_cases i <;> norm_num [targetValues, diffValues]
  have hc : (erasedRef encoder - target).charpoly =
      (diagonal (fun i ↦ (diffValues i : ℂ))).charpoly := by
    rw [he, target_conj, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, hd,
      charpoly_unitary_conjugate]
  rw [traceNorm_of_charpoly_diagonal ((erasedRef_posSemidef encoder).isHermitian.sub
    target_psd.isHermitian) diffValues hc, Fintype.sum_prod_type]
  norm_num [diffValues, Fin.sum_univ_two]

#print axioms target_tail
#print axioms physical_norm_exact

/-- A physical isometry attaining the lower bound for a nonuniform target with coherence. -/
example : σ 0 1 = (6 : ℂ) / 25 ∧
    (∀ A : Matrix (Q × Q) Q ℂ, Aᴴ * A = 1 →
      1 / 2 ≤ traceNorm ((erasedRef_posSemidef A).isHermitian.sub target_psd.isHermitian)) ∧
    encoderᴴ * encoder = 1 ∧
    traceNorm ((erasedRef_posSemidef encoder).isHermitian.sub target_psd.isHermitian) = 1 / 2 := by
  refine ⟨σ_offdiag, ?_, encoder_isometry, physical_norm_exact⟩
  intro A hA
  have ht : target.trace = 1 := (trace_decoupled σ).trans σ_trace
  have h := erasedRef_two_mul_spectralTail A hA target_psd ht
  norm_num [target_tail] at h
  exact h

-- The bare tail is sharp if the target mass is one and the comparison mass is 3/4.
example :
    ∃ (D : Matrix (Q × Q) (Q × Q) ℂ) (hD : D.PosSemidef), D.rank ≤ 2 ∧ D.trace.re = 3 / 4 ∧
      traceNorm (hD.isHermitian.sub target_psd.isHermitian) = 1 / 4 := by
  have ht : target.trace = 1 := (trace_decoupled σ).trans σ_trace
  obtain ⟨D, hD, hr, hm, hn⟩ := exists_rank_bound_eq target_psd
    (s := 2) (by decide) (m := 3 / 4) (by norm_num)
  refine ⟨D, hD, hr, hm, ?_⟩
  rw [hn, ht, target_tail]
  norm_num
