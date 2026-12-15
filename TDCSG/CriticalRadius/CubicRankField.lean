/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.QuarticTracksRank
import TDCSG.CriticalRadius.LineDegree

/-!
# The real cubic field of a sextic rotation

Any irrational real field element generates the real part of the rotation field.
Three consecutive slope multiples characterize containment of a line over this field.
-/

@[expose] public noncomputable section

open Set Submodule Complex Polynomial
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.Sturmian.CubicRank

open QuarticTracks

/-- The real part of the rotation field, viewed inside the complex plane. -/
def realField (N : ℕ) : IntermediateField ℚ ℂ :=
  cyclotomicField N ⊓ (Complex.ofRealAm.restrictScalars ℚ).fieldRange

/-- The rational subspace contains a full line over the real part of the rotation field. -/
def Line (N : ℕ) (V : Submodule ℚ ℂ) : Prop :=
  ∃ v ∈ V, v ≠ 0 ∧ ∀ a : ℝ, (a : ℂ) ∈ cyclotomicField N → a • v ∈ V

variable {N : ℕ} {V : Submodule ℚ ℂ} {a : ℝ}

theorem Line.mono {U V : Submodule ℚ ℂ} (hUV : U ≤ V) (h : Line N U) : Line N V := by
  obtain ⟨v, hv, hv₀, hm⟩ := h
  exact ⟨v, hUV hv, hv₀, fun a ha ↦ hUV (hm a ha)⟩

/-- The real part of a sextic rotation field has rational degree three. -/
theorem finrank_realField (hN : 3 ≤ N) (hd : N.totient = 6) :
    Module.finrank ℚ (realField N) = 3 := by
  let F := realField N
  let K := cyclotomicField N
  let q := Letter.factor N .a
  let E := IntermediateField.adjoin F {q}
  have hF : F ≤ K := inf_le_left
  have hq : q ∈ K := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have hK : Module.finrank ℚ K = 6 := (finrank_cyclotomicField_of_ne_zero (by omega)).trans hd
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hK]; decide)
  have hE : E.restrictScalars ℚ = K := by
    rw [show E = IntermediateField.adjoin F {q} from rfl, IntermediateField.restrictScalars_adjoin]
    exact le_antisymm (IntermediateField.adjoin_le_iff.mpr
      (union_subset hF (singleton_subset_iff.mpr hq)))
      (IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.subset_adjoin _ _ (Or.inr (mem_singleton q))))
  have hline (z : ℂ) (hz : z ∈ F) : z ∈ span ℝ ({(1 : ℂ)} : Set ℂ) := by
    obtain ⟨t, rfl⟩ := hz.2
    exact mem_span_singleton.mpr ⟨t, by simp [Complex.real_smul]⟩
  have hdim := line_rank (U := F.toSubmodule) hN one_ne_zero hF hline
  change 2 * Module.finrank ℚ F ≤ N.totient at hdim
  have hq₀ : q ≠ 0 := Complex.exp_ne_zero _
  have htrace : ((2 * q.re : ℝ) : ℂ) = q + q⁻¹ := by
    rw [Complex.inv_eq_conj (Letter.norm_factor N .a), Complex.add_conj]
  let t : F := ⟨(2 * q.re : ℝ), ⟨htrace ▸ K.add_mem hq (K.inv_mem hq), 2 * q.re, rfl⟩⟩
  let P : F[X] := X ^ 2 + (C (-t) * X + C 1)
  have hP : P.Monic := monic_X_pow_add degree_linear_lt
  have hdeg : P.natDegree ≤ 2 := by
    simpa only [P, C_1, one_mul, add_assoc] using
      (natDegree_quadratic_le (a := (1 : F)) (b := -t) (c := 1))
  have hroot : aeval q P = 0 := by
    simp only [P, map_add, map_pow, aeval_X, aeval_C, map_mul, map_neg, map_one,
      IntermediateField.algebraMap_apply]
    change q ^ 2 + (-((2 * q.re : ℝ) : ℂ) * q + 1) = 0
    rw [htrace, neg_mul, add_mul, inv_mul_cancel₀ hq₀]
    ring
  have hE' : Module.finrank F E ≤ 2 := by
    rw [IntermediateField.adjoin.finrank (show IsIntegral F q from ⟨P, hP, hroot⟩)]
    exact (natDegree_le_of_dvd (minpoly.dvd F q hroot) hP.ne_zero).trans hdeg
  have hprod := Module.finrank_mul_finrank ℚ F E
  change Module.finrank ℚ F * Module.finrank F E = Module.finrank ℚ (E.restrictScalars ℚ) at hprod
  rw [hE, hK] at hprod
  change Module.finrank ℚ F = 3
  have hbound := Nat.mul_le_mul_left (Module.finrank ℚ F) hE'
  omega

private theorem adjoin_eq_realField (hN : 3 ≤ N) (hd : N.totient = 6)
    (ha : Irrational a) (haK : (a : ℂ) ∈ cyclotomicField N) :
    IntermediateField.adjoin ℚ ({(a : ℂ)} : Set ℂ) = realField N := by
  let A := IntermediateField.adjoin ℚ ({(a : ℂ)} : Set ℂ)
  let F := realField N
  have hAF : A ≤ F := IntermediateField.adjoin_simple_le_iff.mpr ⟨haK, a, rfl⟩
  have hF : Module.finrank ℚ F = 3 := finrank_realField hN hd
  let : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF]; decide)
  have hA : A ≠ ⊥ := by
    intro h
    have hm : (a : ℂ) ∈ A := IntermediateField.subset_adjoin _ _ (mem_singleton _)
    rw [h] at hm
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hm
    exact ha ⟨q, by simpa using congrArg Complex.re hq⟩
  have hdiv := IntermediateField.finrank_dvd_of_le_right hAF
  rw [hF] at hdiv
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional
    (isAlgebraic_of_mem_cyclotomicField haK).isIntegral
  have hdim : Module.finrank ℚ A ≠ 1 := by
    intro h
    apply hA
    exact (IntermediateField.eq_of_le_of_finrank_eq bot_le
      (IntermediateField.finrank_bot.trans h.symm)).symm
  have hbound := IntermediateField.finrank_le_of_le_right hAF
  apply IntermediateField.eq_of_le_of_finrank_eq hAF
  rw [hF]
  rw [hF] at hbound
  have hpos : 0 < Module.finrank ℚ A := Module.finrank_pos
  interval_cases Module.finrank ℚ A <;> norm_num at *

/-- The three powers of an irrational real element span the real rotation field. -/
theorem realField_eq_span (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a)
    (haK : (a : ℂ) ∈ cyclotomicField N) :
    (realField N).toSubmodule = span ℚ ({1, (a : ℂ), (a : ℂ) ^ 2} : Set ℂ) := by
  let A := IntermediateField.adjoin ℚ ({(a : ℂ)} : Set ℂ)
  have hA : A = realField N := adjoin_eq_realField hN hd ha haK
  let hI := (isAlgebraic_of_mem_cyclotomicField haK).isIntegral
  let b := IntermediateField.adjoin.powerBasis hI
  have hdim : b.dim = 3 := by
    rw [← b.finrank]
    change Module.finrank ℚ A = 3
    rw [hA, finrank_realField hN hd]
  have htop : span ℚ (range (A.val.toLinearMap ∘ b.basis)) = A.toSubmodule := by
    rw [Set.range_comp, ← map_span, b.basis.span_eq, Submodule.map_top]
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← hA, ← htop]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    change (A.val (b.basis i)) ∈ ({1, (a : ℂ), (a : ℂ) ^ 2} : Set ℂ)
    rw [b.basis_eq_pow, map_pow, IntermediateField.adjoin.powerBasis_gen]
    have hi : (i : ℕ) < 3 := hdim ▸ i.isLt
    interval_cases (i : ℕ) <;> simp_all
  · have mem (k : ℕ) (hk : k < 3) : (a : ℂ) ^ k ∈ range (A.val.toLinearMap ∘ b.basis) := by
      refine ⟨⟨k, hdim.symm ▸ hk⟩, ?_⟩
      change A.val (b.basis ⟨k, _⟩) = _
      rw [b.basis_eq_pow, map_pow, IntermediateField.adjoin.powerBasis_gen]
      rfl
    rintro (rfl | rfl | rfl)
    · simpa using mem 0 (by decide)
    · simpa using mem 1 (by decide)
    · exact mem 2 (by decide)

theorem hasTriple_iff_line (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a)
    (haK : (a : ℂ) ∈ cyclotomicField N) :
    HasTriple a V ↔ Line N V := by
  constructor
  · rintro ⟨x, hx, hx₀, hax, haax⟩
    refine ⟨x, hx, hx₀, fun t ht ↦ ?_⟩
    have ht' : (t : ℂ) ∈ (realField N).toSubmodule := ⟨ht, t, rfl⟩
    rw [realField_eq_span hN hd ha haK] at ht'
    change LinearMap.mulRight ℚ x (t : ℂ) ∈ V
    have hle : span ℚ ({1, (a : ℂ), (a : ℂ) ^ 2} : Set ℂ) ≤
        V.comap (LinearMap.mulRight ℚ x) := by
      apply span_le.mpr
      rintro _ (rfl | rfl | rfl)
      · simpa using hx
      · exact hax
      · change (a : ℂ) ^ 2 * x ∈ V
        simpa only [pow_two, Complex.real_smul, mul_assoc] using haax
    exact hle ht'
  · rintro ⟨x, hx, hx₀, hm⟩
    refine ⟨x, hx, hx₀, hm a haK, ?_⟩
    rw [smul_smul]
    exact hm _ (by rw [ofReal_mul]; exact mul_mem haK haK)

end TDCSG.CriticalRadius.Sturmian.CubicRank
