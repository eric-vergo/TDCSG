/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import TDCSG.CriticalRadius.DenseGenerators
public import TDCSG.CriticalRadius.StableShifts

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Dense triples in spaces of small frame shifts

A rational space with arbitrarily short nonparallel integral vectors either contains
a triple with independent coordinates together with `1`, or contains two independent
vectors and their multiples by the same real quadratic number. In a rotation field
of degree not divisible by four, conjugation excludes the second case.
-/

@[expose] public section

open Complex Polynomial Set TDCSG.Family
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius

/-- An integer relation with an irrational second coordinate has nonzero first coefficient
if the two coefficients do not both vanish. -/
private theorem left_coeff_ne_zero {a b : ℝ} (hb : Irrational b) {i j k : ℤ}
    (h : (i : ℝ) * a + (j : ℝ) * b = k) (hn : i ≠ 0 ∨ j ≠ 0) : i ≠ 0 := by
  intro hi
  have hj := hn.resolve_left (not_not_intro hi)
  have he : (j : ℝ) * b = k := by simpa [hi] using h
  exact Int.not_irrational k (he ▸ hb.intCast_mul hj)

/-- A sufficiently short integral displacement transverse to a fixed side has irrational
coordinate along the other side. -/
private theorem exists_irrational_transverse_coordinate {W : Submodule ℚ ℂ}
    (hsmall : ∀ ε > (0 : ℝ), ∃ v ∈ W, ∃ w ∈ W,
      IsIntegral ℤ v ∧ IsIntegral ℤ w ∧ ‖v‖ + ‖w‖ < ε ∧ determinant v w ≠ 0)
    {v w : ℂ} (hv : IsIntegral ℤ v) (hw : IsIntegral ℤ w) (hdet : determinant v w ≠ 0) :
    ∃ d ∈ W, ∃ a b : ℝ, Irrational b ∧ d = a • v + b • w := by
  let b (z : ℂ) := determinant v z / determinant v w
  obtain ⟨m, hm, hmint⟩ := (isIntegral_determinant hv hw).isAlgebraic.inv.exists_integral_multiple
  have hb : Continuous b := by unfold b determinant; fun_prop
  let V : Set ℂ := {z | |(m : ℝ) * b z| < 1}
  have hV : IsOpen V := isOpen_lt (continuous_const.mul hb).abs continuous_const
  have hVzero : (0 : ℂ) ∈ V := by simp [V, b, determinant]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 hVzero
  obtain ⟨x, hx, y, hy, hxi, hyi, hxy, hdetxy⟩ := hsmall ε hε
  have htrans : determinant v x ≠ 0 ∨ determinant v y ≠ 0 := by
    by_contra! h
    have hs : determinant x v = 0 := by
      unfold determinant at h ⊢
      linarith only [h.1]
    have he := eq_smul_add_smul_of_determinant_ne_zero (z := v) hdetxy
    simp only [h.2, hs, zero_div, zero_smul, add_zero] at he
    exact hdet (by simp [he, determinant])
  obtain ⟨d, hd, hdi, hdn, htrans⟩ : ∃ d ∈ W, IsIntegral ℤ d ∧ ‖d‖ < ε ∧
      determinant v d ≠ 0 := by
    rcases htrans with ht | ht
    · exact ⟨x, hx, hxi, lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg _)) hxy, ht⟩
    · exact ⟨y, hy, hyi, lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hxy, ht⟩
  refine ⟨d, hd, determinant d w / determinant v w, b d, ?_,
    eq_smul_add_smul_of_determinant_ne_zero hdet⟩
  have hmb : IsIntegral ℤ ((m : ℝ) * b d) := by
    convert hmint.mul (isIntegral_determinant hv hdi) using 1
    simp only [b, zsmul_eq_mul, div_eq_mul_inv]
    ring
  have hlt : |(m : ℝ) * b d| < 1 := hball (by simpa using hdn)
  have hne : (m : ℝ) * b d ≠ 0 := mul_ne_zero (by exact_mod_cast hm) (div_ne_zero htrans hdet)
  rintro ⟨q, hq⟩
  obtain ⟨j, hj⟩ := hmb.mem_range_ratCast_iff.1 ⟨(m : ℚ) * q, by simp [← hq]⟩
  rw [← hj, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hlt
  exact hne (by rw [← hj, Int.abs_lt_one_iff.mp hlt, Int.cast_zero])

private theorem real_quadratic_of_inverse_relation {τ : ℝ} (hτ : Irrational τ)
    {i j k : ℤ} (h : (i : ℝ) * τ + (j : ℝ) * τ⁻¹ = k) (hi : i ≠ 0) :
    (minpoly ℚ (τ : ℂ)).natDegree = 2 := by
  have hτ₀ : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (fun hz ↦ not_irrational_zero (hz ▸ hτ))
  let P : ℚ[X] := C (i : ℚ) * X ^ 2 + C (-(k : ℚ)) * X + C (j : ℚ)
  have hP : P ≠ 0 := by
    intro he
    have hz := congrArg (fun Q : ℚ[X] ↦ Q.coeff 2) he
    have hi' : (i : ℚ) = 0 := by
      simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_zero,
        coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0)] at hz
      simpa using hz
    exact hi (by exact_mod_cast hi')
  have hroot : aeval (τ : ℂ) P = 0 := by
    have he := congrArg Complex.ofReal h
    push_cast at he
    field_simp [hτ₀] at he
    simp only [P, map_add, map_mul, aeval_X, map_pow, map_neg, map_intCast, neg_mul]
    linear_combination he
  have hiτ : IsIntegral ℚ (τ : ℂ) := isAlgebraic_iff_isIntegral.mp ⟨P, hP, hroot⟩
  have hlo := (minpoly.two_le_natDegree_iff hiτ).2 (by
    rintro ⟨q, hq⟩
    exact hτ ⟨q, by simpa using congrArg Complex.re hq⟩)
  have hhi := (natDegree_le_of_dvd (minpoly.dvd ℚ (τ : ℂ) hroot) hP).trans
    (natDegree_quadratic_le (a := (i : ℚ)) (b := -(k : ℚ)) (c := (j : ℚ)))
  exact le_antisymm (by simpa [P] using hhi) hlo

/-- A rational subspace of an intermediate field of `ℂ / ℚ` with arbitrarily small
nonparallel algebraic integers has a dense triple, unless the field contains an
irrational real of degree two. -/
theorem exists_dense_triple_or_real_quadratic {W : Submodule ℚ ℂ}
    {K : IntermediateField ℚ ℂ} (hWK : W ≤ K.toSubalgebra.toSubmodule)
    (hsmall : ∀ ε > (0 : ℝ), ∃ v ∈ W, ∃ w ∈ W,
      IsIntegral ℤ v ∧ IsIntegral ℤ w ∧ ‖v‖ + ‖w‖ < ε ∧ determinant v w ≠ 0) :
    (∃ v ∈ W, ∃ w ∈ W, ∃ d ∈ W, determinant v w ≠ 0 ∧
      ∃ a b : ℝ, d = a • v + b • w ∧
        ∀ i j k : ℤ, (i : ℝ) * a + (j : ℝ) * b = k → i = 0 ∧ j = 0) ∨
    ∃ τ : ℝ, (τ : ℂ) ∈ K ∧ (minpoly ℚ (τ : ℂ)).natDegree = 2 := by
  classical
  by_cases h : ∃ v ∈ W, ∃ w ∈ W, ∃ d ∈ W, determinant v w ≠ 0 ∧
      ∃ a b : ℝ, d = a • v + b • w ∧
        ∀ i j k : ℤ, (i : ℝ) * a + (j : ℝ) * b = k → i = 0 ∧ j = 0
  · exact Or.inl h
  right
  have hrel {v w d : ℂ} (hv : v ∈ W) (hw : w ∈ W) (hd : d ∈ W)
      (hdet : determinant v w ≠ 0) {a b : ℝ} (hdw : d = a • v + b • w) :
      ∃ i j k : ℤ, (i : ℝ) * a + (j : ℝ) * b = k ∧ (i ≠ 0 ∨ j ≠ 0) := by
    by_contra! hc
    exact h ⟨v, hv, w, hw, d, hd, hdet, a, b, hdw, hc⟩
  -- With an irrational transverse coordinate, clearing a coordinate relation
  -- puts an irrational multiple of an integral transverse vector in the space.
  have hpair {v w : ℂ} (hv : v ∈ W) (hw : w ∈ W)
      (hvi : IsIntegral ℤ v) (hwi : IsIntegral ℤ w) (hdet : determinant v w ≠ 0) :
      ∃ u ∈ W, IsIntegral ℤ u ∧ determinant v u ≠ 0 ∧
        ∃ τ : ℝ, Irrational τ ∧ τ • u ∈ W := by
    obtain ⟨d, hd, a, b, hb, hcoord⟩ :=
      exists_irrational_transverse_coordinate hsmall hvi hwi hdet
    obtain ⟨i, j, k, hij, hnonzero⟩ := hrel hv hw hd hdet hcoord
    have hi := left_coeff_ne_zero hb hij hnonzero
    let u : ℂ := i • w - j • v
    have hu : u ∈ W := W.sub_mem (W.toAddSubgroup.zsmul_mem hw i) (W.toAddSubgroup.zsmul_mem hv j)
    refine ⟨u, hu, ?_, ?_, b, hb, ?_⟩
    · simpa only [u, zsmul_eq_mul] using
        ((isIntegral_intCast (R := ℤ) i).mul hwi).sub ((isIntegral_intCast (R := ℤ) j).mul hvi)
    · have he : determinant v u = (i : ℝ) * determinant v w := by
        simp only [u, determinant, sub_re, sub_im, zsmul_eq_mul, mul_re, mul_im,
          intCast_re, intCast_im, zero_mul, sub_zero]
        ring
      rw [he]
      exact mul_ne_zero (by exact_mod_cast hi) hdet
    · have he : b • u = i • d - k • v := by
        have hcast := congrArg Complex.ofReal hij
        push_cast at hcast
        simp only [u, hcoord, real_smul, zsmul_eq_mul]
        linear_combination -v * hcast
      rw [he]
      exact W.sub_mem (W.toAddSubgroup.zsmul_mem hd i) (W.toAddSubgroup.zsmul_mem hv k)
  obtain ⟨v, hv, w, hw, hvi, hwi, -, hvw⟩ := hsmall 1 zero_lt_one
  obtain ⟨u, hu, hui, hvu, τ, hτ, hτu⟩ := hpair hv hw hvi hwi hvw
  have huv : determinant u v ≠ 0 := by
    intro he
    apply hvu
    unfold determinant at he ⊢
    linarith only [he]
  obtain ⟨x, hx, -, hux, b, hb, hbx⟩ := hpair hu hv hui hvi huv
  obtain ⟨i, j, k, hij, hnonzero⟩ := hrel hu hx (W.add_mem hτu hbx) hux rfl
  have hi := left_coeff_ne_zero hb hij hnonzero
  have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hτx : τ • x ∈ W := by
    have he : τ = ((k : ℚ) / i : ℚ) - (((j : ℚ) / i : ℚ) : ℝ) * b := by
      push_cast
      field_simp
      linarith only [hij]
    rw [he, sub_smul, mul_smul, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul]
    exact W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ hbx)
  have hτ₀ : τ ≠ 0 := fun he ↦ not_irrational_zero (he ▸ hτ)
  have huτx : determinant u (τ • x) ≠ 0 := by
    have he : determinant u (τ • x) = τ * determinant u x := by
      simp only [determinant, smul_re, smul_im]
      ring
    rw [he]
    exact mul_ne_zero hτ₀ hux
  have hcoord : τ • u + x = τ • u + τ⁻¹ • (τ • x) := by
    rw [smul_smul, inv_mul_cancel₀ hτ₀, one_smul]
  obtain ⟨a, b, c, hab, hab'⟩ := hrel hu hτx (W.add_mem hτu hx) huτx hcoord
  have hu₀ : u ≠ 0 := by
    rintro rfl
    simp [determinant] at hux
  refine ⟨τ, ?_, real_quadratic_of_inverse_relation hτ hab
    (left_coeff_ne_zero hτ.inv hab hab')⟩
  have he : (τ : ℂ) = (τ • u) / u := by rw [real_smul, mul_div_cancel_right₀ _ hu₀]
  rw [he]
  exact K.div_mem (hWK hτu) (hWK hu)

private theorem four_dvd_finrank_of_real_quadratic {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] (hconj : ∀ z ∈ K, conj z ∈ K)
    (hnonreal : ∃ z ∈ K, conj z ≠ z) {τ : ℝ} (hτ : (τ : ℂ) ∈ K)
    (hdeg : (minpoly ℚ (τ : ℂ)).natDegree = 2) : 4 ∣ Module.finrank ℚ K := by
  let f : K ≃ₐ[ℚ] K :=
    { toFun x := ⟨conj (x : ℂ), hconj x x.2⟩
      invFun x := ⟨conj (x : ℂ), hconj x x.2⟩
      left_inv x := Subtype.ext (conj_conj (x : ℂ))
      right_inv x := Subtype.ext (conj_conj (x : ℂ))
      map_mul' x y := Subtype.ext (map_mul Complex.conjAe (x : ℂ) (y : ℂ))
      map_add' x y := Subtype.ext (map_add Complex.conjAe (x : ℂ) (y : ℂ))
      commutes' q := Subtype.ext (by change conj (q : ℂ) = (q : ℂ); simp) }
  have hf₂ : f ^ 2 = 1 := by
    ext x
    change conj (conj (x : ℂ)) = (x : ℂ)
    exact conj_conj (x : ℂ)
  have hf₁ : f ≠ 1 := by
    obtain ⟨z, hz, hzc⟩ := hnonreal
    intro he
    exact hzc (congrArg (fun g : K ≃ₐ[ℚ] K ↦ (g ⟨z, hz⟩ : ℂ)) he)
  let F := IntermediateField.fixedField (Subgroup.zpowers f)
  have hdim : Module.finrank F K = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    exact orderOf_eq_prime hf₂ hf₁
  let t : K := ⟨τ, hτ⟩
  have ht : t ∈ F := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    refine smul_eq_self_of_mem_zpowers hg ?_
    apply Subtype.ext
    change conj (τ : ℂ) = (τ : ℂ)
    exact conj_ofReal τ
  let u : F := ⟨t, ht⟩
  let ψ : F →ₐ[ℚ] ℂ := K.val.comp F.val
  have hdeg' : (minpoly ℚ u).natDegree = 2 := by
    have he := minpoly.algHom_eq ψ ψ.injective u
    exact he ▸ hdeg
  have hdvd := minpoly.degree_dvd (IsIntegral.of_finite ℚ u)
  rw [hdeg'] at hdvd
  rw [← Module.finrank_mul_finrank ℚ F K, hdim]
  exact mul_dvd_mul hdvd (dvd_refl 2)

private theorem four_dvd_totient_of_real_quadratic {n : ℕ} (hn : 3 ≤ n) {τ : ℝ}
    (hτ : (τ : ℂ) ∈ cyclotomicField n) (hdeg : (minpoly ℚ (τ : ℂ)).natDegree = 2) :
    4 ∣ n.totient := by
  have hn₀ : n ≠ 0 := by omega
  rw [← finrank_cyclotomicField_of_ne_zero hn₀]
  have hq : IsIntegral ℚ (Letter.factor n .a) := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn₀)
    rw [(isPrimitiveRoot_factor hn₀).pow_eq_one]
    exact isIntegral_one
  let : FiniteDimensional ℚ (cyclotomicField n) := IntermediateField.adjoin.finiteDimensional hq
  refine four_dvd_finrank_of_real_quadratic (fun _ hz ↦ conj_mem_cyclotomicField hz) ?_ hτ hdeg
  let q := Letter.factor n .a
  refine ⟨q, IntermediateField.subset_adjoin _ _ (mem_singleton q), ?_⟩
  intro he
  have hp : q ^ 2 = 1 := calc
    q ^ 2 = conj q * q := by rw [he, sq]
    _ = 1 := by
      rw [← inv_eq_conj (Letter.norm_factor n .a)]
      exact inv_mul_cancel₀ ((isPrimitiveRoot_factor hn₀).ne_zero hn₀)
  have := Nat.le_of_dvd (by decide : 0 < 2) ((isPrimitiveRoot_factor hn₀).dvd_of_pow_eq_one 2 hp)
  omega

/-- If the cyclotomic degree is not divisible by four, a seed with arbitrarily short
independent frame shifts has a dense triple in its stable shift space, generating a
subgroup with a proper integer height. -/
theorem exists_dense_triple_of_hasSmallFrameBasis {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : 3 ≤ n) (hφ : ¬ 4 ∣ n.totient) (hb : HasSmallFrameBasis n r p) :
    ∃ v ∈ stableShiftSpace n r p, ∃ w ∈ stableShiftSpace n r p,
      ∃ d ∈ stableShiftSpace n r p, ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
        Dense (AddSubgroup.closure ({v, w, d} : Set ℂ) : Set ℂ) ∧
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        v ∈ H ∧ w ∈ H ∧ d ∈ H := by
  have hn₀ : n ≠ 0 := by omega
  obtain ⟨δ, hδ, hstable⟩ := exists_mem_stableShiftSpace_of_small hn₀ r p
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ stableShiftSpace n r p,
      ∃ w ∈ stableShiftSpace n r p,
        IsIntegral ℤ v ∧ IsIntegral ℤ w ∧ ‖v‖ + ‖w‖ < ε ∧ determinant v w ≠ 0 := by
    obtain ⟨v, w, hv, hw, hnorm, hdet⟩ := hb (min δ ε) (lt_min hδ hε)
    have hnormδ := hnorm.trans_le (min_le_left _ _)
    exact ⟨v, hstable hv ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt hnormδ),
      w, hstable hw ((le_add_of_nonneg_left (norm_nonneg _)).trans_lt hnormδ),
      hv.isIntegral hn₀, hw.isIntegral hn₀, hnorm.trans_le (min_le_right _ _), hdet⟩
  rcases exists_dense_triple_or_real_quadratic (stableShiftSpace_le_cyclotomicField hn₀) hsmall with
    ⟨v, hv, w, hw, d, hd, hdet, a, b, hcoord, hind⟩ | ⟨τ, hτ, hdeg⟩
  · let H := AddSubgroup.closure ({v, w, d} : Set ℂ)
    have hvH : v ∈ H := AddSubgroup.subset_closure (by simp)
    have hwH : w ∈ H := AddSubgroup.subset_closure (by simp)
    have hdH : d ∈ H := AddSubgroup.subset_closure (by simp)
    obtain ⟨J, k, hk, hvJ, hwJ, hdJ⟩ :=
      exists_addSubgroup_with_proper_height hdet
        (nat_smul_ne_of_independent_coordinates hdet hcoord hind)
    have hle : H ≤ J := (J.closure_le).mpr (by
      simp only [insert_subset_iff, singleton_subset_iff, SetLike.mem_coe]
      exact ⟨hvJ, hwJ, hdJ⟩)
    let h := k.comp (AddSubgroup.inclusion hle)
    refine ⟨v, hv, w, hw, d, hd, H, h,
      dense_of_mem_of_independent_coordinates hdet hvH hwH hdH hcoord hind,
      fun B R ↦ (hk B R).preimage (AddSubgroup.inclusion_injective hle).injOn, hvH, hwH, hdH⟩
  · exact (hφ (four_dvd_totient_of_real_quadratic hn hτ hdeg)).elim

end TDCSG.CriticalRadius
