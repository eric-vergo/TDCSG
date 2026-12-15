/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ReadingNormDigits
import Mathlib.NumberTheory.NumberField.House

/-!
# Norm separation of real half-weight readings

For unequal readings in a common degree `d` field, the gap is at least `1 / H ^ d`, where `H`
is the least common multiple of the two period denominators. This compares the readings
of arbitrary Dirichlet characters.
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half.ReadingNorm

open DigitNorm IntermediateField ThermalCover
open scoped NNReal

variable {N M H : ℕ} [NeZero N] [NeZero M] {K : IntermediateField ℚ ℂ}

private theorem period_pos (n : ℕ) [NeZero n] : 0 < 2 ^ n - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (NeZero.ne n))

private theorem scaled_difference
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : ∀ x : ZMod N, ((χ x).re : ℂ) ∈ K) (hψ : ∀ x : ZMod M, ((ψ x).re : ℂ) ∈ K)
    (hn : 2 ^ N - 1 ∣ H) (hm : 2 ^ M - 1 ∣ H) :
    ∃ z : K, (z : ℂ) = (H : ℂ) *
      ↑((kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re) ∧
      IsIntegral ℤ z ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ H := by
  obtain ⟨u, hu, hui, hub⟩ := period_numerator χ hχ
  obtain ⟨v, hv, hvi, hvb⟩ := period_numerator ψ hψ
  obtain ⟨k, hk⟩ := hn
  obtain ⟨l, hl⟩ := hm
  have hku : (k : ℂ) * ((2 ^ N - 1 : ℕ) : ℂ) = H := by
    exact_mod_cast (mul_comm _ _).trans hk.symm
  have hlv : (l : ℂ) * ((2 ^ M - 1 : ℕ) : ℂ) = H := by
    exact_mod_cast (mul_comm _ _).trans hl.symm
  refine ⟨(k : K) * u - (l : K) * v, ?_, ?_, ?_⟩
  · change K.val ((k : K) * u - (l : K) * v) = _
    rw [map_sub, map_mul, map_mul, map_natCast, map_natCast]
    change (k : ℂ) * (u : ℂ) - (l : ℂ) * (v : ℂ) = _
    rw [hu, hv, ← mul_assoc, ← mul_assoc, hku, hlv, Complex.ofReal_sub, mul_sub]
  · exact ((isIntegral_natCast k).mul hui).sub ((isIntegral_natCast l).mul hvi)
  · intro σ
    obtain ⟨hui, hul, huu⟩ := hub σ
    obtain ⟨hvi, hvl, hvu⟩ := hvb σ
    have hu' : σ u = ((σ u).re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hui)
    have hv' : σ v = ((σ v).re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hvi)
    rw [map_sub, map_mul, map_mul, map_natCast, map_natCast, hu', hv',
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ukh : (k : ℝ) * (↑(2 ^ N - 1 : ℕ) : ℝ) = H := by
      exact_mod_cast (mul_comm _ _).trans hk.symm
    have vlh : (l : ℝ) * (↑(2 ^ M - 1 : ℕ) : ℝ) = H := by
      exact_mod_cast (mul_comm _ _).trans hl.symm
    simpa only [sub_zero] using abs_sub_le_of_le_of_le
      (mul_nonneg (Nat.cast_nonneg k) hul)
      (ukh ▸ mul_le_mul_of_nonneg_left huu (Nat.cast_nonneg k))
      (mul_nonneg (Nat.cast_nonneg l) hvl)
      (vlh ▸ mul_le_mul_of_nonneg_left hvu (Nat.cast_nonneg l))

private theorem separation_of_norm {F : Type*} [Field F] [NumberField F] (ι : F →ₐ[ℚ] ℂ)
    {z : F} {r : ℝ} (hz : IsIntegral ℤ z) (hH : 0 < H) (hr : r ≠ 0)
    (hv : ι z = (H : ℂ) * (r : ℂ)) (hb : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ H) :
    1 / (H : ℝ) ^ Module.finrank ℚ F ≤ |r| := by
  have hH' : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hzn : z ≠ 0 := by
    intro he
    have h0 : (H : ℂ) * (r : ℂ) = 0 := by simpa only [he, map_zero] using hv.symm
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hH.ne') (Complex.ofReal_ne_zero.mpr hr)) h0
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hz)
  have hmn : m ≠ 0 := by
    intro h
    have he : Algebra.norm ℚ z = 0 := by simpa [h] using hm.symm
    exact (Algebra.norm_ne_zero_iff.mpr hzn) he
  have hnorm : 1 ≤ ‖Algebra.norm ℚ z‖ := by
    rw [← hm, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs]
    exact_mod_cast (Int.add_one_le_of_lt (abs_pos.mpr hmn) : 1 ≤ |m|)
  have house_le : NumberField.house z ≤ H := by
    rw [NumberField.house_eq_sup']
    rw [← NNReal.coe_natCast, NNReal.coe_le_coe]
    refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact hb σ.toRatAlgHom
  have hdegree : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hb' := NumberField.norm_norm_le_norm_mul_house_pow z ι.toRingHom
  rw [show ι.toRingHom z = (H : ℂ) * (r : ℂ) from hv, norm_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs] at hb'
  apply (div_le_iff₀ (pow_pos hH' _)).mpr
  calc
    1 ≤ ‖Algebra.norm ℚ z‖ := hnorm
    _ ≤ (H : ℝ) * |r| * NumberField.house z ^ (Module.finrank ℚ F - 1) := hb'
    _ ≤ (H : ℝ) * |r| * (H : ℝ) ^ (Module.finrank ℚ F - 1) := by
      have := NumberField.house_nonneg z
      gcongr
    _ = |r| * (H : ℝ) ^ Module.finrank ℚ F := by
      conv_rhs => rw [← Nat.sub_add_cancel hdegree, pow_succ]
      ring

/-- A positive common multiple of the two period denominators gives a separation bound with
exponent the degree of any common field containing the real digits. -/
theorem gap_of_dvd [FiniteDimensional ℚ K]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : ∀ x : ZMod N, ((χ x).re : ℂ) ∈ K) (hψ : ∀ x : ZMod M, ((ψ x).re : ℂ) ∈ K)
    (hH : 0 < H) (hn : 2 ^ N - 1 ∣ H) (hm : 2 ^ M - 1 ∣ H)
    (hne : (kernel χ (1 / 2)).re ≠ (kernel ψ (1 / 2)).re) :
    1 / (H : ℝ) ^ Module.finrank ℚ K ≤ |(kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re| := by
  let : NumberField K := ⟨⟩
  obtain ⟨z, hv, hz, hb⟩ := scaled_difference χ ψ hχ hψ hn hm
  exact separation_of_norm K.val hz hH (sub_ne_zero.mpr hne) hv hb

/-- Separation at the least common period denominator in any field containing both real rows. -/
theorem reading_gap [FiniteDimensional ℚ K]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hχ : ∀ x : ZMod N, ((χ x).re : ℂ) ∈ K) (hψ : ∀ x : ZMod M, ((ψ x).re : ℂ) ∈ K)
    (hne : (kernel χ (1 / 2)).re ≠ (kernel ψ (1 / 2)).re) :
    1 / (Nat.lcm (2 ^ N - 1) (2 ^ M - 1) : ℝ) ^ Module.finrank ℚ K ≤
      |(kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re| :=
  gap_of_dvd χ ψ hχ hψ (Nat.lcm_pos (period_pos N) (period_pos M))
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) hne

private theorem real_digit_integral {z : ℂ} (hz : Digit z) : IsIntegral ℚ (z.re : ℂ) := by
  have h : IsIntegral ℚ ((2 : ℂ) * (z.re : ℂ)) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (isIntegral_double_re hz).tower_top (A := ℚ)
  have h₂ : IsIntegral ℚ ((2 : ℂ)⁻¹) := by
    have hq : IsIntegral ℚ (algebraMap ℚ ℂ ((2 : ℚ)⁻¹)) := isIntegral_algebraMap
    simpa only [map_inv₀, map_ofNat] using hq
  simpa only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul] using
    h₂.mul h

/-- The real values in two character rows lie in a common number field. -/
theorem exists_digit_field (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      (∀ x : ZMod N, ((χ x).re : ℂ) ∈ K) ∧ (∀ x : ZMod M, ((ψ x).re : ℂ) ∈ K) := by
  let s : Set ℂ := Set.range (fun x : ZMod N ↦ ((χ x).re : ℂ)) ∪
    Set.range (fun x : ZMod M ↦ ((ψ x).re : ℂ))
  let : Finite s := (Set.Finite.union (Set.finite_range _) (Set.finite_range _)).to_subtype
  refine ⟨adjoin ℚ s, finiteDimensional_adjoin ?_, ?_, ?_⟩
  · rintro z (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact real_digit_integral (Digit.mulChar χ x)
    · exact real_digit_integral (Digit.mulChar ψ y)
  · intro x
    exact subset_adjoin ℚ s (Or.inl ⟨x, rfl⟩)
  · intro x
    exact subset_adjoin ℚ s (Or.inr ⟨x, rfl⟩)

/-- The degree of the difference itself gives a separation bound for any two unequal real
half-weight readings. -/
theorem reading_gap_minpoly (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hne : (kernel χ (1 / 2)).re ≠ (kernel ψ (1 / 2)).re) :
    let r := (kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re
    1 / (Nat.lcm (2 ^ N - 1) (2 ^ M - 1) : ℝ) ^ (minpoly ℚ (r : ℂ)).natDegree ≤ |r| := by
  dsimp only
  let r := (kernel χ (1 / 2)).re - (kernel ψ (1 / 2)).re
  let H := Nat.lcm (2 ^ N - 1) (2 ^ M - 1)
  have hH : 0 < H := Nat.lcm_pos (period_pos N) (period_pos M)
  obtain ⟨K, _, hχ, hψ⟩ := exists_digit_field χ ψ
  obtain ⟨z, hv, hz, hb⟩ := scaled_difference χ ψ hχ hψ
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  change (z : ℂ) = (H : ℂ) * (r : ℂ) at hv
  let w : K := z / (H : K)
  let L := ℚ⟮w⟯
  let z' : L := (H : L) * AdjoinSimple.gen ℚ w
  have hzw : L.val z' = z := by
    change L.val ((H : L) * AdjoinSimple.gen ℚ w) = z
    rw [map_mul, map_natCast]
    change (H : K) * (z / (H : K)) = z
    exact mul_div_cancel₀ z (Nat.cast_ne_zero.mpr hH.ne')
  have hw : K.val w = (r : ℂ) := by
    rw [show w = z / (H : K) from rfl, map_div₀, map_natCast]
    change (z : ℂ) / (H : ℂ) = (r : ℂ)
    rw [hv, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hH.ne')]
  have hz' : IsIntegral ℤ z' := by
    apply (isIntegral_algHom_iff (L.val.restrictScalars ℤ) L.val.injective).mp
    simpa only [AlgHom.restrictScalars_apply, hzw] using hz
  have hb' (σ : L →ₐ[ℚ] ℂ) : ‖σ z'‖ ≤ H := by
    obtain ⟨τ, hτ⟩ := exists_algHom_of_splits
      (fun x : K ↦ ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) σ
    have h := DFunLike.congr_fun hτ z'
    rw [AlgHom.comp_apply, hzw] at h
    rw [← h]
    exact hb τ
  let : NumberField L := ⟨⟩
  have hdegree : Module.finrank ℚ L = (minpoly ℚ (r : ℂ)).natDegree := by
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral w),
      ← minpoly.algHom_eq K.val K.val.injective, hw]
  rw [← hdegree]
  exact separation_of_norm (K.val.comp L.val) hz' hH (sub_ne_zero.mpr hne)
    (by rw [AlgHom.comp_apply, hzw]; exact hv) hb'

end TDCSG.Continuation.RealThermal.Half.ReadingNorm
