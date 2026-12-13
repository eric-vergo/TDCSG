/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Algebraic.Defs
import TDCSG.Family.RealDerivation
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivatives of width sums and products on a circle

A derivation taking the radius to one differentiates a zero sum of widths and
an algebraic product of unit circle points. The two resulting equations are
independent because the derivative of the common height has absolute value
greater than one, by the positive width relation.
-/

public section

namespace TDCSG.CriticalRadius

open TDCSG.Family

variable {ι : Type*} [Fintype ι] {R y : ℝ} {h w q c : ι → ℝ}

private theorem exists_integer_multiples {J : Type*} [Finite J] (a : J → ℚ) :
    ∃ (d : ℕ) (p : J → ℤ), 0 < d ∧ ∀ i, (p i : ℚ) = d * a i := by
  let := Fintype.ofFinite J
  let d := ∏ i, (a i).den
  have hd : 0 < d := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (a i).den_pos.ne')
  have hi (i : J) : ∃ k : ℤ, (k : ℚ) = d * a i := by
    obtain ⟨l, hl⟩ : (a i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨l * (a i).num, ?_⟩
    rw [hl, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm ((a i).den : ℚ),
      mul_assoc, Rat.den_mul_eq_num]
  choose p hp using hi
  exact ⟨d, p, hd, hp⟩

/-- A rational coordinate of the coefficients satisfies every integral relation
satisfied by the original coefficients. -/
private theorem sum_coord_eq_zero {g : ι → ℝ}
    (hg : ∀ p : ι → ℤ, (∀ e : ι → ℤ, (∑ i, c i * (e i : ℝ)) = 0 → ∑ i, p i * e i = 0) →
      (∑ i, (p i : ℝ) * g i) = 0) (f : ℝ →ₗ[ℚ] ℚ) :
    ∑ i, (f (c i) : ℝ) * g i = 0 := by
  obtain ⟨d, p, hd, hp⟩ := exists_integer_multiples (fun i ↦ f (c i))
  have he : ∀ e : ι → ℤ, (∑ i, c i * (e i : ℝ)) = 0 → ∑ i, p i * e i = 0 := by
    intro e h
    have h' := congrArg f h
    simp only [mul_comm (c _), ← zsmul_eq_mul, map_sum, map_zsmul, map_zero] at h'
    simp only [zsmul_eq_mul] at h'
    have hh : (∑ i, (p i : ℚ) * e i) = 0 := by
      simp only [hp, mul_assoc, ← Finset.mul_sum, mul_comm (f (c _)), h', mul_zero]
    exact_mod_cast hh
  have h := hg p he
  have hp' (i : ι) : (p i : ℝ) = d * (f (c i) : ℝ) := by
    simpa using congrArg (fun x : ℚ ↦ (x : ℝ)) (hp i)
  simp only [hp', mul_assoc, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

private theorem sum_eq_zero_of_integral_relations {g : ι → ℝ}
    (hg : ∀ p : ι → ℤ, (∀ e : ι → ℤ, (∑ i, c i * (e i : ℝ)) = 0 → ∑ i, p i * e i = 0) →
      (∑ i, (p i : ℝ) * g i) = 0) :
    ∑ i, c i * g i = 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  let S := Finset.univ.biUnion fun i ↦ (b.repr (c i)).support
  have he (i : ι) : c i = ∑ j ∈ S, b j * (b.coord j (c i) : ℝ) := by
    calc
      c i = ∑ j ∈ (b.repr (c i)).support, b j * (b.coord j (c i) : ℝ) := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.coord_apply,
          Rat.smul_def, mul_comm] using (b.linearCombination_repr (c i)).symm
      _ = _ := by
        refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i ↦ (b.repr (c i)).support)
          (Finset.mem_univ i)) fun j _ hj ↦ ?_
        simp [Module.Basis.coord_apply, Finsupp.notMem_support_iff.mp hj]
  calc
    ∑ i, c i * g i = ∑ i, ∑ j ∈ S, b j * ((b.coord j (c i) : ℝ) * g i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [he i, Finset.sum_mul]
      simp only [mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_coord_eq_zero hg, mul_zero, Finset.sum_const_zero]

private noncomputable def complexExtension (D : Derivation ℚ ℝ ℝ) : Derivation ℚ ℂ ℂ := by
  let f : ℂ →+ ℂ :=
    { toFun := fun z ↦ ⟨D z.re, D z.im⟩
      map_zero' := by apply Complex.ext <;> simp
      map_add' := by intros; apply Complex.ext <;> simp }
  refine Derivation.mk' f.toRatLinearMap ?_
  intro z t
  apply Complex.ext <;>
    simp only [AddMonoidHom.coe_toRatLinearMap, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Complex.mul_re, Complex.mul_im, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
      Complex.add_re, Complex.add_im] <;> ring

private theorem complexExtension_eq_zero (D : Derivation ℚ ℝ ℝ) {z : ℂ}
    (hz : IsAlgebraic ℚ z) : complexExtension D z = 0 := by
  have h := (complexExtension D).map_aeval (minpoly ℚ z) z
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ z))

private theorem logDeriv_prod {u : ι → ℂ} (D : Derivation ℚ ℝ ℝ) (hu : ∀ i, u i ≠ 0)
    (p : ι → ℤ) (halg : IsAlgebraic ℚ (∏ i, u i ^ p i)) :
    (∑ i, (p i : ℂ) * (complexExtension D (u i) / u i)) = 0 := by
  classical
  let F := complexExtension D
  have he (S : Finset ι) : F (∏ i ∈ S, u i ^ p i) =
      (∏ i ∈ S, u i ^ p i) * ∑ i ∈ S, (p i : ℂ) * (F (u i) / u i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih,
        Derivation.leibniz_zpow, smul_eq_mul, smul_eq_mul, zsmul_eq_mul, smul_eq_mul,
        zpow_sub₀ (hu i), zpow_one]
      ring
  have hzero : F (∏ i, u i ^ p i) = 0 := complexExtension_eq_zero D halg
  rw [he] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hu i))

omit [Fintype ι] in
private theorem width_derivative (D : Derivation ℚ ℝ ℝ) (hD : D R = 1)
    (ha : ∀ i, IsAlgebraic ℚ (h i)) (hsq : ∀ i, w i ^ 2 + (y + h i) ^ 2 = R ^ 2) (i : ι) :
    w i * D (w i) = R - D y * (y + h i) := by
  have e := congrArg D (hsq i)
  simp only [pow_two, map_add, Derivation.leibniz, smul_eq_mul, hD,
    real_derivation_eq_zero_of_isAlgebraic D (ha i)] at e
  linarith only [e]

private theorem sum_width_derivative (D : Derivation ℚ ℝ ℝ)
    (hqa : ∀ i, IsAlgebraic ℚ (q i)) (halg : IsAlgebraic ℚ (∑ i, q i * w i)) :
    ∑ i, q i * D (w i) = 0 := by
  have e := real_derivation_eq_zero_of_isAlgebraic D halg
  simp only [map_sum, Derivation.leibniz, real_derivation_eq_zero_of_isAlgebraic D (hqa _),
    smul_eq_mul, mul_zero, add_zero] at e
  exact e

private theorem height_derivative (D : Derivation ℚ ℝ ℝ) (hD : D R = 1)
    (hR : 0 < R) (ha : ∀ i, IsAlgebraic ℚ (h i)) (hw : ∀ i, 0 < w i)
    (hsq : ∀ i, w i ^ 2 + (y + h i) ^ 2 = R ^ 2)
    (hqa : ∀ i, IsAlgebraic ℚ (q i)) (hq : ∀ i, 0 ≤ q i)
    (hpos : 0 < ∑ i, q i * w i) (halg : IsAlgebraic ℚ (∑ i, q i * w i)) :
    1 < |D y| := by
  by_contra! hv
  have hp (i : ι) : 0 < D (w i) := by
    have hlt : |y + h i| < R := abs_lt_of_sq_lt_sq
      (by linarith only [hsq i, sq_pos_of_pos (hw i)]) hR.le
    have hlt' : D y * (y + h i) < R := calc
      _ ≤ |D y * (y + h i)| := le_abs_self _
      _ = |D y| * |y + h i| := abs_mul _ _
      _ ≤ |y + h i| := mul_le_of_le_one_left (abs_nonneg _) hv
      _ < R := hlt
    exact pos_of_mul_pos_right ((width_derivative D hD ha hsq i).symm ▸
      sub_pos.mpr hlt') (hw i).le
  obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
    by_contra! h
    have hz (i : ι) : q i = 0 := le_antisymm (h i) (hq i)
    simp [hz] at hpos
  refine ne_of_gt ?_ (sum_width_derivative D hqa halg)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hq j) (hp j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hp i)⟩

private theorem circle_log_derivative (D : Derivation ℚ ℝ ℝ) (hD : D R = 1)
    {t b : ℝ} {u : ℂ} (hR : 0 < R) (hb : 0 < b) (hsq : b ^ 2 + t ^ 2 = R ^ 2)
    (hd : b * D b = R - D t * t) (hre : u.re = b / R) (him : u.im = t / R) :
    R * (complexExtension D u / u).im = (R * D t - t) / b := by
  have hn : Complex.normSq u = 1 := by
    rw [Complex.normSq_apply, hre, him]
    field_simp
    exact hsq
  rw [Complex.div_im, hn, div_one, div_one]
  change R * (D u.im * u.re - D u.re * u.im) = _
  rw [hre, him, D.leibniz_div, D.leibniz_div, hD]
  simp only [smul_eq_mul]
  field_simp
  linear_combination R * D t * hsq - R * t * hd

private theorem sum_angle_derivative (D : Derivation ℚ ℝ ℝ) (hD : D R = 1)
    (hR : 0 < R) (ha : ∀ i, IsAlgebraic ℚ (h i)) (hw : ∀ i, 0 < w i)
    (hsq : ∀ i, w i ^ 2 + (y + h i) ^ 2 = R ^ 2)
    (hprod : ∀ p : ι → ℤ, (∀ e : ι → ℤ, (∑ i, c i * (e i : ℝ)) = 0 → ∑ i, p i * e i = 0) →
      IsAlgebraic ℚ (∏ i, (((w i : ℂ) + Complex.I * ↑(y + h i)) / (R : ℂ)) ^ p i)) :
    ∑ i, c i * ((R * D y - (y + h i)) / w i) = 0 := by
  let u (i : ι) := ((w i : ℂ) + Complex.I * ↑(y + h i)) / (R : ℂ)
  have hre (i : ι) : (u i).re = w i / R := by simp [u]
  have him (i : ι) : (u i).im = (y + h i) / R := by simp [u]
  have hu (i : ι) : u i ≠ 0 := by
    intro hi
    have he := hre i
    rw [hi, Complex.zero_re] at he
    exact (div_pos (hw i) hR).ne he
  have hlog (i : ι) :
      R * (complexExtension D (u i) / u i).im = (R * D y - (y + h i)) / w i := by
    have he : D (y + h i) = D y := by
      rw [map_add, real_derivation_eq_zero_of_isAlgebraic D (ha i), add_zero]
    simpa only [he] using circle_log_derivative D hD hR (hw i) (hsq i)
      (by rw [he]; exact width_derivative D hD ha hsq i) (hre i) (him i)
  apply sum_eq_zero_of_integral_relations
  intro p hp
  have he := congrArg Complex.im (logDeriv_prod D hu p (hprod p hp))
  simp only [Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.zero_im] at he
  simp only [← hlog, mul_left_comm (p _ : ℝ) R, ← Finset.mul_sum, he, mul_zero]

/-- A zero sum of widths and the corresponding algebraic product on the unit circle
force the first two sums of reciprocal widths to vanish at a transcendental radius. -/
theorem inverse_width_sums_eq_zero (hR : 0 < R) (htr : ¬ IsAlgebraic ℚ R)
    (ha : ∀ i, IsAlgebraic ℚ (h i)) (hw : ∀ i, 0 < w i)
    (hsq : ∀ i, w i ^ 2 + (y + h i) ^ 2 = R ^ 2)
    (hqa : ∀ i, IsAlgebraic ℚ (q i)) (hca : ∀ i, IsAlgebraic ℚ (c i))
    (hq : ∀ i, 0 ≤ q i) (hpos : 0 < ∑ i, q i * w i)
    (halg : IsAlgebraic ℚ (∑ i, q i * w i))
    (hsum : ∑ i, c i * w i = 0)
    (hprod : ∀ p : ι → ℤ, (∀ e : ι → ℤ, (∑ i, c i * (e i : ℝ)) = 0 → ∑ i, p i * e i = 0) →
      IsAlgebraic ℚ (∏ i, (((w i : ℂ) + Complex.I * ↑(y + h i)) / (R : ℂ)) ^ p i)) :
    (∑ i, c i / w i) = 0 ∧ (∑ i, c i * h i / w i) = 0 := by
  obtain ⟨D, hD⟩ := exists_real_derivation htr
  have hv := height_derivative D hD hR ha hw hsq hqa hq hpos halg
  have hne : R * (1 - D y ^ 2) ≠ 0 := by
    have hlt : 1 < D y ^ 2 := by
      simpa only [one_pow, sq_abs] using
        (sq_lt_sq₀ zero_le_one (abs_nonneg (D y))).mpr hv
    exact mul_ne_zero hR.ne' (sub_ne_zero.mpr hlt.ne)
  let A := ∑ i, c i / w i
  let B := ∑ i, c i * h i / w i
  have hs : (R - D y * y) * A - D y * B = 0 := by
    dsimp only [A, B]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (sum_width_derivative D hca (hsum.symm ▸ isAlgebraic_zero))
    have hi := hw i
    field_simp
    linear_combination -c i * width_derivative D hD ha hsq i
  have ht : (R * D y - y) * A - B = 0 := by
    dsimp only [A, B]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (sum_angle_derivative D hD hR ha hw hsq hprod)
    ring
  have hA : A = 0 := by
    apply (mul_eq_zero.mp (show R * (1 - D y ^ 2) * A = 0 from ?_)).resolve_left hne
    linear_combination hs - D y * ht
  have hB : B = 0 := by
    rw [hA, mul_zero, zero_sub, neg_eq_zero] at ht
    exact ht
  exact ⟨hA, hB⟩

end TDCSG.CriticalRadius
