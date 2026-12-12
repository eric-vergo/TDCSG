/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FamilyCosetCover
public import TDCSG.CriticalRadius.SplitExamples
public import TDCSG.CriticalRadius.SwitchWalk
import TDCSG.CriticalRadius.LineField
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.SevenBox
import TDCSG.CriticalRadius.TransverseWalk
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Boundary contacts at the proposed order-seven critical radius

A point of the order-seven cyclotomic field cannot lie on two distinct circles centered
in twice the integral rotation ring at the candidate radius. Consequently a circle of
that radius contains at most two points of any translate of twice the rotation ring.
If the candidate is the critical radius, this obstructs a finite cover of an infinite-range
normalized switch walk by cosets of subgroups with proper integer heights. It also
obstructs finite coset covers with bounded transverse offsets when the subgroup has
dense image in the product of the complex plane and the transverse space and its
integer height is jointly proper with the product coordinates.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped ComplexConjugate Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => (Letter.factor 7 Letter.a)
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)
local notation "O" => Algebra.adjoin ℤ ({ζ} : Set ℂ)
local notation "K" => (cyclotomicField 7)

private noncomputable def cubic (R : Type*) [CommRing R] : R[X] :=
  C 1 * X ^ 3 + C 1 * X ^ 2 + C (-2) * X + C (-1)

private theorem cubic_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (cubic R).Monic :=
  leadingCoeff_cubic one_ne_zero

private theorem cubic_natDegree (R : Type*) [CommRing R] [Nontrivial R] :
    (cubic R).natDegree = 3 :=
  natDegree_cubic one_ne_zero

private theorem aeval_cubic {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : A) :
    aeval x (cubic R) = x ^ 3 + x ^ 2 - 2 * x - 1 := by
  simp only [cubic, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat, map_neg]
  ring

private theorem cubic_irreducible : Irreducible (cubic ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_natDegree]
    decide
  intro x hx
  have hx' : aeval x (cubic ℤ) = 0 := by
    rw [aeval_cubic]
    change (cubic ℚ).eval x = 0 at hx
    rw [← coe_aeval_eq_eval, aeval_cubic] at hx
    exact hx
  obtain ⟨k, hk, hkd⟩ := exists_integer_of_is_root_of_monic (cubic_monic ℤ) hx'
  have hkd' : k ∣ 1 := by simpa [cubic, coeff_add, coeff_mul_X, coeff_C_mul_X_pow] using hkd
  have hk' : k = 1 ∨ k = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hkd')
  rw [hk, aeval_cubic] at hx'
  rcases hk' with rfl | rfl <;> norm_num at hx'

private theorem cubic_dvd_iff {x : ℝ} (hx : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) (p : ℚ[X]) :
    cubic ℚ ∣ p ↔ aeval x p = 0 := by
  rw [minpoly.eq_of_irreducible_of_monic cubic_irreducible ((aeval_cubic x).trans hx)
      (cubic_monic ℚ), minpoly.dvd_iff]

private theorem one_lt_theta : 1 < θ := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π / 7) (y := π / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at hc
  linarith only [hc]

private theorem theta_interval :
    1246979 / 1000000 < θ ∧ θ < 1246980 / 1000000 := by
  let g (x : ℝ) := x ^ 3 + x ^ 2 - 2 * x - 1
  have hg : Continuous g := by fun_prop
  obtain ⟨x, hx, hc⟩ := intermediate_value_Ioo
    (a := 1246979 / 1000000) (b := 1246980 / 1000000) (by norm_num) hg.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨by norm_num [g], by norm_num [g]⟩)
  have hdiff : (x - θ) * (x ^ 2 + x * θ + θ ^ 2 + x + θ - 2) = 0 := by
    dsimp only [g] at hc
    linear_combination hc - theta_polynomial
  have hx₁ : 1 < x := lt_trans (by norm_num) hx.1
  have hpos : 0 < x ^ 2 + x * θ + θ ^ 2 + x + θ - 2 := by
    have hmul : 0 ≤ x * θ := mul_nonneg (by linarith only [hx₁]) (by linarith only [one_lt_theta])
    linarith only [hx₁, one_lt_theta, hmul, sq_nonneg x, sq_nonneg (θ : ℝ)]
  rwa [← sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')]

private theorem exists_other_cubic_roots :
    ∃ x₂ x₃ : ℝ,
      (-445042 / 1000000 < x₂ ∧ x₂ < -445041 / 1000000) ∧
      (-1801938 / 1000000 < x₃ ∧ x₃ < -1801937 / 1000000) ∧
      x₂ ^ 3 + x₂ ^ 2 - 2 * x₂ - 1 = 0 ∧
      x₃ ^ 3 + x₃ ^ 2 - 2 * x₃ - 1 = 0 := by
  let g (x : ℝ) := x ^ 3 + x ^ 2 - 2 * x - 1
  have hg : Continuous g := by fun_prop
  obtain ⟨x₂, hx₂, hc₂⟩ := intermediate_value_Ioo'
    (a := -445042 / 1000000) (b := -445041 / 1000000) (by norm_num) hg.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨by norm_num [g], by norm_num [g]⟩)
  obtain ⟨x₃, hx₃, hc₃⟩ := intermediate_value_Ioo
    (a := -1801938 / 1000000) (b := -1801937 / 1000000) (by norm_num) hg.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨by norm_num [g], by norm_num [g]⟩)
  exact ⟨x₂, x₃, hx₂, hx₃, hc₂, hc₃⟩

private theorem zeta_add_conj : ζ + conj ζ = (θ : ℂ) := by
  have he : ζ = exp (((-(2 * π / 7) : ℝ) : ℂ) * I) := by
    change exp (-(2 * π * I / 7)) = _
    push_cast
    congr 1
    ring
  rw [add_conj, he, exp_ofReal_mul_I_re, Real.cos_neg]

private theorem zeta_mul_conj : ζ * conj ζ = 1 := by
  rw [mul_conj', Letter.norm_factor]
  norm_num

private theorem zeta_sq : ζ ^ 2 = (θ : ℂ) * ζ - 1 := by
  rw [← zeta_add_conj]
  linear_combination -zeta_mul_conj

/-- The rotation algebra is spanned over the real subalgebra by one and ζ. -/
private theorem exists_add_mul_zeta {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] {a : ℂ} (ha : a ∈ Algebra.adjoin R ({ζ} : Set ℂ)) :
    ∃ u v : ℝ, u ∈ Algebra.adjoin R ({θ} : Set ℝ) ∧
      v ∈ Algebra.adjoin R ({θ} : Set ℝ) ∧ a = (u : ℂ) + (v : ℂ) * ζ := by
  let S := Algebra.adjoin R ({θ} : Set ℝ)
  change ∃ u v : ℝ, u ∈ S ∧ v ∈ S ∧ a = (u : ℂ) + (v : ℂ) * ζ
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := mem_singleton_iff.mp hx
    exact ⟨0, 1, S.zero_mem, S.one_mem, by simp⟩
  | algebraMap r =>
    refine ⟨algebraMap R ℝ r, 0, S.algebraMap_mem r, S.zero_mem, ?_⟩
    rw [IsScalarTower.algebraMap_apply R ℝ ℂ]
    simp
  | add x y hx hy ihx ihy =>
    obtain ⟨u, v, hu, hv, rfl⟩ := ihx
    obtain ⟨s, t, hs, ht, rfl⟩ := ihy
    refine ⟨u + s, v + t, S.add_mem hu hs, S.add_mem hv ht, ?_⟩
    push_cast
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨u, v, hu, hv, rfl⟩ := ihx
    obtain ⟨s, t, hs, ht, rfl⟩ := ihy
    have hθ : θ ∈ S := Algebra.self_mem_adjoin_singleton R θ
    refine ⟨u * s - v * t, u * t + v * s + θ * v * t,
      S.sub_mem (S.mul_mem hu hs) (S.mul_mem hv ht),
      S.add_mem (S.add_mem (S.mul_mem hu ht) (S.mul_mem hv hs))
        (S.mul_mem (S.mul_mem hθ hv) ht), ?_⟩
    have hsq := zeta_sq
    simp only [ofReal_mul, ofReal_ofNat] at hsq
    simp only [ofReal_sub, ofReal_add, ofReal_mul, ofReal_ofNat]
    linear_combination ((v : ℂ) * (t : ℂ)) * hsq

private theorem exists_quadratic_of_mem_adjoin {R : Type*} [CommRing R] [Nontrivial R]
    [Algebra R ℝ] {x : ℝ} (hx : x ∈ Algebra.adjoin R ({θ} : Set ℝ)) :
    ∃ a b c : R, x = algebraMap R ℝ a + algebraMap R ℝ b * θ + algebraMap R ℝ c * θ ^ 2 := by
  obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval R θ hx
  let q := p %ₘ cubic R
  have hq : aeval θ q = aeval θ p :=
    aeval_modByMonic_eq_self_of_root ((aeval_cubic θ).trans theta_polynomial)
  have hdeg : q.natDegree < 3 := by
    rw [← cubic_natDegree R]
    exact natDegree_modByMonic_lt p (cubic_monic R) fun h ↦
      by simpa [h] using cubic_natDegree R
  refine ⟨q.coeff 0, q.coeff 1, q.coeff 2, ?_⟩
  rw [← hq, aeval_eq_sum_range' hdeg]
  simp [Finset.sum_range_succ, Algebra.smul_def, pow_two]

private theorem ring_le_field : O ≤ ((cyclotomicField 7).toSubalgebra.restrictScalars ℤ) := by
  apply Algebra.adjoin_le
  exact singleton_subset_iff.mpr (IntermediateField.subset_adjoin _ _ (mem_singleton _))

private theorem exists_int_quadratic_norm_sq {a : ℂ} (ha : a ∈ O) :
    ∃ A B C : ℤ, ‖a‖ ^ 2 = (A : ℝ) + B * θ + C * θ ^ 2 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_add_mul_zeta ha
  let S := Algebra.adjoin ℤ ({θ} : Set ℝ)
  have hθ : θ ∈ S := Algebra.self_mem_adjoin_singleton ℤ θ
  have hm : u ^ 2 + θ * u * v + v ^ 2 ∈ S :=
    S.add_mem (S.add_mem (S.pow_mem hu _) (S.mul_mem (S.mul_mem hθ hu) hv)) (S.pow_mem hv _)
  obtain ⟨A, B, C, h⟩ := exists_quadratic_of_mem_adjoin hm
  refine ⟨A, B, C, ?_⟩
  change u ^ 2 + θ * u * v + v ^ 2 = (A : ℝ) + B * θ + C * θ ^ 2 at h
  rw [← h]
  apply ofReal_injective
  have hsum := zeta_add_conj
  simp only [ofReal_mul, ofReal_ofNat] at hsum
  simp only [ofReal_add, ofReal_mul, ofReal_pow, ofReal_ofNat, ← mul_conj', map_add, map_mul,
    conj_ofReal]
  linear_combination ((u : ℂ) * (v : ℂ)) * hsum + (v : ℂ) ^ 2 * zeta_mul_conj

private theorem exists_rat_quadratic_of_real_mem_field {y : ℝ} (hy : (y : ℂ) ∈ K) :
    ∃ A B C : ℚ, y = (A : ℝ) + B * θ + C * θ ^ 2 := by
  change (y : ℂ) ∈ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)).toSubalgebra at hy
  have hζ : IsAlgebraic ℚ ζ :=
    isAlgebraic_of_pow_eq_one (by decide) (exp_rotationAngle_pow_self (n := 7) (by decide))
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ] at hy
  obtain ⟨u, v, hu, hv, he⟩ := exists_add_mul_zeta hy
  let S := Algebra.adjoin ℚ ({θ} : Set ℝ)
  have hθ : θ ∈ S := Algebra.self_mem_adjoin_singleton ℚ θ
  have hhalf : (1 / 2 : ℝ) ∈ S := by
    simpa only [map_div₀, map_one, map_ofNat] using S.algebraMap_mem (1 / 2)
  have hm : u + v * θ * (1 / 2) ∈ S :=
    S.add_mem hu (S.mul_mem (S.mul_mem hv hθ) hhalf)
  have hy' : y = u + v * θ * (1 / 2) := by
    have hc := congrArg (conj : ℂ → ℂ) he
    simp only [map_add, map_mul, conj_ofReal] at hc
    apply ofReal_injective
    simp only [ofReal_add, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]
    have hsum := zeta_add_conj
    simp only [ofReal_mul, ofReal_ofNat] at hsum
    linear_combination (he + hc + (v : ℂ) * hsum) / 2
  rw [hy']
  exact exists_quadratic_of_mem_adjoin hm

private theorem bounds_of_radicand_eq_sq {x m y : ℝ}
    (hc : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) (hl : -2 < x) (hu : x < 2) (hm : m ≠ 0)
    (hy : y ^ 2 = (75 * x ^ 2 - 57 * x - 35 - 4 * m) * m * (4 - x ^ 2)) :
    0 < m ∧ m ≤ (75 * x ^ 2 - 57 * x - 35) / 4 := by
  let f := 75 * x ^ 2 - 57 * x - 35
  change y ^ 2 = (f - 4 * m) * m * (4 - x ^ 2) at hy
  have hpos : 0 < 4 - x ^ 2 := by linarith only [sq_lt_sq' hl hu]
  have hprod : 0 ≤ (f - 4 * m) * m := (mul_nonneg_iff_of_pos_right hpos).1
    (hy ▸ sq_nonneg y)
  have hf : 0 < f := candidate_four_sq_pos hc
  have hmp : 0 < m := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg (by linarith only [hf, hn]) (lt_of_le_of_ne hn hm)).not_ge hprod
  exact ⟨hmp, by linarith only [(mul_nonneg_iff_of_pos_right hmp).1 hprod]⟩

private theorem not_exists_rat_quadratic_radicand_sq (a b c : ℤ)
    (hm : (a : ℝ) + b * θ + c * θ ^ 2 ≠ 0) :
    let m (x : ℝ) := (a : ℝ) + b * x + c * x ^ 2
    let f (x : ℝ) := 75 * x ^ 2 - 57 * x - 35
    ¬ ∃ A B C : ℚ,
      ((A : ℝ) + B * θ + C * θ ^ 2) ^ 2 = (f θ - 4 * m θ) * m θ * (4 - θ ^ 2) := by
  dsimp only
  rintro ⟨A, B, C, he⟩
  obtain ⟨x₂, x₃, hx₂, hx₃, hc₂, hc₃⟩ := exists_other_cubic_roots
  let m (x : ℝ) := (a : ℝ) + b * x + c * x ^ 2
  let f (x : ℝ) := 75 * x ^ 2 - 57 * x - 35
  let y (x : ℝ) := (A : ℝ) + B * x + C * x ^ 2
  let M : ℚ[X] := Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * X +
    Polynomial.C (c : ℚ) * X ^ 2
  let Y : ℚ[X] := Polynomial.C A + Polynomial.C B * X + Polynomial.C C * X ^ 2
  let P : ℚ[X] := Y ^ 2 - (75 * X ^ 2 - 57 * X - 35 - 4 * M) * M * (4 - X ^ 2)
  have hM (x : ℝ) : aeval x M = m x := by simp [M, m]
  have hP (x : ℝ) : aeval x P = y x ^ 2 - (f x - 4 * m x) * m x * (4 - x ^ 2) := by
    simp [P, hM, f, y, Y, map_ofNat]
  have hdiv : cubic ℚ ∣ P := by
    apply (cubic_dvd_iff theta_polynomial P).2
    rw [hP, sub_eq_zero]
    exact he
  have hy {x : ℝ} (hc : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) :
      y x ^ 2 = (f x - 4 * m x) * m x * (4 - x ^ 2) := by
    refine sub_eq_zero.mp ?_
    rw [← hP]
    exact (cubic_dvd_iff hc P).1 hdiv
  have hne {x : ℝ} (hc : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) : m x ≠ 0 := by
    intro hz
    have hd := (cubic_dvd_iff hc M).2 (by rwa [hM])
    exact hm ((hM θ).symm.trans ((cubic_dvd_iff theta_polynomial M).1 hd))
  have hint {x : ℝ} (hc : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) : IsIntegral ℤ (y x) := by
    have hi : IsIntegral ℤ x := ⟨cubic ℤ, cubic_monic ℤ, (aeval_cubic x).trans hc⟩
    have hmi : IsIntegral ℤ (m x) :=
      ((isIntegral_intCast a).add ((isIntegral_intCast b).mul hi)).add
        ((isIntegral_intCast c).mul (hi.pow 2))
    have hfi : IsIntegral ℤ (f x) :=
      (((isIntegral_natCast 75).mul (hi.pow 2)).sub ((isIntegral_natCast 57).mul hi)).sub
        (isIntegral_natCast 35)
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hy hc]
    exact ((hfi.sub ((isIntegral_natCast 4).mul hmi)).mul hmi).mul
      ((isIntegral_natCast 4).sub (hi.pow 2))
  have h₁ := theta_interval
  have hb₁ := bounds_of_radicand_eq_sq theta_polynomial (by linarith only [h₁.1])
    (by linarith only [h₁.2]) (hne theta_polynomial) (hy theta_polynomial)
  have hb₂ := bounds_of_radicand_eq_sq hc₂ (by linarith only [hx₂.1])
    (by linarith only [hx₂.2]) (hne hc₂) (hy hc₂)
  have hb₃ := bounds_of_radicand_eq_sq hc₃ (by linarith only [hx₃.1])
    (by linarith only [hx₃.2]) (hne hc₃) (hy hc₃)
  obtain ⟨t, n, ht, hn⟩ := exists_rat_trace_norm
    (by linarith only [h₁.1, hx₂.2]) (by linarith only [h₁.1, hx₃.2])
    (by linarith only [hx₂.1, hx₃.2]) theta_polynomial hc₂ hc₃ A B C
  have htrace := ((hint theta_polynomial).add (hint hc₂)).add (hint hc₃)
  have hnorm := ((hint theta_polynomial).mul (hint hc₂)).mul (hint hc₃)
  obtain ⟨t', ht'⟩ := htrace.mem_range_ratCast_iff.mp ⟨t, ht.symm⟩
  obtain ⟨n', hn'⟩ := hnorm.mem_range_ratCast_iff.mp ⟨n, hn.symm⟩
  exact no_integral_trace_norm_of_box h₁ hx₂ hx₃ theta_polynomial hc₂ hc₃ a b c
    hb₁.1 hb₁.2 hb₂.1 hb₂.2 hb₃.1 hb₃.2
    ⟨y θ, y x₂, y x₃, t', n', hy theta_polynomial, hy hc₂, hy hc₃, ht'.symm, hn'.symm⟩

/-- Equal distances to zero and twice a rotation-ring element give a real square root of
the order-seven radicand inside the cyclotomic field. -/
private theorem exists_radicand_square_root {p a : ℂ} (hp : p ∈ K) (ha : a ∈ K)
    (h₀ : ‖p‖ = candidate) (h₁ : ‖p - 2 * a‖ = candidate) :
    ∃ y : ℝ, (y : ℂ) ∈ K ∧
      y ^ 2 = (75 * θ ^ 2 - 57 * θ - 35 - 4 * ‖a‖ ^ 2) * ‖a‖ ^ 2 * (4 - θ ^ 2) := by
  let z := (p - a) * conj a
  let w := 2 * (ζ - conj ζ) * z
  have hζ : ζ ∈ K := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have hz : z ∈ K := mul_mem (sub_mem hp ha) (conj_mem_cyclotomicField ha)
  have hw : w ∈ K := mul_mem
    (mul_mem (by exact natCast_mem _ 2) (sub_mem hζ (conj_mem_cyclotomicField hζ))) hz
  have h₀' : p * conj p = (candidate : ℂ) ^ 2 := by rw [mul_conj', h₀]
  have h₁' : (p - 2 * a) * conj (p - 2 * a) = (candidate : ℂ) ^ 2 := by
    rw [mul_conj', h₁]
  simp only [map_sub, map_mul, map_ofNat] at h₁'
  have hzconj : conj z = -z := by
    dsimp only [z]
    simp only [map_mul, map_sub, conj_conj]
    linear_combination (h₀' - h₁') / 2
  have hwconj : conj w = w := by
    simp only [w, map_mul, map_sub, map_ofNat, conj_conj, hzconj]
    ring
  have hwreal := conj_eq_iff_re.1 hwconj
  refine ⟨w.re, hwreal ▸ hw, ?_⟩
  have ha' := mul_conj' a
  have hzsq : z ^ 2 = -((candidate : ℂ) ^ 2 - (‖a‖ : ℂ) ^ 2) * (‖a‖ : ℂ) ^ 2 := by
    have hc : (p - a) * (conj p - conj a) = (candidate : ℂ) ^ 2 - (‖a‖ : ℂ) ^ 2 := by
      have h := hzconj
      simp only [z, map_mul, map_sub, conj_conj] at h
      linear_combination h₀' - h - ha'
    calc
      z ^ 2 = -(z * conj z) := by rw [hzconj]; ring
      _ = -((p - a) * (conj p - conj a)) * (a * conj a) := by
        simp only [z, map_mul, map_sub, conj_conj]
        ring
      _ = _ := by rw [hc, ha']
  have hζsq : (ζ - conj ζ) ^ 2 = (θ : ℂ) ^ 2 - 4 := by
    rw [← zeta_add_conj]
    linear_combination -4 * zeta_mul_conj
  have hr := congrArg Complex.ofReal candidate_four_sq
  simp only [ofReal_mul, ofReal_pow, ofReal_sub, ofReal_ofNat] at hr
  apply ofReal_injective
  simp only [ofReal_mul, ofReal_pow, ofReal_sub, ofReal_ofNat, hwreal]
  change (2 * (ζ - conj ζ) * z) ^ 2 = _
  rw [mul_pow, mul_pow, hζsq, hzsq]
  simp only [ofReal_mul, ofReal_ofNat]
  rw [← hr]
  ring

/-- At the candidate radius, a point in the order-seven cyclotomic field can be equidistant
from zero and twice a rotation-ring element only if the two centers coincide. -/
theorem eq_zero_of_norm_eq_candidate_of_norm_sub_two_mul_eq_candidate {p a : ℂ}
    (hp : p ∈ K) (ha : a ∈ O) (h₀ : ‖p‖ = candidate) (h₁ : ‖p - 2 * a‖ = candidate) :
    a = 0 := by
  by_contra hne
  obtain ⟨a₀, a₁, a₂, hm⟩ := exists_int_quadratic_norm_sq ha
  have hm' : (a₀ : ℝ) + a₁ * θ + a₂ * θ ^ 2 ≠ 0 := by
    rw [← hm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  obtain ⟨y, hy, he⟩ := exists_radicand_square_root hp (ring_le_field ha) h₀ h₁
  obtain ⟨A, B, C, hq⟩ := exists_rat_quadratic_of_real_mem_field hy
  exact not_exists_rat_quadratic_radicand_sq a₀ a₁ a₂ hm' ⟨A, B, C, by dsimp only; rwa [← hq, ← hm]⟩

/-- A circle of the candidate radius cannot contain three distinct points of a translate
of twice the order-seven rotation ring. -/
theorem not_three_points_on_candidate_sphere {p t a b c : ℂ} (ha : a ∈ O) (hb : b ∈ O)
    (hc : c ∈ O) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hap : t + 2 * a ∈ sphere p candidate) (hbp : t + 2 * b ∈ sphere p candidate)
    (hcp : t + 2 * c ∈ sphere p candidate) : False := by
  let q := p - (t + 2 * a)
  have hq₀ : ‖q‖ = candidate := by
    simpa only [mem_sphere, dist_comm (t + 2 * a), dist_eq_norm, q] using hap
  have hsphere {x : ℂ} (hx : t + 2 * x ∈ sphere p candidate) :
      2 * (x - a) ∈ sphere q candidate := by
    rw [mem_sphere, dist_eq_norm] at hx ⊢
    convert hx using 2
    dsimp only [q]
    ring
  have hb' : b - a ∈ O := sub_mem hb ha
  have hc' : c - a ∈ O := sub_mem hc ha
  have h₂ : (2 : ℂ) ∈ K := natCast_mem _ 2
  have hq : q ∈ K :=
    center_mem_of_three_points (fun _ hx ↦ conj_mem_cyclotomicField hx)
      (zero_mem K) (mul_mem h₂ (ring_le_field hb')) (mul_mem h₂ (ring_le_field hc'))
      (by intro h; apply hab; linear_combination h / 2)
      (by intro h; apply hac; linear_combination h / 2)
      (by intro h; apply hbc; linear_combination h / 2)
      (by simpa only [mem_sphere, dist_comm (0 : ℂ), dist_zero_right] using hq₀)
      (hsphere hbp) (hsphere hcp)
  have hq₁ : ‖q - 2 * (b - a)‖ = candidate := by
    simpa only [mem_sphere, dist_comm (2 * (b - a)), dist_eq_norm] using hsphere hbp
  exact hab (sub_eq_zero.mp
    (eq_zero_of_norm_eq_candidate_of_norm_sub_two_mul_eq_candidate hq hb' hq₀ hq₁)).symm

private theorem not_three_rotation_contacts_of_criticalRadius_eq_candidate
    (hr : criticalRadius 7 = candidate) {q b d : ℂ} (hb : b ∈ O) (hd : d ∈ O)
    (hb₀ : b ≠ 0) (hd₀ : d ≠ 0) (hbd : b ≠ d)
    (hq : ‖q‖ = criticalRadius 7) (hqb : ‖q - 2 * b‖ = criticalRadius 7)
    (hqd : ‖q - 2 * d‖ = criticalRadius 7) : False := by
  rw [hr] at hq hqb hqd
  apply not_three_points_on_candidate_sphere (t := 0) (zero_mem O) hb hd hb₀.symm hd₀.symm hbd
  · simpa [mem_sphere, dist_comm (0 : ℂ)] using hq
  · simpa only [zero_add, mem_sphere, dist_comm (2 * b), dist_eq_norm] using hqb
  · simpa only [zero_add, mem_sphere, dist_comm (2 * d), dist_eq_norm] using hqd

/-- The square of the proposed order-seven critical radius belongs to its rotation field. -/
theorem candidate_sq_mem_cyclotomicField : (candidate : ℂ) ^ 2 ∈ K := by
  have hζ : ζ ∈ K := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have hθ : (θ : ℂ) ∈ K := zeta_add_conj ▸ add_mem hζ (conj_mem_cyclotomicField hζ)
  have hr := congrArg Complex.ofReal candidate_four_sq
  simp only [ofReal_mul, ofReal_pow, ofReal_sub, ofReal_ofNat] at hr
  rw [show (candidate : ℂ) ^ 2 = (75 * (θ : ℂ) ^ 2 - 57 * (θ : ℂ) - 35) / 4 by
    simp only [ofReal_mul, ofReal_ofNat]
    linear_combination hr / 4]
  exact div_mem (sub_mem (sub_mem
    (mul_mem (natCast_mem _ 75) (pow_mem hθ 2)) (mul_mem (natCast_mem _ 57) hθ))
    (natCast_mem _ 35)) (natCast_mem _ 4)

/-- At the candidate critical radius, every infinite-range normalized switch walk visits
infinitely many cosets of each subgroup with a proper integer height. -/
theorem infinite_coset_range_of_criticalRadius_eq_candidate (hr : criticalRadius 7 = candidate)
    (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  apply (infinite_coset_range_iff_not_finite_cover H a).2
  rintro ⟨A, hA⟩
  have hr' : (criticalRadius 7 : ℂ) ^ 2 ∈ K := by
    rw [hr]
    exact candidate_sq_mem_cyclotomicField
  obtain ⟨q, hq, b, hb, hb₀, hq₀, hqb⟩ :=
    exists_two_contacts_criticalRadius_of_finite_coset_cover (by decide) hr' A H h hproper
      hinf hA hcenter hactive hstep
  rw [hr] at hq₀ hqb
  exact hb₀ (eq_zero_of_norm_eq_candidate_of_norm_sub_two_mul_eq_candidate hq hb hq₀ hqb)

/-- At the candidate critical radius, a finite family of cosets of subgroups with proper
integer heights cannot cover an infinite-range normalized switch walk. -/
theorem not_finite_family_coset_cover_of_criticalRadius_eq_candidate
    (hr : criticalRadius 7 = candidate)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (h : ∀ i, H i →+ ℤ)
    (hproper : ∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |h i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ j, c j ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ j, dist p (a j) ≤ criticalRadius 7)
    (hstep : ∀ j, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (j + 1) - a j) = c (j + 1) - c j) :
    ¬ ∀ j, ∃ i, a j - b i ∈ H i := by
  intro hcover
  obtain ⟨i, A, p', a', c', hinf', hcover', hcenter', hactive', hstep'⟩ :=
    exists_infinite_switch_walk_of_finite_family_coset_cover (by decide)
      H b hinf hcover hcenter hactive hstep
  exact (infinite_coset_range_iff_not_finite_cover (H i) a').1
    (infinite_coset_range_of_criticalRadius_eq_candidate hr (H i) (h i) (hproper i)
      hinf' hcenter' hactive' hstep') ⟨A, hcover'⟩

/-- If the candidate is the critical radius, one infinite-range normalized switch walk
visits infinitely many cosets simultaneously for every subgroup with a proper integer height. -/
theorem exists_infinite_switch_walk_of_criticalRadius_eq_candidate_of_proper_height
    (hr : criticalRadius 7 = candidate) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ criticalRadius 7) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ (H : AddSubgroup ℂ) (h : H →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
        (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  have hn : (infiniteRadii 7).Nonempty := infiniteRadii_nonempty_iff.2 (.inr le_rfl)
  obtain ⟨p, a, c, hinf, hcenter, hactive, hstep⟩ :=
    exists_infinite_switch_walk_criticalRadius hn
  exact ⟨p, a, c, hinf, hcenter, hactive, hstep, fun H h hproper ↦
    infinite_coset_range_of_criticalRadius_eq_candidate hr H h hproper
      hinf hcenter hactive hstep⟩

/-- If the candidate is the order-seven critical radius, no finite set of cosets of a
dense subgroup with a proper integer height covers a normalized switch walk visiting
infinitely many pulled-back centres at that radius. -/
theorem not_coset_cover_of_criticalRadius_eq_candidate (hr : criticalRadius 7 = candidate)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ¬ ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) := by
  intro hcoset
  obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ :=
    exists_three_contacts_criticalRadius_of_coset_walk (by decide) A H h hdense hproper
      hinf hcoset hcenter hactive hstep
  exact not_three_rotation_contacts_of_criticalRadius_eq_candidate hr hb hd hb₀ hd₀ hbd hq hqb hqd

/-- If the candidate is the order-seven critical radius, an infinite-range normalized
switch walk at that radius cannot have a finite coset cover with bounded transverse
offsets under joint density and properness. -/
theorem not_transverse_coset_cover_of_criticalRadius_eq_candidate
    (hr : criticalRadius 7 = candidate)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ) (hdense : DenseRange (fun z : H ↦ ((z : ℂ), w z)))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ¬ ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B := by
  intro hcoset
  obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ :=
    exists_three_contacts_criticalRadius_of_transverse_walk (by decide) A H h w B hdense hproper
      hinf hcoset hcenter hactive hstep
  exact not_three_rotation_contacts_of_criticalRadius_eq_candidate hr hb hd hb₀ hd₀ hbd hq hqb hqd

/-- If the candidate is the critical radius, there is an infinite-range switch walk
visiting infinitely many cosets of every dense subgroup with a proper integer height. -/
theorem exists_infinite_switch_walk_of_criticalRadius_eq_candidate
    (hr : criticalRadius 7 = candidate) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ criticalRadius 7) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ (H : AddSubgroup ℂ) (h : H →+ ℤ), Dense (H : Set ℂ) →
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
        (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  obtain ⟨p, a, c, hinf, hcenter, hactive, hstep, hcoset⟩ :=
    exists_infinite_switch_walk_of_criticalRadius_eq_candidate_of_proper_height hr
  exact ⟨p, a, c, hinf, hcenter, hactive, hstep, fun H h _ hproper ↦ hcoset H h hproper⟩

end TDCSG.Seven

end
