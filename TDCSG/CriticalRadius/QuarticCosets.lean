/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TDCSG.CriticalRadius.DenseHeight
public import TDCSG.CriticalRadius.SwitchWalk

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cosets visited by switch walks at quartic orders

Infinitely many points of a dense subgroup with a proper integer height in a bounded region
of a number field containing an irrational real require at least six rational dimensions.
This forces infinite switch walks at orders `5`, `8`, `10`, and `12` to visit infinitely many
cosets of each such subgroup.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius

/-- If a bounded part of a number field containing an irrational real contains infinitely many
points of a dense complex subgroup with a proper integer height, the field has degree at least six.
-/
theorem six_le_finrank_of_infinite_bounded_intersection {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] {α : ℝ} (hα : Irrational α) (hαK : (α : ℂ) ∈ K)
    {H : AddSubgroup ℂ} {h : H →+ ℤ} (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {R : ℝ} (hinf : {z : H | (z : ℂ) ∈ K ∧ ‖(z : ℂ)‖ ≤ R}.Infinite) :
    6 ≤ Module.finrank ℚ K := by
  classical
  obtain ⟨v, k, l, hvK, hkK, hlK, hv, hk₀, hl₀, hk, hlim⟩ :=
    exists_height_ne_zero_and_noncollinear_ker_of_infinite
      (D := K.toSubfield.toAddSubgroup) hdense hproper hinf
  -- Height determines the coefficient of `v`. The two kernel vectors determine the rest.
  let L := ℤ × ℤ × ℤ
  let f : L →+ H :=
    { toFun u := u.1 • v + u.2.1 • k + u.2.2 • l
      map_zero' := by simp [L]
      map_add' u w := by
        change (u.1 + w.1) • v + (u.2.1 + w.2.1) • k + (u.2.2 + w.2.2) • l =
          (u.1 • v + u.2.1 • k + u.2.2 • l) + (w.1 • v + w.2.1 • k + w.2.2 • l)
        simp only [add_zsmul]
        abel }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 ?_
    rintro ⟨i, j, m⟩ he
    change i • v + j • k + m • l = 0 at he
    have hi : i = 0 := by
      have hz := congrArg h he
      simp only [map_add, map_zsmul, hk₀, hl₀, map_zero, zsmul_eq_mul, mul_zero, add_zero] at hz
      exact (mul_eq_zero.1 hz).resolve_right hv
    subst i
    simp only [zero_zsmul, zero_add] at he
    have hk' : (k : ℂ) ≠ 0 := fun hzero ↦ hk (Subtype.ext hzero)
    have hc : (j : ℂ) * (k : ℂ) + (m : ℂ) * (l : ℂ) = 0 := by
      simpa only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero,
        zsmul_eq_mul] using congrArg (fun z : H ↦ (z : ℂ)) he
    have him : (m : ℝ) * ((l : ℂ) / (k : ℂ)).im = 0 := by
      have hz := congrArg (fun z : ℂ ↦ (z / (k : ℂ)).im) hc
      simpa only [add_div, mul_div_assoc, div_self hk', mul_one, Complex.add_im,
        Complex.intCast_im, zero_add, Complex.mul_im, Complex.intCast_re, mul_zero, add_zero,
        zero_mul, zero_div, Complex.zero_im] using hz
    have hm : m = 0 := by exact_mod_cast (mul_eq_zero.1 him).resolve_right hlim
    subst m
    simp only [zero_zsmul, add_zero] at he
    have hj : j = 0 := (IsAddTorsionFree.zsmul_eq_zero_iff_left hk).1 he
    subst j
    rfl
  have hfK (u : L) : (f u : ℂ) ∈ K :=
    K.add_mem (K.add_mem (K.zsmul_mem hvK _) (K.zsmul_mem hkK _)) (K.zsmul_mem hlK _)
  -- The image of `f` and its irrational multiple give independent integer coefficients.
  let g : L × L →+ K :=
    { toFun u := ⟨(f u.1 : ℂ) + (α : ℂ) * (f u.2 : ℂ),
        K.add_mem (hfK u.1) (K.mul_mem hαK (hfK u.2))⟩
      map_zero' := by ext; simp
      map_add' u w := by
        apply Subtype.ext
        change (f (u.1 + w.1) : ℂ) + (α : ℂ) * (f (u.2 + w.2) : ℂ) =
          ((f u.1 : ℂ) + (α : ℂ) * (f u.2 : ℂ)) +
            ((f w.1 : ℂ) + (α : ℂ) * (f w.2 : ℂ))
        simp only [map_add, AddSubgroup.coe_add, mul_add]
        abel }
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun u hu ↦ ?_
    have hz : (f u.1 : ℂ) + (α : ℂ) * (f u.2 : ℂ) = 0 :=
      congrArg (fun z : K ↦ (z : ℂ)) hu
    have hy : f u.2 = 0 := by
      by_contra hne
      apply ne_irrational_smul_of_ne_zero hdense hproper (x := -f u.1) hne hα
      rw [AddSubgroup.coe_neg, Complex.real_smul, neg_eq_iff_add_eq_zero]
      exact hz
    have hx : f u.1 = 0 := by
      apply Subtype.ext
      simpa only [hy, ZeroMemClass.coe_zero, mul_zero, add_zero] using hz
    exact Prod.ext (hf (hx.trans (map_zero f).symm)) (hf (hy.trans (map_zero f).symm))
  let b := Module.Free.chooseBasis ℤ (L × L)
  have hb := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' g.toIntLinearMap (LinearMap.ker_eq_bot_of_injective hg))
  have hdim : Module.finrank ℤ (L × L) = 6 := by
    simp only [L, Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]
  simpa only [← Module.finrank_eq_card_chooseBasisIndex, hdim] using hb.fintype_card_le_finrank

/-- At positive order the rotation factor is a primitive root of that order. -/
theorem isPrimitiveRoot_factor {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (Letter.factor n .a) n := by
  change IsPrimitiveRoot (exp (-(2 * π * I / n))) n
  rw [Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp n hn).inv

/-- The rational degree of the rotation field is Euler's totient of the order. -/
theorem finrank_cyclotomicField_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    Module.finrank ℚ (cyclotomicField n) = n.totient := by
  have hn' := Nat.pos_of_ne_zero hn
  have hq := isPrimitiveRoot_factor hn
  rw [cyclotomicField, IntermediateField.adjoin.finrank (hq.isIntegral hn').tower_top,
    ← cyclotomic_eq_minpoly_rat hq hn', natDegree_cyclotomic]

/-- The sum of a rotation factor and its inverse is irrational when the rotation field
has degree greater than two. -/
theorem irrational_two_mul_re_factor {n : ℕ} (hdegree : 2 < n.totient) :
    Irrational (2 * (Letter.factor n .a).re) := by
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt (hdegree.trans_le n.totient_le)).ne'
  let q := Letter.factor n .a
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hreal : ((2 * q.re : ℝ) : ℂ) = q + q⁻¹ := by
    rw [Complex.inv_eq_conj (Letter.norm_factor n .a), Complex.add_conj]
  -- If the trace is rational, the rotation satisfies a monic quadratic over `ℚ`.
  by_contra hirr
  obtain ⟨t, ht⟩ := exists_rat_of_not_irrational hirr
  have ht' : algebraMap ℚ ℂ t = q + q⁻¹ := (congrArg Complex.ofReal ht.symm).trans hreal
  let P : ℚ[X] := X ^ 2 + (C (-t) * X + C 1)
  have hP : P.Monic := monic_X_pow_add degree_linear_lt
  have hdeg : P.natDegree ≤ 2 := by
    simpa only [P, C_1, one_mul, add_assoc] using
      (natDegree_quadratic_le (a := (1 : ℚ)) (b := -t) (c := 1))
  have hroot : aeval q P = 0 := by
    simp only [P, map_add, map_pow, aeval_X, aeval_C, map_mul, map_neg, map_one,
      ht', neg_mul, add_mul, inv_mul_cancel₀ hq]
    ring
  have hle := (natDegree_le_of_dvd (minpoly.dvd ℚ q hroot) hP.ne_zero).trans hdeg
  rw [← cyclotomic_eq_minpoly_rat (isPrimitiveRoot_factor hn) (Nat.pos_of_ne_zero hn),
    natDegree_cyclotomic] at hle
  exact (not_lt_of_ge hle) hdegree

private theorem exists_irrational_real_mem_cyclotomicField {n : ℕ} (hdegree : 2 < n.totient) :
    ∃ α : ℝ, Irrational α ∧ (α : ℂ) ∈ cyclotomicField n := by
  let q := Letter.factor n .a
  have hq : q ∈ cyclotomicField n := IntermediateField.subset_adjoin _ _ (mem_singleton _)
  refine ⟨2 * q.re, irrational_two_mul_re_factor hdegree, ?_⟩
  rw [← Complex.add_conj, ← Complex.inv_eq_conj (Letter.norm_factor n .a)]
  exact add_mem hq (inv_mem hq)

/-- At orders `5`, `8`, `10`, and `12`, an infinite-range switch walk at any radius visits
infinitely many cosets of every dense complex subgroup with a proper integer height. -/
theorem infinite_coset_range_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Set ℕ))
    (H : AddSubgroup ℂ) (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  classical
  obtain ⟨hn₀, hdegree⟩ : n ≠ 0 ∧ n.totient = 4 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  let K := cyclotomicField n
  have ha (i : ℕ) : a i - a 0 ∈ K := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      have hdiff :=
        CosetWalk.sub_mem_twiceRotationRing_of_switch hn₀ (hcenter i) (hcenter (i + 1)) hk
      simpa only [sub_add_sub_cancel] using K.add_mem
        (mem_cyclotomicField_of_mem_twiceRotationRing hdiff) ih
  intro hfin
  -- A quotient fiber contains infinitely many distinct centres. Translate it by one of them.
  let f (z : range a) : range (fun i ↦ (a i : ℂ ⧸ H)) :=
    ⟨(z : ℂ), by
      obtain ⟨i, hi⟩ := z.2
      exact ⟨i, congrArg (fun w : ℂ ↦ (w : ℂ ⧸ H)) hi⟩⟩
  let : Infinite (range a) := hinf.to_subtype
  let : Finite (range fun i ↦ (a i : ℂ ⧸ H)) := hfin.to_subtype
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber f
  let : Infinite (f ⁻¹' {q}) := hq
  obtain ⟨z₀⟩ := (inferInstance : Nonempty (f ⁻¹' {q}))
  let g (z : f ⁻¹' {q}) : H :=
    ⟨(z.1 : ℂ) - (z₀.1 : ℂ), by
      have hz : f z.1 = q := mem_singleton_iff.1 z.2
      have hz₀ : f z₀.1 = q := mem_singleton_iff.1 z₀.2
      exact QuotientAddGroup.eq_iff_sub_mem.1
        (congrArg Subtype.val (hz.trans hz₀.symm))⟩
  have hg : Function.Injective g := fun _ _ huv ↦
    Subtype.ext (Subtype.ext (sub_left_inj.1 (congrArg (fun x : H ↦ (x : ℂ)) huv)))
  have hs : {z : H | (z : ℂ) ∈ K ∧ ‖(z : ℂ)‖ ≤ 2 * r}.Infinite := by
    refine (infinite_range_of_injective hg).mono ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, hi⟩ := z.1.2
    obtain ⟨j, hj⟩ := z₀.1.2
    refine ⟨?_, ?_⟩
    · change (z.1 : ℂ) - (z₀.1 : ℂ) ∈ K
      simpa only [hi, hj, sub_sub_sub_cancel_right] using K.sub_mem (ha i) (ha j)
    · change ‖(z.1 : ℂ) - (z₀.1 : ℂ)‖ ≤ 2 * r
      rw [← dist_eq_norm, ← hi, ← hj, two_mul]
      exact (dist_triangle (a i) p (a j)).trans (add_le_add (dist_comm p _ ▸ hactive i) (hactive j))
  obtain ⟨α, hα, hαK⟩ := exists_irrational_real_mem_cyclotomicField (n := n) (by simp [hdegree])
  let : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional
      ((isPrimitiveRoot_factor hn₀).isIntegral (Nat.pos_of_ne_zero hn₀)).tower_top
  have hle := six_le_finrank_of_infinite_bounded_intersection hα hαK hdense hproper hs
  rw [finrank_cyclotomicField_of_ne_zero hn₀, hdegree] at hle
  omega

end TDCSG.CriticalRadius
