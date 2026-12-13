/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Degree bounds from critical contacts and line obstructions

Three contacts give a squared radius in the rotation field. In the line case, two
opposing pairs can give an affine formula for the imaginary part of the phase in terms
of the squared radius. Eliminating the phase bounds the degree of the squared radius
over the rotation field by two. A nonreal rotation generator also bounds the rational
degree of the radius by twice the degree of the rotation field. These bounds apply to the
least radius for any fixed finite coset cover admitting a proper integer height.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius

private theorem exists_quadratic_eq_zero_of_mem {K : IntermediateField ℚ ℂ} {t : ℂ}
    (ht : t ∈ K) : ∃ b ∈ K, ∃ c ∈ K, t ^ 2 + b * t + c = 0 :=
  ⟨-t, K.neg_mem ht, 0, K.zero_mem, by ring⟩

private theorem sq_mem_of_three_contacts {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {p a b c : ℂ} {r : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : dist p a = r) (hdb : dist p b = r) (hdc : dist p c = r) : (r : ℂ) ^ 2 ∈ K := by
  have hsphere {z : ℂ} (hz : dist p z = r) : z ∈ sphere p r :=
    mem_sphere.2 ((dist_comm _ _).trans hz)
  have hp := center_mem_of_three_points hconj ha hb hc hab hac hbc
    (hsphere hda) (hsphere hdb) (hsphere hdc)
  rw [← hda]
  exact ofReal_dist_sq_mem hconj hp ha

private theorem exists_quadratic_eq_zero_of_contact_eqs {K : IntermediateField ℚ ℂ}
    {t u m n A B C D : ℂ} (hm : m ∈ K) (hn : n ∈ K) (hmn : m ≠ n)
    (hAK : A ∈ K) (hA : A ≠ 0) (hB : B ∈ K) (hC : C ∈ K) (hD : D ∈ K)
    (h₁ : (u - m) ^ 2 = -A * (t - B)) (h₂ : (u - n) ^ 2 = -C * (t - D)) :
    ∃ b ∈ K, ∃ c ∈ K, t ^ 2 + b * t + c = 0 := by
  let s : ℂ := 2 * (n - m)
  let α : ℂ := (C - A) / s
  let β : ℂ := (A * B - C * D - m ^ 2 + n ^ 2) / s - m
  have htwo : (2 : ℂ) ∈ K := natCast_mem _ 2
  have hsK : s ∈ K := K.mul_mem htwo (K.sub_mem hn hm)
  have hs : s ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.2 hmn.symm)
  have hαK : α ∈ K := K.div_mem (K.sub_mem hC hAK) hsK
  have hβ : β ∈ K := K.sub_mem (K.div_mem
    (K.add_mem (K.sub_mem (K.sub_mem (K.mul_mem hAK hB) (K.mul_mem hC hD))
      (K.pow_mem hm 2)) (K.pow_mem hn 2)) hsK) hm
  have hu : u - m = α * t + β := by
    have heq : u = ((C - A) * t + (A * B - C * D - m ^ 2 + n ^ 2)) / s := by
      apply (eq_div_iff hs).2
      dsimp only [s]
      linear_combination h₁ - h₂
    rw [heq, add_div, mul_div_right_comm]
    dsimp only [α, β]
    ring
  rw [hu] at h₁
  by_cases hα : α = 0
  · rw [hα, zero_mul, zero_add] at h₁
    have ht : t = (A * B - β ^ 2) / A := (eq_div_iff hA).2 (by linear_combination h₁)
    rw [ht]
    exact exists_quadratic_eq_zero_of_mem
      (K.div_mem (K.sub_mem (K.mul_mem hAK hB) (K.pow_mem hβ 2)) hAK)
  let b : ℂ := 2 * α * β + A
  let c : ℂ := β ^ 2 - A * B
  have hb : b ∈ K := K.add_mem (K.mul_mem (K.mul_mem htwo hαK) hβ) hAK
  have hc : c ∈ K := K.sub_mem (K.pow_mem hβ 2) (K.mul_mem hAK hB)
  refine ⟨b / α ^ 2, K.div_mem hb (K.pow_mem hαK 2),
    c / α ^ 2, K.div_mem hc (K.pow_mem hαK 2), ?_⟩
  have hquad : α ^ 2 * t ^ 2 + b * t + c = 0 := by
    dsimp only [b, c]
    linear_combination h₁
  calc
    t ^ 2 + b / α ^ 2 * t + c / α ^ 2 = (α ^ 2 * t ^ 2 + b * t + c) / α ^ 2 := by
      field_simp
    _ = 0 := by rw [hquad, zero_div]

private theorem exists_quadratic_sq_of_not_movable {K : IntermediateField ℚ ℂ}
    (hconj : ∀ ⦃z⦄, z ∈ K → conj z ∈ K) {S : Set ℂ} (hS : S ⊆ K) {y r : ℝ}
    (hmove : ¬ ∃ d : ℝ, Movable S y r d) :
    ∃ b ∈ K, ∃ c ∈ K, ((r : ℂ) ^ 2) ^ 2 + b * (r : ℂ) ^ 2 + c = 0 := by
  rcases exists_three_contacts_or_opposing_pairs_of_not_movable hmove with h | ⟨h₁, h₂⟩
  · obtain ⟨x, a, b, c, ha, hb, hc, hab, hac, hbc, hda, hdb, hdc⟩ := h
    exact exists_quadratic_eq_zero_of_mem
      (sq_mem_of_three_contacts hconj (hS ha) (hS hb) (hS hc) hab hac hbc hda hdb hdc)
  obtain ⟨x, a, b, ha, hb, hax, hxb, hda, hdb, hy₁⟩ := h₁
  obtain ⟨v, c, d, hc, hd, hcv, hvd, hdc, hdd, hy₂⟩ := h₂
  obtain ⟨A, hAK, hA, B, hB, heq₁⟩ :=
    exists_sq_sub_midpoint_im_mul_I_eq hconj (hS ha) (hS hb) (hax.trans hxb).ne hda hdb
  obtain ⟨C, hC, _, D, hD, heq₂⟩ :=
    exists_sq_sub_midpoint_im_mul_I_eq hconj (hS hc) (hS hd) (hcv.trans hvd).ne hdc hdd
  let M : ℝ := (a.im + b.im) / 2
  let N : ℝ := (c.im + d.im) / 2
  by_cases hMN : M = N
  · have hy : y = M := le_antisymm (hMN ▸ hy₂) hy₁
    change ((y : ℂ) * I - (M : ℂ) * I) ^ 2 = -A * ((r : ℂ) ^ 2 - B) at heq₁
    rw [hy, sub_self, zero_pow (by decide)] at heq₁
    have ht : (r : ℂ) ^ 2 = B :=
      sub_eq_zero.1 ((mul_eq_zero.1 heq₁.symm).resolve_left (neg_ne_zero.2 hA))
    exact exists_quadratic_eq_zero_of_mem (ht ▸ hB)
  have hmn : (M : ℂ) * I ≠ (N : ℂ) * I := fun h ↦
    hMN (ofReal_injective (mul_right_cancel₀ I_ne_zero h))
  exact exists_quadratic_eq_zero_of_contact_eqs
    (ofReal_midpoint_im_mul_I_mem hconj (hS ha) (hS hb))
    (ofReal_midpoint_im_mul_I_mem hconj (hS hc) (hS hd)) hmn hAK hA hB hC hD heq₁ heq₂

/-- Three contacts from the integral rotation ring place the squared radius in the
rotation field. -/
theorem sq_mem_cyclotomicField_of_rotation_contacts {n : ℕ} {r : ℝ} {q b d : ℂ}
    (hb : b ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ))
    (hd : d ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ))
    (hb₀ : b ≠ 0) (hd₀ : d ≠ 0) (hbd : b ≠ d)
    (hq : ‖q‖ = r) (hqb : ‖q - 2 * b‖ = r) (hqd : ‖q - 2 * d‖ = r) :
    (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  let K := cyclotomicField n
  have hconj : ∀ ⦃z : ℂ⦄, z ∈ K → conj z ∈ K := fun _ hz ↦ conj_mem_cyclotomicField hz
  have hdouble {z : ℂ} (hz : z ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ)) :
      2 * z ∈ K := mem_cyclotomicField_of_mem_twiceRotationRing ⟨z, hz, rfl⟩
  exact sq_mem_of_three_contacts hconj K.zero_mem (hdouble hb) (hdouble hd)
    (by simpa [mul_eq_zero] using hb₀) (by simpa [mul_eq_zero] using hd₀)
    (fun he ↦ hbd (mul_left_cancel₀ (by norm_num) he))
    (by simpa using hq) (by simpa only [dist_eq_norm] using hqb)
    (by simpa only [dist_eq_norm] using hqd)

/-- An obstruction to moving a rescaled phase line gives a monic quadratic over the
rotation field for the square of the original radius. -/
theorem exists_quadratic_sq_of_not_movable_twiceRotationRing {n : ℕ} {r y : ℝ} {w : ℂ}
    (hwD : w ∈ twiceRotationRing n) (hw : w ≠ 0)
    (hy : ¬ ∃ d : ℝ, Movable ((fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ))
      y (r / ‖w‖) d) :
    ∃ b ∈ cyclotomicField n, ∃ c ∈ cyclotomicField n,
      ((r : ℂ) ^ 2) ^ 2 + b * (r : ℂ) ^ 2 + c = 0 := by
  let K := cyclotomicField n
  have hconj : ∀ ⦃z : ℂ⦄, z ∈ K → conj z ∈ K := fun _ hz ↦ conj_mem_cyclotomicField hz
  have hwK : w ∈ K := mem_cyclotomicField_of_mem_twiceRotationRing hwD
  have hS : (fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ) ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact K.div_mem (mem_cyclotomicField_of_mem_twiceRotationRing hz) hwK
  obtain ⟨b, hb, c, hc, heq⟩ := exists_quadratic_sq_of_not_movable hconj hS hy
  let s : ℂ := (‖w‖ : ℂ) ^ 2
  let t : ℂ := ((r / ‖w‖ : ℝ) : ℂ) ^ 2
  have hs : s ∈ K := ofReal_norm_sq_mem hconj hwK
  have hscale : (r : ℂ) ^ 2 = t * s := by
    dsimp only [t, s]
    rw [ofReal_div, ← mul_pow, div_mul_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]
  refine ⟨b * s, K.mul_mem hb hs, c * s ^ 2, K.mul_mem hc (K.pow_mem hs 2), ?_⟩
  change t ^ 2 + b * t + c = 0 at heq
  rw [hscale]
  calc
    (t * s) ^ 2 + (b * s) * (t * s) + c * s ^ 2 = (t ^ 2 + b * t + c) * s ^ 2 := by
      rw [add_mul, add_mul, mul_pow, mul_mul_mul_comm b s t s, ← pow_two]
    _ = 0 := by rw [heq, zero_mul]

/-- With a dense subgroup, the least radius for the fixed cosets has its square in the
rotation field. -/
theorem sq_mem_cyclotomicField_of_isLeast_cosetWalkRadii {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} (hr : IsLeast (cosetWalkRadii n A H) r) : (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ :=
    exists_three_contacts_of_isLeast_cosetWalkRadii hn h hdense hproper hr
  exact sq_mem_cyclotomicField_of_rotation_contacts hb hd hb₀ hd₀ hbd hq hqb hqd

/-- The least radius for a prescribed finite coset cover has its square satisfying a
monic quadratic over the rotation field. -/
theorem exists_quadratic_sq_of_isLeast_cosetWalkRadii {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} (hr : IsLeast (cosetWalkRadii n A H) r) :
    ∃ b ∈ cyclotomicField n, ∃ c ∈ cyclotomicField n,
      ((r : ℂ) ^ 2) ^ 2 + b * (r : ℂ) ^ 2 + c = 0 := by
  by_cases hdense : Dense (H : Set ℂ)
  · exact exists_quadratic_eq_zero_of_mem
      (sq_mem_cyclotomicField_of_isLeast_cosetWalkRadii hn h hdense hproper hr)
  obtain ⟨w, hwD, hw, y, hy⟩ :=
    exists_not_movable_of_isLeast_cosetWalkRadii hn h hdense hproper hr
  exact exists_quadratic_sq_of_not_movable_twiceRotationRing hwD hw hy

/-- A bounded transverse cover of an infinite switch walk at the critical radius yields
a monic quadratic for the squared critical radius over the rotation field. -/
theorem exists_quadratic_criticalRadius_sq_of_bounded_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ b ∈ cyclotomicField n, ∃ c ∈ cyclotomicField n,
      ((criticalRadius n : ℂ) ^ 2) ^ 2 + b * (criticalRadius n : ℂ) ^ 2 + c = 0 := by
  rcases exists_three_contacts_or_not_movable_of_bounded_transverse_walk hn A H h w B hproper
      hinf hcoset hcenter hactive hstep with
    ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ | ⟨w, hwD, hw, y, hy⟩
  · exact exists_quadratic_eq_zero_of_mem
      (sq_mem_cyclotomicField_of_rotation_contacts hb hd hb₀ hd₀ hbd hq hqb hqd)
  exact exists_quadratic_sq_of_not_movable_twiceRotationRing hwD hw hy

/-- A finite coset cover of an infinite switch walk at the critical radius yields
a monic quadratic for the squared critical radius over the rotation field, provided
the covering subgroup has a proper integer height. -/
theorem exists_quadratic_criticalRadius_sq_of_finite_coset_cover {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ b ∈ cyclotomicField n, ∃ c ∈ cyclotomicField n,
      ((criticalRadius n : ℂ) ^ 2) ^ 2 + b * (criticalRadius n : ℂ) ^ 2 + c = 0 :=
  exists_quadratic_sq_of_isLeast_cosetWalkRadii hn h hproper
    (isLeast_cosetWalkRadii_of_mem_criticalRadius hn h hproper
      (A := A) ⟨p, a, c, hinf, hcoset, hcenter, hactive, hstep⟩)

private theorem isIntegral_and_natDegree_minpoly_le_two_of_quadratic {K : IntermediateField ℚ ℂ}
    {t b c : ℂ} (hb : b ∈ K) (hc : c ∈ K) (heq : t ^ 2 + b * t + c = 0) :
    IsIntegral K t ∧ (minpoly K t).natDegree ≤ 2 := by
  let p : K[X] := X ^ 2 + (C (⟨b, hb⟩ : K) * X + C (⟨c, hc⟩ : K))
  have hp : p.Monic := monic_X_pow_add degree_linear_lt
  have hdeg : p.natDegree ≤ 2 := by
    simpa only [p, C_1, one_mul, add_assoc] using
      (natDegree_quadratic_le (a := (1 : K)) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩))
  have hroot : aeval t p = 0 := by
    simpa only [p, map_add, map_mul, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply,
      add_assoc] using heq
  exact ⟨⟨p, hp, hroot⟩, (natDegree_le_of_dvd (minpoly.dvd K t hroot) hp.ne_zero).trans hdeg⟩

/-- The squared least radius is integral of degree at most two over the rotation field. -/
theorem isIntegral_and_natDegree_minpoly_sq_le_two_of_isLeast_cosetWalkRadii
    {n : ℕ} (hn : n ≠ 0) {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} (hr : IsLeast (cosetWalkRadii n A H) r) :
    IsIntegral (cyclotomicField n) ((r : ℂ) ^ 2) ∧
      (minpoly (cyclotomicField n) ((r : ℂ) ^ 2)).natDegree ≤ 2 := by
  obtain ⟨b, hb, c, hc, heq⟩ := exists_quadratic_sq_of_isLeast_cosetWalkRadii hn h hproper hr
  exact isIntegral_and_natDegree_minpoly_le_two_of_quadratic hb hc heq

/-- Under a bounded transverse cover, the squared critical radius is integral over
the rotation field and its minimal polynomial has degree at most two. -/
theorem isIntegral_and_natDegree_minpoly_criticalRadius_sq_le_two_of_bounded_transverse_walk
    {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    {k : ℕ} (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    IsIntegral (cyclotomicField n) ((criticalRadius n : ℂ) ^ 2) ∧
      (minpoly (cyclotomicField n) ((criticalRadius n : ℂ) ^ 2)).natDegree ≤ 2 := by
  obtain ⟨b, hb, c, hc, heq⟩ := exists_quadratic_criticalRadius_sq_of_bounded_transverse_walk
    hn A H h w B hproper hinf hcoset hcenter hactive hstep
  exact isIntegral_and_natDegree_minpoly_le_two_of_quadratic hb hc heq

/-- Under a finite coset cover with proper integer height, the squared critical radius is
integral over the rotation field and its minimal polynomial has degree at most two. -/
theorem isIntegral_and_natDegree_minpoly_criticalRadius_sq_le_two_of_finite_coset_cover
    {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    IsIntegral (cyclotomicField n) ((criticalRadius n : ℂ) ^ 2) ∧
      (minpoly (cyclotomicField n) ((criticalRadius n : ℂ) ^ 2)).natDegree ≤ 2 :=
  isIntegral_and_natDegree_minpoly_sq_le_two_of_isLeast_cosetWalkRadii hn h hproper
    (isLeast_cosetWalkRadii_of_mem_criticalRadius hn h hproper
      (A := A) ⟨p, a, c, hinf, hcoset, hcenter, hactive, hstep⟩)

private theorem finiteDimensional_and_finrank_adjoin_le {n d : ℕ} {x : ℝ}
    (hs : IsIntegral (cyclotomicField n) ((x : ℂ) ^ 2))
    (hdeg : (minpoly (cyclotomicField n) ((x : ℂ) ^ 2)).natDegree ≤ d) :
    let E := (IntermediateField.adjoin (cyclotomicField n)
      {(x : ℂ)}).restrictScalars ℚ
    FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ d * 2 * Module.finrank ℚ (cyclotomicField n) := by
  let K := cyclotomicField n
  let r : ℂ := x
  let q : K[X] := (minpoly K (r ^ 2)).comp (X ^ 2)
  have hq : q.Monic := (minpoly.monic hs).comp (monic_X_pow 2) (by simp)
  have hqdeg : q.natDegree ≤ d * 2 := by
    dsimp only [q]
    rw [natDegree_comp, natDegree_X_pow]
    exact Nat.mul_le_mul_right 2 hdeg
  have hroot : aeval r q = 0 := by
    dsimp only [q]
    rw [aeval_comp, map_pow, aeval_X, minpoly.aeval]
  have hr : IsIntegral K r := ⟨q, hq, hroot⟩
  let E := IntermediateField.adjoin K {r}
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hr
  have hfactor : Letter.factor n .a ∈ K := IntermediateField.subset_adjoin ℚ _ (mem_singleton _)
  let : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional
      (isAlgebraic_of_mem_cyclotomicField hfactor).isIntegral
  change FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ d * 2 * Module.finrank ℚ K
  refine ⟨FiniteDimensional.trans ℚ K E, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ K E, IntermediateField.adjoin.finrank hr, mul_comm]
  exact Nat.mul_le_mul_right _
    ((natDegree_le_of_dvd (minpoly.dvd K r hroot) hq.ne_zero).trans hqdeg)

private theorem natDegree_minpoly_real_eq_finrank_adjoin {x : ℝ}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (hr : (x : ℂ) ∈ E) :
    (minpoly ℚ x).natDegree =
      Module.finrank ℚ (IntermediateField.adjoin ℚ {(x : ℂ)}) := by
  let g : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
  let z : E := ⟨(x : ℂ), hr⟩
  have hx : IsIntegral ℚ (x : ℂ) := (IsIntegral.of_finite ℚ z).map E.val
  rw [IntermediateField.adjoin.finrank hx, ← minpoly.algHom_eq g g.injective]
  rfl

/-- The rotation factor is nonreal at orders greater than two. -/
theorem im_factor_a_ne_zero {n : ℕ} (hn : 2 < n) : (Letter.factor n .a).im ≠ 0 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_two.trans hn'
  have hθ : 2 * π / (n : ℝ) < π := by
    apply (div_lt_iff₀ hn₀).2
    rw [mul_comm 2]
    exact mul_lt_mul_of_pos_left hn' Real.pi_pos
  have hangle : -(2 * π * I / n : ℂ) = (↑(-(2 * π / n : ℝ)) : ℂ) * I := by
    push_cast
    ring
  rw [Letter.factor, hangle, exp_ofReal_mul_I_im, Real.sin_neg, neg_ne_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) hθ).ne'

/-- A bounded transverse cover bounds the degree of the critical radius over the rationals
by four times the degree of the rotation field. -/
theorem natDegree_minpoly_criticalRadius_le_four_mul_finrank_of_bounded_transverse_walk
    {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    {k : ℕ} (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    (minpoly ℚ (criticalRadius n)).natDegree ≤ 4 * Module.finrank ℚ (cyclotomicField n) := by
  obtain ⟨hs, hdeg⟩ :=
    isIntegral_and_natDegree_minpoly_criticalRadius_sq_le_two_of_bounded_transverse_walk
      hn A H h w B hproper hinf hcoset hcenter hactive hstep
  let K := cyclotomicField n
  let r : ℂ := criticalRadius n
  let E := (IntermediateField.adjoin K {r}).restrictScalars ℚ
  let S := IntermediateField.adjoin ℚ {r}
  obtain ⟨hfinite, hbound⟩ :=
    finiteDimensional_and_finrank_adjoin_le hs hdeg
  let : FiniteDimensional ℚ E := hfinite
  have hr : r ∈ E := IntermediateField.subset_adjoin K _ (mem_singleton _)
  have hSE : S ≤ E := IntermediateField.adjoin_le_iff.2 (singleton_subset_iff.2 hr)
  rw [natDegree_minpoly_real_eq_finrank_adjoin hr]
  exact (IntermediateField.finrank_le_of_le_right hSE).trans hbound

/-- For a nonreal rotation generator, the real radius has rational degree at most
the degree of its square over the rotation field times the degree of that field. -/
theorem natDegree_minpoly_le_mul_finrank_of_sq {n d : ℕ} (hn : 2 < n) {x : ℝ}
    (hs : IsIntegral (cyclotomicField n) ((x : ℂ) ^ 2))
    (hdeg : (minpoly (cyclotomicField n) ((x : ℂ) ^ 2)).natDegree ≤ d) :
    (minpoly ℚ x).natDegree ≤ d * Module.finrank ℚ (cyclotomicField n) := by
  let K := cyclotomicField n
  let r : ℂ := x
  let E := (IntermediateField.adjoin K {r}).restrictScalars ℚ
  let S := IntermediateField.adjoin ℚ {r}
  obtain ⟨hfinite, hbound⟩ :=
    finiteDimensional_and_finrank_adjoin_le hs hdeg
  let : FiniteDimensional ℚ E := hfinite
  have hr : r ∈ E := IntermediateField.subset_adjoin K _ (mem_singleton _)
  have hSE : S ≤ E := IntermediateField.adjoin_le_iff.2 (singleton_subset_iff.2 hr)
  rw [natDegree_minpoly_real_eq_finrank_adjoin hr]
  let g : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
  have hSreal : S ≤ g.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (singleton_subset_iff.2 ⟨x, rfl⟩)
  have hne : S ≠ E := by
    intro h
    have hfactor : Letter.factor n .a ∈ K := IntermediateField.subset_adjoin ℚ _ (mem_singleton _)
    have hq : Letter.factor n .a ∈ E :=
      (IntermediateField.adjoin K {r}).algebraMap_mem (⟨_, hfactor⟩ : K)
    obtain ⟨x, hx⟩ := hSreal (h ▸ hq)
    exact im_factor_a_ne_zero hn (by rw [← hx]; exact ofReal_im x)
  obtain ⟨m, hd⟩ := IntermediateField.finrank_dvd_of_le_right hSE
  have hd₀ : m ≠ 0 := by
    rintro rfl
    exact Module.finrank_pos.ne' (by simpa using hd)
  have hd₁ : m ≠ 1 := by
    rintro rfl
    exact hne (IntermediateField.eq_of_le_of_finrank_eq hSE (by simpa using hd.symm))
  have hdouble : 2 * Module.finrank ℚ S ≤ Module.finrank ℚ E := by
    rw [hd, mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  change Module.finrank ℚ E ≤ d * 2 * Module.finrank ℚ K at hbound
  rw [mul_comm d 2, mul_assoc] at hbound
  exact Nat.le_of_mul_le_mul_left (hdouble.trans hbound) (by decide)

/-- If the squared radius lies in the rotation field, the rational degree of the radius
is at most the degree of that field. -/
theorem natDegree_minpoly_le_finrank_of_sq_mem_cyclotomicField {n : ℕ} (hn : 2 < n)
    {r : ℝ} (hr : (r : ℂ) ^ 2 ∈ cyclotomicField n) :
    (minpoly ℚ r).natDegree ≤ Module.finrank ℚ (cyclotomicField n) := by
  let a : cyclotomicField n := ⟨_, hr⟩
  have hint : IsIntegral (cyclotomicField n) ((r : ℂ) ^ 2) := isIntegral_algebraMap (x := a)
  have hdeg : (minpoly (cyclotomicField n) ((r : ℂ) ^ 2)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨a, rfl⟩
  simpa only [one_mul] using natDegree_minpoly_le_mul_finrank_of_sq hn hint hdeg.le

/-- For rotation orders greater than two, a bounded transverse cover bounds the degree
of the critical radius over the rationals by twice the degree of the rotation field. -/
theorem natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_bounded_transverse_walk
    {n : ℕ} (hn : 2 < n) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    {k : ℕ} (w : H →+ (Fin k → ℝ)) (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    (minpoly ℚ (criticalRadius n)).natDegree ≤ 2 * Module.finrank ℚ (cyclotomicField n) := by
  obtain ⟨hs, hdeg⟩ :=
    isIntegral_and_natDegree_minpoly_criticalRadius_sq_le_two_of_bounded_transverse_walk
      (by omega) A H h w B hproper hinf hcoset hcenter hactive hstep
  exact natDegree_minpoly_le_mul_finrank_of_sq hn hs hdeg

/-- A finite coset cover with proper integer height bounds the degree of the critical
radius over the rationals by four times the degree of the rotation field. -/
theorem natDegree_minpoly_criticalRadius_le_four_mul_finrank_of_finite_coset_cover
    {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (minpoly ℚ (criticalRadius n)).natDegree ≤ 4 * Module.finrank ℚ (cyclotomicField n) := by
  exact natDegree_minpoly_criticalRadius_le_four_mul_finrank_of_bounded_transverse_walk
    hn A H h (0 : H →+ (Fin 0 → ℝ)) 0
    (fun L R ↦ (hproper L R).subset fun _ hz ↦ ⟨hz.1, hz.2.1⟩) hinf
    (by simpa only [AddMonoidHom.zero_apply, norm_zero, le_refl, and_true] using hcoset)
    hcenter hactive hstep

end TDCSG.CriticalRadius
