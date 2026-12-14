/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.EntryCollisionTwo
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Quantitative separation on a fixed character line

Rational weights are those of the public stride spectrum. No positivity of the
individual operators is required. Knowing the character label is essential to
the coefficient estimate because the two potential phases must agree.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.EntryCollision

open StableStride

variable {N : ℕ} [NeZero N] {B C : ZMod N →* End ℂ (Space (ZMod N))}
  (h : Extends B) (g : Extends C) (χ : DirichletCharacter ℂ N) {p : ℕ} {q : ℚ}

/-- The first positive index of disagreement on a given label. -/
structure First (h : Extends B) (g : Extends C) (χ : DirichletCharacter ℂ N) (p : ℕ) : Prop where
  pos : 0 < p
  ne : h.eigen χ p ≠ g.eigen χ p
  before : ∀ n : ℕ, 0 < n → n < p → h.eigen χ n = g.eigen χ n

omit [NeZero N] in
theorem First.symm (f : First h g χ p) : First g h χ p :=
  ⟨f.pos, f.ne.symm, fun n hn hn' ↦ (f.before n hn hn').symm⟩

omit [NeZero N] in
theorem First.prime (f : First h g χ p) : p.Prime := by
  have hp := f.pos
  have hne := f.ne
  have h₂ : 2 ≤ p := by
    by_contra! hn
    rw [show p = 1 by omega, Nat.cast_one, map_one, map_one] at hne
    exact hne rfl
  refine Nat.prime_def_lt.mpr ⟨h₂, ?_⟩
  rintro m hm ⟨k, hk⟩
  have hm' : 0 < m := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq k hk.symm) hp
  have hk' : 0 < k := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq m hk.symm) hp
  by_contra hbad
  have hkp : k < p := by
    rw [hk]
    exact lt_mul_of_one_lt_left hk' (by omega)
  apply hne
  rw [hk, Nat.cast_mul, map_mul, map_mul, f.before m hm' hm, f.before k hk' hkp]

omit [NeZero N] in
theorem First.dvd (f : First h g χ p) : p ∣ N := by
  by_contra hp
  have hu := (ZMod.isUnit_iff_coprime p N).mpr
    ((f.prime h g χ).coprime_iff_not_dvd.mpr hp)
  exact f.ne ((h.eigen_unit χ hu.unit).trans (g.eigen_unit χ hu.unit).symm)

omit [NeZero N] in
theorem First.next (f : First h g χ p) (hne : p ≠ 2) :
    h.eigen χ (↑(p + 1 : ℕ)) = g.eigen χ (↑(p + 1 : ℕ)) := by
  have h₂ := (f.prime h g χ).two_le
  obtain ⟨m, hm⟩ := (f.prime h g χ).odd_of_ne_two hne
  rw [show p + 1 = 2 * (m + 1) by omega, Nat.cast_mul, map_mul, map_mul,
    f.before 2 (by decide) (by omega), f.before (m + 1) (by omega) (by omega)]

private theorem alternatives (n : ZMod N) :
    h.eigen χ n = 0 ∨ g.eigen χ n = 0 ∨ h.eigen χ n = g.eigen χ n := by
  by_cases a : h.eigen χ n = 0
  · exact .inl a
  by_cases b : g.eigen χ n = 0
  · exact .inr (.inl b)
  exact .inr (.inr ((h.eigen_eq χ n a).trans (g.eigen_eq χ n b).symm))

private theorem norm_one_of_ne (n : ZMod N) (hn : h.eigen χ n ≠ 0) :
    ‖h.eigen χ n‖ = 1 := by
  rw [h.eigen_eq χ n hn, coefficient, ite_eq_left (h.survives χ n hn)]
  exact χ.unit_norm_eq_one _

private theorem norm_eigen (n : ZMod N) : ‖h.eigen χ n‖ ≤ 1 := by
  by_cases a : h.eigen χ n = 0
  · simp [a]
  exact (norm_one_of_ne h χ n a).le

private theorem norm_diff (n : ZMod N) : ‖h.eigen χ n - g.eigen χ n‖ ≤ 1 := by
  rcases alternatives h g χ n with a | a | a
  · simpa [a] using norm_eigen g χ n
  · simpa [a] using norm_eigen h χ n
  simp [a]

private theorem remainder_bound (f : First h g χ p) (hq : 0 < (q : ℝ))
    (hq' : (q : ℝ) ≤ 1 / 2) (k : ℕ) :
    ‖h.reading q χ - g.reading q χ - (∑ i ∈ range k,
      (h.eigen χ (↑(i + p : ℕ)) - g.eigen χ (↑(i + p : ℕ))) * (q : ℂ) ^ i) *
      (q : ℂ) ^ p‖ ≤ 2 * (q : ℝ) ^ (k + p) := by
  have hp := f.pos
  have he : ‖(q : ℂ)‖ = (q : ℝ) := (Complex.norm_ratCast q).trans (abs_of_pos hq)
  have hl : ‖(q : ℂ)‖ < 1 := by rw [he]; linarith
  let c (i : ℕ) := h.eigen χ i - g.eigen χ i
  have hs : HasSum (fun i : ℕ ↦ c (i + 1) * (q : ℂ) ^ (i + 1))
      (h.reading q χ - g.reading q χ) := by
    exact ((ThermalCover.hasSum_kernel (h.eigen χ) hl).sub
      (ThermalCover.hasSum_kernel (g.eigen χ) hl)).congr_fun fun i ↦ sub_mul ..
  have ht := (hasSum_nat_add_iff' (p - 1)).mpr hs
  have hz : ∑ i ∈ range (p - 1), c (i + 1) * (q : ℂ) ^ (i + 1) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    simp only [c, f.before (i + 1) (by omega) (by omega), sub_self, zero_mul]
  rw [hz, sub_zero] at ht
  simp only [show ∀ i, i + (p - 1) + 1 = i + p by intro i; omega] at ht
  have hu := (hasSum_nat_add_iff' k).mpr ht
  have hs' : (∑ i ∈ range k, c (i + p) * (q : ℂ) ^ (i + p)) =
      (∑ i ∈ range k, c (i + p) * (q : ℂ) ^ i) * (q : ℂ) ^ p := by
    simp only [pow_add, sum_mul, mul_assoc]
  rw [hs'] at hu
  have hv := (hasSum_geometric_of_lt_one hq.le (show (q : ℝ) < 1 by linarith)).mul_right
    ((q : ℝ) ^ (k + p))
  have hb : (1 - (q : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  refine le_trans (hu.norm_le_of_bounded hv ?_)
    (mul_le_mul_of_nonneg_right hb (by positivity))
  intro i
  rw [norm_mul, norm_pow, he, add_assoc i, ← pow_add]
  exact mul_le_of_le_one_left (by positivity) (norm_diff h g χ _)

private theorem two_bound (f : First h g χ 2) (hq : 0 < (q : ℝ))
    (hq' : (q : ℝ) ≤ 1 / 2) (hg : g.eigen χ (↑(2 : ℕ)) = 0) :
    (q : ℝ) ^ 2 / 16 ≤ ‖h.reading q χ - g.reading q χ‖ := by
  let A (i : ℕ) := h.eigen χ i
  let D (i : ℕ) := g.eigen χ i
  have hz : ‖A 2‖ = 1 := norm_one_of_ne h χ _ (hg ▸ f.ne)
  have hg' : D 2 = 0 := hg
  have h₄ : A 4 = A 2 ^ 2 := by
    unfold A
    rw [show 4 = 2 ^ 2 by decide, Nat.cast_pow, map_pow]
  have h₆ : A 6 = A 2 * A 3 := by
    unfold A
    rw [show 6 = 2 * 3 by decide, Nat.cast_mul, map_mul]
  have d₄ : D 4 = 0 := by
    unfold D
    rw [show 4 = 2 ^ 2 by decide, Nat.cast_pow, map_pow, hg]
    norm_num
  have d₆ : D 6 = 0 := by
    unfold D
    rw [show 6 = 2 * 3 by decide, Nat.cast_mul, map_mul, hg, zero_mul]
  let S := ∑ i ∈ range 5, (A (i + 2) - D (i + 2)) * (q : ℂ) ^ i
  have hS : 1 / 8 ≤ ‖S‖ := by
    have ha : ‖A 3‖ ≤ 1 := norm_eigen h χ _
    have hb : ‖D 3‖ ≤ 1 := norm_eigen g χ _
    have hab : A 3 = 0 ∨ D 3 = 0 ∨ A 3 = D 3 := alternatives h g χ _
    have hc : ‖A 5 - D 5‖ ≤ 1 := norm_diff h g χ _
    have t := two_prefix hq.le hq' hz ha hb hab hc
    simp only [Complex.ofReal_ratCast] at t
    unfold S
    simp only [sum_range_succ, sum_range_zero]
    change 1 / 8 ≤ ‖0 + (A 2 - D 2) * (q : ℂ) ^ 0 + (A 3 - D 3) * (q : ℂ) ^ 1 +
      (A 4 - D 4) * (q : ℂ) ^ 2 + (A 5 - D 5) * (q : ℂ) ^ 3 + (A 6 - D 6) * (q : ℂ) ^ 4‖
    simpa only [zero_add, pow_zero, pow_one, mul_one, hg', h₄, h₆, d₄, d₆, sub_zero] using t
  have ht := remainder_bound h g χ f hq hq' 5
  have hb := norm_sub_norm_le (S * (q : ℂ) ^ 2) (h.reading q χ - g.reading q χ)
  rw [norm_sub_rev (S * _) _, norm_mul, norm_pow, Complex.norm_ratCast, abs_of_pos hq] at hb
  have hp := pow_le_pow_left₀ hq.le hq' 5
  rw [pow_add] at ht
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (q : ℝ)),
    mul_le_mul_of_nonneg_right hS (sq_nonneg (q : ℝ))]

/-- The gap is measured on one *paired* label, prior to any relabelling of the spectrum. -/
theorem paired_gap (f : First h g χ p) (hq : 0 < q) (hq' : q ≤ 1 / 2) :
    (q : ℝ) ^ p / 16 ≤ ‖h.reading q χ - g.reading q χ‖ ∧
      ‖h.reading q χ - g.reading q χ‖ ≤ 2 * (q : ℝ) ^ p := by
  have h₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have h₁ : (q : ℝ) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num)] at hq' ⊢
    exact_mod_cast hq'
  refine ⟨?_, by simpa using remainder_bound h g χ f h₀ h₁ 0⟩
  by_cases he : p = 2
  · subst p
    rcases alternatives h g χ (↑(2 : ℕ)) with ha | ha | ha
    · rw [norm_sub_rev]
      exact two_bound g h χ (f.symm h g χ) h₀ h₁ ha
    · exact two_bound h g χ f h₀ h₁ ha
    exact (f.ne ha).elim
  have hn : ‖h.eigen χ (↑p) - g.eigen χ (↑p)‖ = 1 := by
    rcases alternatives h g χ (↑p) with ha | ha | ha
    · rw [ha, zero_sub, norm_neg]
      exact norm_one_of_ne g χ _ (fun hb ↦ f.ne (ha.trans hb.symm))
    · rw [ha, sub_zero]
      exact norm_one_of_ne h χ _ (fun hb ↦ f.ne (hb.trans ha.symm))
    exact (f.ne ha).elim
  have ht := remainder_bound h g χ f h₀ h₁ 2
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one,
    show 1 + p = p + 1 by omega, f.next h g χ he, sub_self, zero_mul, add_zero] at ht
  have hb := norm_sub_norm_le ((h.eigen χ (↑p) - g.eigen χ (↑p)) * (q : ℂ) ^ p)
    (h.reading q χ - g.reading q χ)
  rw [norm_sub_rev (_ * _) _, norm_mul, hn, one_mul, norm_pow, Complex.norm_ratCast,
    abs_of_pos h₀] at hb
  rw [pow_add] at ht
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ 2)
    (pow_nonneg h₀.le p), pow_nonneg h₀.le p]

end TDCSG.Continuation.EntryCollision
