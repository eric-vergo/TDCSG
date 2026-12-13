/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.ClockWords
public import TDCSG.Suspension.Torus
import Mathlib.Tactic.FieldSimp

/-!
# First returns in letter time
-/

@[expose] public section

namespace TDCSG.Suspension

open Set

noncomputable section

/-- A time unit counts a letter, with mean return time `a + b * τ`. -/
def letterFlow (a b τ t : ℝ) (p : Torus) : Torus :=
  flow τ (t / (a + b * τ)) p

/-- Sheared section parametrized by the half-open interval. -/
def letterSection (a b τ x : ℝ) : Torus :=
  letterFlow a b τ (-(b * x)) (↑x, 0)

variable {a b τ x y t : ℝ}

theorem letterFlow_add (a b τ s t : ℝ) (p : Torus) :
    letterFlow a b τ (s + t) p = letterFlow a b τ t (letterFlow a b τ s p) := by
  rw [letterFlow, add_div, flow_add]
  rfl

theorem continuous_letterFlow (a b τ : ℝ) :
    Continuous (fun u : ℝ × Torus => letterFlow a b τ u.1 u.2) :=
  (continuous_flow τ).comp ((continuous_fst.div_const _).prodMk continuous_snd)

private theorem flow_hit (hy : y ∈ Ico (0 : ℝ) 1) :
    flow τ t (↑x, 0) = (↑y, 0) ↔ ∃ n : ℤ, t = n ∧ y = Int.fract (x + n * τ) := by
  have hcoe (u : ℝ) : (↑(Int.fract u) : Circle) = ↑u := by
    have hz : (↑(⌊u⌋ : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨⌊u⌋, by simp⟩
    rw [Int.fract, AddCircle.coe_sub, hz, sub_zero]
  have he (u : ℝ) : (↑u : Circle) = ↑y ↔ y = Int.fract u := by
    rw [← hcoe u, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (by simpa using And.intro (Int.fract_nonneg u) (Int.fract_lt_one u))
      (by simpa using hy), eq_comm]
  simp only [flow, Prod.mk.injEq, zero_add, ← AddCircle.coe_add, he,
    AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨h, n, rfl⟩
    exact ⟨n, rfl, by rwa [mul_comm (n : ℝ)]⟩
  · rintro ⟨n, rfl, h⟩
    exact ⟨by rwa [mul_comm τ], n, rfl⟩

/-- The section hits in both time directions, including time zero. -/
theorem letterFlow_hit_iff (hL : 0 < a + b * τ) (hy : y ∈ Ico (0 : ℝ) 1) :
    letterFlow a b τ t (letterSection a b τ x) = letterSection a b τ y ↔
      ∃ n : ℤ, y = Int.fract (x + n * τ) ∧ t = n * a + b * ⌊x + n * τ⌋ := by
  have hc (p : Torus) : letterFlow a b τ (b * y) p = (↑y, 0) ↔ p = letterSection a b τ y := by
    constructor
    · intro h
      rw [letterSection, ← h, ← letterFlow_add, add_neg_cancel, letterFlow, zero_div, flow_zero]
    · rintro rfl
      rw [letterSection, ← letterFlow_add, neg_add_cancel, letterFlow, zero_div, flow_zero]
  rw [← hc, letterSection, ← letterFlow_add, ← letterFlow_add, letterFlow, flow_hit hy]
  apply exists_congr
  intro n
  rw [div_eq_iff hL.ne', and_comm]
  apply and_congr_right
  intro he
  rw [he, Int.fract]
  constructor <;> intro h <;> linear_combination h

theorem letterFlow_clock (hL : 0 < a + b * τ) (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    letterFlow a b τ (clock a b τ x n) (letterSection a b τ x) =
      letterSection a b τ (Int.fract (x + n * τ)) := by
  apply (letterFlow_hit_iff hL ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).mpr
  exact ⟨n, by simp, by simp [clock_eq a b τ hx]⟩

theorem letterFlow_roof (hL : 0 < a + b * τ) (x : ℝ) :
    letterFlow a b τ (roof a b τ x) (letterSection a b τ x) =
      letterSection a b τ (Int.fract (x + τ)) := by
  apply (letterFlow_hit_iff hL ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).mpr
  exact ⟨1, by simp, by simp [roof]⟩

/-- No intermediate positive time hits any point of the half-open section. -/
theorem letterFlow_first_return (ha : 0 < a) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hx : x ∈ Ico (0 : ℝ) 1) :
    IsLeast {t | 0 < t ∧ letterFlow a b τ t (letterSection a b τ x) ∈
      letterSection a b τ '' Ico 0 1} (roof a b τ x) := by
  have hL := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hτ)
  have hf : 0 ≤ ⌊x + τ⌋ := Int.floor_nonneg.mpr (add_nonneg hx.1 hτ)
  refine ⟨⟨add_pos_of_pos_of_nonneg ha (mul_nonneg hb (by exact_mod_cast hf)),
    _, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (letterFlow_roof hL x).symm⟩, ?_⟩
  rintro t ⟨ht, y, hy, he⟩
  obtain ⟨n, _, rfl⟩ := (letterFlow_hit_iff hL hy).mp he.symm
  have hn : (1 : ℝ) ≤ n := by
    suffices 1 ≤ n by exact_mod_cast this
    by_contra! h
    have hn : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    have hk : ⌊x + n * τ⌋ ≤ 0 :=
      (Int.floor_mono (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn hτ))).trans_eq
        (Int.floor_eq_zero_iff.mpr hx)
    exact ht.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hn ha.le)
      (mul_nonpos_of_nonneg_of_nonpos hb (by exact_mod_cast hk)))
  refine add_le_add (le_mul_of_one_le_left ha.le hn) (mul_le_mul_of_nonneg_left ?_ hb)
  exact_mod_cast Int.floor_mono (add_le_add_right (le_mul_of_one_le_left hτ hn) x)

theorem five_letter_return (hx : x ∈ Ico (0 : ℝ) 1) :
    IsLeast {t | 0 < t ∧ letterFlow 5 1 alpha t (letterSection 5 1 alpha x) ∈
      letterSection 5 1 alpha '' Ico 0 1} ((fiveChord.word (fiveChord.phase x)).length : ℝ) := by
  rw [fiveChord_length hx]
  exact letterFlow_first_return (by norm_num) zero_le_one alpha_mem_Ioo.1.le hx

theorem ten_letter_return (hx : x ∈ Ico (0 : ℝ) 1) :
    IsLeast {t | 0 < t ∧ letterFlow 4 2 beta t (letterSection 4 2 beta x) ∈
      letterSection 4 2 beta '' Ico 0 1} ((tenChord.word (tenChord.phase x)).length : ℝ) := by
  rw [tenChord_length hx]
  exact letterFlow_first_return (by norm_num) (by norm_num) beta_mem_Ioo.1.le hx

/-- No two half-open representatives give the same point of the sheared section. -/
theorem letterSection_injOn (ha : 0 < a) (hb : 0 ≤ b) (hτ : 0 ≤ τ) :
    InjOn (letterSection a b τ) (Ico 0 1) := by
  intro x hx y hy he
  have hL := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hτ)
  have h : letterFlow a b τ 0 (letterSection a b τ x) = letterSection a b τ y := by
    rw [letterFlow, zero_div, flow_zero, he]
  obtain ⟨n, rfl, hn⟩ := (letterFlow_hit_iff hL hy).mp h
  rcases lt_trichotomy n 0 with hl | rfl | hr
  · have hn' : (n : ℝ) < 0 := by exact_mod_cast hl
    have hk : ⌊x + n * τ⌋ ≤ 0 :=
      (Int.floor_mono (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn'.le hτ))).trans_eq
        (Int.floor_eq_zero_iff.mpr hx)
    exact (ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hn' ha)
      (mul_nonpos_of_nonneg_of_nonpos hb (by exact_mod_cast hk))) hn.symm).elim
  · simp [Int.fract_eq_self.mpr hx]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hr
    have hk := Int.floor_nonneg.mpr (add_nonneg hx.1 (mul_nonneg hn'.le hτ))
    exact (hn.not_lt (add_pos_of_pos_of_nonneg (mul_pos hn' ha)
      (mul_nonneg hb (by exact_mod_cast hk)))).elim

/-- Every orbit meets the section. The time is signed. -/
theorem letterSection_global (hL : 0 < a + b * τ) (p : Torus) :
    ∃ x ∈ Ico (0 : ℝ) 1, ∃ t, letterFlow a b τ t (letterSection a b τ x) = p := by
  obtain ⟨s, hs⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective p.2
  let x := AddCircle.equivIco (1 : ℝ) 0 (p.1 - ↑(τ * s))
  have hx : (↑x.val : Circle) = p.1 - ↑(τ * s) := AddCircle.coe_equivIco
  refine ⟨x.val, by simpa using x.property, b * x.val + s * (a + b * τ), ?_⟩
  rw [letterSection, ← letterFlow_add, neg_add_cancel_left, letterFlow,
    mul_div_cancel_right₀ _ hL.ne']
  simp only [flow, hx, sub_add_cancel, zero_add, hs]

end

end TDCSG.Suspension
