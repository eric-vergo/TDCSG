/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.HeightBasic
import TDCSG.Supercritical.SmallHeightNine

/-! # Height escape at orders nine and eleven -/

public section

namespace TDCSG.Supercritical.Height

open TDCSG.Supercritical.Height.Small
open scoped Real

private def weight {n : ℕ} [NeZero n] (A : Fin n → ℤ) (j : ℤ) : ℤ := A (index j)

private lemma weight_add {n : ℕ} [NeZero n] (A : Fin n → ℤ) (j p : ℤ) :
    weight A ((↑(index (n := n) j).val : ℤ) + p) = weight A (j + p) :=
  congrArg A (index_add j p)

private def tripleOffset (p : Fin 3) : ℤ := p.val - 1

private def side (b : Bool) : ℤ := if b then 1 else -1

private lemma side_cases (b : Bool) : side b = -1 ∨ side b = 1 := by cases b <;> decide

private def bracketOffset (b c : Bool) : ℤ := if c then side b else 0

private def bothStrict {ι : Type*} (A : ι → ℤ) : Prop :=
  (∃ i, 0 < A i) ∧ ∃ i, A i < 0

private def bothWeak {ι : Type*} (A : ι → ℤ) : Prop :=
  (∃ i, 0 ≤ A i) ∧ ∃ i, A i ≤ 0

private lemma choose_strict {ι : Type*} {A : ι → ℤ} (h : bothStrict A) (x : ℝ) :
    ∃ i, |x| < |2 * (A i : ℝ) - x| := by
  by_cases hx : 0 ≤ x
  · obtain ⟨i, hi⟩ := h.2
    have hi' : (A i : ℝ) < 0 := by exact_mod_cast hi
    exact ⟨i, by rw [abs_of_nonneg hx]; linarith [neg_le_abs (2 * (A i : ℝ) - x)]⟩
  · obtain ⟨i, hi⟩ := h.1
    have hi' : 0 < (A i : ℝ) := by exact_mod_cast hi
    exact ⟨i, by rw [abs_of_neg (lt_of_not_ge hx)]; linarith [le_abs_self (2 * (A i : ℝ) - x)]⟩

private lemma choose_weak {ι : Type*} {A : ι → ℤ} (h : bothWeak A) (x : ℝ) :
    ∃ i, |x| ≤ |2 * (A i : ℝ) - x| := by
  by_cases hx : 0 ≤ x
  · obtain ⟨i, hi⟩ := h.2
    have hi' : (A i : ℝ) ≤ 0 := by exact_mod_cast hi
    exact ⟨i, by rw [abs_of_nonneg hx]; linarith [neg_le_abs (2 * (A i : ℝ) - x)]⟩
  · obtain ⟨i, hi⟩ := h.1
    have hi' : 0 ≤ (A i : ℝ) := by exact_mod_cast hi
    exact ⟨i, by rw [abs_of_neg (lt_of_not_ge hx)]; linarith [le_abs_self (2 * (A i : ℝ) - x)]⟩

private def Closed (n : ℕ) (S : Set ℂ) : Prop :=
  ∀ y ∈ S, ∀ u : ℂ, u ^ n = 1 → 0.05 ≤ ‖2 * u - y‖ → ‖2 * u - y‖ ≤ 1.98 → 2 * u - y ∈ S

private lemma mem_step {n : ℕ} [NeZero n] {S : Set ℂ} (hS : Closed n S) {y : ℂ} (hy : y ∈ S)
    (j : ℤ) (hl : 0.05 ≤ ‖step n j y‖) (hh : ‖step n j y‖ ≤ 1.98) : step n j y ∈ S :=
  hS y hy _ (root_pow j) hl hh

private lemma height_step {n : ℕ} {F : ℂ →+ ℝ} {y : ℂ} (j : ℤ) :
    F (step n j y) = 2 * F (root n j) - F y := by
  rw [step, map_sub, two_mul, map_add, two_mul]

private lemma inner_escape {n : ℕ} [NeZero n] (hn : 9 ≤ n) (A : Fin n → ℤ)
    {F : ℂ →+ ℝ} (hF : ∀ j, F (root n j) = weight A j)
    (signs : ∀ i : Fin n, bothStrict (fun p : Fin 3 ↦ weight A (i.val + tripleOffset p)))
    {S : Set ℂ} (hS : Closed n S) {y : ℂ} (hy : y ∈ S) (hl : 0.05 ≤ ‖y‖) (hh : ‖y‖ ≤ 1.93) :
    ∃ z ∈ S, |F y| < |F z| := by
  obtain ⟨j, δ, hδ, ha⟩ := nearest_direction (by omega : 7 ≤ n) y
  have hs : bothStrict (fun p : Fin 3 ↦ weight A (j + tripleOffset p)) := by
    simpa only [weight_add] using signs (index j)
  obtain ⟨p, hp⟩ := choose_strict hs (F y)
  have hp₁ : -1 ≤ tripleOffset p := by unfold tripleOffset; omega
  have hp₂ : tripleOffset p ≤ 1 := by have := p.isLt; unfold tripleOffset; omega
  obtain ⟨hlo, hhi⟩ := inner_step hn ha hδ hl hh hp₁ hp₂
  refine ⟨_, mem_step hS hy _ hlo hhi, ?_⟩
  rwa [height_step, hF]

private lemma return_step {n : ℕ} [NeZero n] {ι : Type*} (A : Fin n → ℤ)
    {F : ℂ →+ ℝ} (hF : ∀ j, F (root n j) = weight A j) {S : Set ℂ} (hS : Closed n S)
    {y : ℂ} (hy : y ∈ S) {j : ℤ} (p : ι → ℤ)
    (hs : bothWeak (fun i ↦ weight A (j + p i)))
    (bounds : ∀ i, 0.05 ≤ ‖step n (j + p i) y‖ ∧ ‖step n (j + p i) y‖ ≤ 1.93) :
    ∃ z ∈ S, 0.05 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.93 ∧ |F y| ≤ |F z| := by
  obtain ⟨i, hi⟩ := choose_weak hs (F y)
  obtain ⟨hl, hh⟩ := bounds i
  refine ⟨_, mem_step hS hy _ hl (hh.trans (by norm_num)), hl, hh, ?_⟩
  rwa [height_step, hF]

private lemma nineTriple (i : Fin 9) :
    bothStrict (fun p : Fin 3 ↦ weight nineWeights (i.val + tripleOffset p)) := by
  revert i
  unfold bothStrict
  decide

private lemma elevenTriple (i : Fin 11) :
    bothStrict (fun p : Fin 3 ↦ weight elevenWeights (i.val + tripleOffset p)) := by
  revert i
  unfold bothStrict
  decide

private lemma elevenSides (i : Fin 11) :
    bothWeak (fun b ↦ weight elevenWeights (i.val + side b)) := by
  revert i
  unfold bothWeak
  decide

private lemma nineBracket (i : Fin 9) (b : Bool) :
    bothWeak (fun c ↦ weight nineWeights (i.val + bracketOffset b c)) := by
  revert i b
  unfold bothWeak
  decide

private def nineRoute (j : ℤ) (r : Bool × Fin 3) : ℤ :=
  weight nineWeights (j + side r.1) -
    if r.2 = 0 then 0 else weight nineWeights (j + ((r.2.val : ℤ) + 2) * side r.1)

private lemma nineRoutes (i : Fin 9) : bothWeak (nineRoute i.val) := by
  revert i
  unfold bothWeak
  decide

private lemma nine_near_return {F : ℂ →+ ℝ} (hF : ∀ j, F (root 9 j) = weight nineWeights j)
    {S : Set ℂ} (hS : Closed 9 S) {y : ℂ} (hy : y ∈ S) (j : ℤ)
    (hnear : ‖y - 2 * root 9 j‖ ≤ 0.15) :
    ∃ z ∈ S, 0.05 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.93 ∧ |F y| ≤ |F z| := by
  have hshift : nineRoute (index (n := 9) j).val = nineRoute j := by
    funext r
    simp only [nineRoute, weight_add]
  have hs : bothWeak (nineRoute j) := hshift ▸ nineRoutes (index j)
  obtain ⟨r, hr⟩ := choose_weak hs (F y)
  obtain ⟨hl, hh⟩ := near_nine_first j (side r.1) (side_cases _) hnear
  have hmem := mem_step hS hy (j + side r.1) hl (hh.trans (by norm_num))
  by_cases h : r.2 = 0
  · refine ⟨_, hmem, hl, hh, ?_⟩
    simpa only [nineRoute, h, ite_true, sub_zero, height_step, hF] using hr
  · let k := (r.2.val : ℤ) + 2
    have hk : k = 3 ∨ k = 4 := by
      have hz : r.2.val ≠ 0 := fun he ↦ h (Fin.ext he)
      have := r.2.isLt
      unfold k
      omega
    obtain ⟨hl', hh'⟩ := near_nine_second j (side r.1) k (side_cases _) hk hnear
    have h' := mem_step hS hmem (j + k * side r.1) hl' (hh'.trans (by norm_num))
    refine ⟨_, h', hl', hh', ?_⟩
    rw [height_step, height_step, hF, hF]
    convert hr using 1
    simp only [nineRoute, h, ite_false, Int.cast_sub]
    rw [← abs_neg]
    dsimp [k]
    congr 1
    ring

private lemma nine_far_return {F : ℂ →+ ℝ} (hF : ∀ j, F (root 9 j) = weight nineWeights j)
    {S : Set ℂ} (hS : Closed 9 S) {y : ℂ} (hy : y ∈ S) (hl : 1.93 < ‖y‖) (hh : ‖y‖ ≤ 1.98)
    {j : ℤ} {δ : ℝ} (ha : Angle 9 j y δ) (hδ : |δ| ≤ π / 9) (hf : π / 90 ≤ |δ|) :
    ∃ z ∈ S, 0.05 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.93 ∧ |F y| ≤ |F z| := by
  let b := decide (0 ≤ δ)
  have hs : bothWeak (fun c ↦ weight nineWeights (j + bracketOffset b c)) := by
    simpa only [weight_add] using nineBracket (index j) b
  apply return_step nineWeights hF hS hy (bracketOffset b) hs
  intro c
  have hcut : π / 90 ≤ π / (↑(9 : ℕ) : ℝ) := by norm_num; linarith [Real.pi_pos]
  have hlow : π / 90 ≤ |δ - bracketOffset b c * (2 * (π / (↑(9 : ℕ) : ℝ)))| := by
    cases c
    · simpa [bracketOffset] using hf
    · exact error_lower (by exact hδ) hcut (side_cases b)
  have hhigh : |δ - bracketOffset b c * (2 * (π / (↑(9 : ℕ) : ℝ)))| ≤ 2 * (π / 9) := by
    have hb := abs_le.mp hδ
    cases c
    · simp only [bracketOffset, Bool.false_eq_true, ite_false, Int.cast_zero, zero_mul, sub_zero,
        Nat.cast_ofNat]
      linarith [Real.pi_pos]
    · by_cases hd : 0 ≤ δ
      · have he : bracketOffset b true = 1 := by simp [b, hd, bracketOffset, side]
        rw [he]
        norm_num only [Int.cast_one, Nat.cast_ofNat, one_mul]
        exact abs_le.mpr ⟨by linarith [hb.2, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
      · have he : bracketOffset b true = -1 := by simp [b, hd, bracketOffset, side]
        rw [he]
        norm_num only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat, neg_one_mul, sub_neg_eq_add]
        exact abs_le.mpr ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.1, Real.pi_pos]⟩
  exact outer_step ha hl hh hlow (hhigh.trans (by linarith [Real.pi_pos]))

/-- At order nine, all seeds in the closed overlap have infinite orbit at `1.98`. -/
theorem overlap_le_nine : overlapSuperRadius 9 9 ≤ 1.98 := by
  obtain ⟨F, hF⟩ := exists_nine_height
  apply overlap_le (by decide) F
  intro S hS y hy hl hh
  by_cases hi : ‖y‖ ≤ 1.93
  · exact inner_escape (by decide) nineWeights hF nineTriple hS hy hl hi
  obtain ⟨j, δ, hδ, ha⟩ := nearest_direction (by decide : 7 ≤ 9) y
  have hreturn : ∃ z ∈ S, 0.05 ≤ ‖z‖ ∧ ‖z‖ ≤ 1.93 ∧ |F y| ≤ |F z| := by
    by_cases hf : π / 90 ≤ |δ|
    · exact nine_far_return hF hS hy (lt_of_not_ge hi) hh ha hδ hf
    · exact nine_near_return hF hS hy j
        (near_direction ha (lt_of_not_ge hi) hh (le_of_not_ge hf)).le
  obtain ⟨z, hz, hzl, hzh, hheight⟩ := hreturn
  obtain ⟨w, hw, hw'⟩ := inner_escape (by decide) nineWeights hF nineTriple hS hz hzl hzh
  exact ⟨w, hw, hheight.trans_lt hw'⟩

/-- At order eleven, all seeds in the closed overlap have infinite orbit at `1.98`. -/
theorem overlap_le_eleven : overlapSuperRadius 11 11 ≤ 1.98 := by
  obtain ⟨F, hF⟩ := exists_eleven_height
  apply overlap_le (by decide) F
  intro S hS y hy hl hh
  by_cases hi : ‖y‖ ≤ 1.93
  · exact inner_escape (by decide) elevenWeights hF elevenTriple hS hy hl hi
  obtain ⟨j, δ, hδ, ha⟩ := nearest_direction (by decide : 7 ≤ 11) y
  have hs : bothWeak (fun b ↦ weight elevenWeights (j + side b)) := by
    simpa only [weight_add] using elevenSides (index j)
  have hreturn := return_step elevenWeights hF hS hy side hs (fun b ↦
    have hcut : π / 90 ≤ π / (↑(11 : ℕ) : ℝ) := by norm_num; linarith [Real.pi_pos]
    have hp : -1 ≤ side b := by cases b <;> decide
    have hp' : side b ≤ 1 := by cases b <;> decide
    outer_step ha (lt_of_not_ge hi) hh (error_lower hδ hcut (side_cases b)) (by
      simpa [mul_div_assoc] using error_upper hδ hp hp'))
  obtain ⟨z, hz, hzl, hzh, hheight⟩ := hreturn
  obtain ⟨w, hw, hw'⟩ := inner_escape (by decide) elevenWeights hF elevenTriple hS hz hzl hzh
  exact ⟨w, hw, hheight.trans_lt hw'⟩

end TDCSG.Supercritical.Height
