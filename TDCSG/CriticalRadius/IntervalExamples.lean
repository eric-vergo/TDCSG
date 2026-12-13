/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five.Chord
public import TDCSG.CriticalRadius.IntervalOrbit
public import TDCSG.CriticalRadius.Ten
import TDCSG.CriticalRadius.EnclosingDisk
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Statements

/-!
# Covered interval walks at orders five and ten

Two positive lengths with irrational ratio to their sum give an infinite interval walk.
At orders five and ten, the three words on the critical chord cover that walk at the
critical radius.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Five Five.Cyc
open scoped goldenRatio Real

/-- If the rotation number `a / (a + b)` is irrational, repeatedly adding `a` modulo
`a + b` reaches infinitely many phases by steps of `a` and `-b`. -/
theorem hasInfiniteComponent_pair_of_irrational {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hi : Irrational (a / (a + b))) : HasInfiniteComponent {a, b} (a + b) := by
  classical
  have hw : 0 < a + b := add_pos ha hb
  have hwalk (k : ℕ) : ∃ t : ℝ, ∃ m : ℤ, t ∈ Set.Ico 0 (a + b) ∧
      t = k * a + m * (a + b) ∧ Reach {a, b} (a + b) 0 t := by
    induction k with
    | zero => exact ⟨0, 0, ⟨le_rfl, hw⟩, by simp, .refl⟩
    | succ k ih =>
      obtain ⟨t, m, ht, heq, hreach⟩ := ih
      have ht' : t ∈ Set.Icc 0 (a + b) := ⟨ht.1, ht.2.le⟩
      by_cases h : t < b
      · have hu : t + a ∈ Set.Ico 0 (a + b) := ⟨by linarith [ht.1], by linarith⟩
        refine ⟨t + a, m, hu, by rw [heq]; push_cast; ring, hreach.trans ?_⟩
        apply reach_of_step ht' ⟨hu.1, hu.2.le⟩
        rw [show t - (t + a) = -a by ring, abs_neg, abs_of_pos ha]
        simp
      · have hu : t - b ∈ Set.Ico 0 (a + b) := ⟨by linarith, by linarith [ht.2]⟩
        refine ⟨t - b, m - 1, hu, by rw [heq]; push_cast; ring, hreach.trans ?_⟩
        apply reach_of_step ht' ⟨hu.1, hu.2.le⟩
        rw [show t - (t - b) = b by ring, abs_of_pos hb]
        simp
  choose t m _ ht hr using hwalk
  refine ⟨0, ⟨le_rfl, hw.le⟩, Set.infinite_of_injective_forall_mem (f := t) ?_ hr⟩
  intro k l heq
  rw [ht k, ht l] at heq
  by_contra hkl
  have hden : (k : ℝ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkl)
  apply hi.ne_rational (m l - m k) ((k : ℤ) - l)
  push_cast
  rw [div_eq_div_iff hw.ne' hden]
  linear_combination heq

/-- The two translation lengths of the fivefold chord have an infinite component at width
`2`. -/
theorem hasInfiniteComponent_five : HasInfiniteComponent {2 * φ - 2, 4 - 2 * φ} 2 := by
  have hw : (2 * φ - 2) + (4 - 2 * φ) = 2 := by ring
  have hi : Irrational ((2 * φ - 2) / ((2 * φ - 2) + (4 - 2 * φ))) := by
    rw [hw, show (2 * φ - 2) / 2 = φ - 1 by ring]
    simpa using Real.goldenRatio_irrational.sub_ratCast 1
  simpa only [hw] using hasInfiniteComponent_pair_of_irrational
    (by linarith [Real.one_lt_goldenRatio]) (by linarith [Real.goldenRatio_lt_two]) hi

/-- The two translation lengths of the tenfold chord have an infinite component at width
`4φ - 2`. -/
theorem hasInfiniteComponent_ten : HasInfiniteComponent {2 * φ - 2, 2 * φ} (4 * φ - 2) := by
  have hw : (2 * φ - 2) + 2 * φ = 4 * φ - 2 := by ring
  rw [← hw]
  apply hasInfiniteComponent_pair_of_irrational
    (by linarith [Real.one_lt_goldenRatio]) (by positivity)
  have hden : 4 * φ - 2 ≠ 0 := by linarith [Real.one_lt_goldenRatio]
  have hratio : (2 * φ - 2) / (4 * φ - 2) = (3 - φ) / 5 := by
    rw [div_eq_div_iff hden (by norm_num)]
    linear_combination 4 * Real.goldenRatio_sq
  rw [hw, hratio]
  simpa using (Real.goldenRatio_irrational.ratCast_sub 3).div_ratCast (q := 5) (by norm_num)

/-! ### Critical chord covers -/

private theorem isAlgebraic_zeta : IsAlgebraic ℚ Five.zeta :=
  isAlgebraic_of_pow_eq_one (by decide) Five.zeta_pow_five

private theorem isAlgebraic_embed_pointE : IsAlgebraic ℚ (embed Five.pointE) := by
  have he : embed Five.pointE = Five.zeta - Five.zeta ^ 2 := by
    simp only [embed, Five.pointE]
    push_cast
    ring
  rw [he]
  exact isAlgebraic_zeta.sub (isAlgebraic_zeta.pow 2)

private theorem isAlgebraic_embed_dirU : IsAlgebraic ℚ (embed Ten.dirU) := by
  rw [Ten.embed_dirU]
  exact isAlgebraic_zeta.pow 2

private theorem embed_linePt_zero (V : Cyc) (p q : ℤ) :
    embed (linePt V p q) = embed V * linePoint (p + q * φ) 0 := by
  rw [embed_linePt, linePoint]
  simp [mul_comm]

private theorem add_line_coordinates (p q dp dq : ℤ) :
    ((p + dp : ℤ) : ℝ) + (q + dq : ℤ) * φ = (p + q * φ) + (dp + dq * φ) := by
  push_cast
  ring

/-- A checked word is valid at the two embedded endpoints and has the prescribed global
images there. -/
theorem valid_and_run_of_wordCheck {M : Model} {n : ℕ} (hM : M.IsSound n) {r : ℝ}
    (hr : √(M.α + M.β * φ) ≤ r) {word : List Letter} {P Q P' Q' : Cyc}
    (hcheck : M.wordCheck word P Q P' Q' = true) :
    WordValid n r word (embed P) (embed Q) ∧
      globalWord n word (embed P) = embed P' ∧ globalWord n word (embed Q) = embed Q' := by
  simp only [Model.wordCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hvalid, hP⟩, hQ⟩ := hcheck
  exact ⟨hM.wordValid_of_valid hvalid hr, by rw [← hM.embed_run, hP],
    by rw [← hM.embed_run, hQ]⟩

private theorem chain_of_wordCheck {M : Model} {n : ℕ} (hM : M.IsSound n) (hn : n ≠ 0)
    {r : ℝ} (hr : √(M.α + M.β * φ) ≤ r) {word : List Letter} {V : Cyc}
    (hV : embed V ≠ 0) (hValg : IsAlgebraic ℚ (embed V)) {p₀ q₀ p₁ q₁ dp dq : ℤ}
    (hne : (p₀ + q₀ * φ : ℝ) ≠ p₁ + q₁ * φ)
    (hcheck : M.wordCheck word (linePt V p₀ q₀) (linePt V p₁ q₁)
      (linePt V (p₀ + dp) (q₀ + dq)) (linePt V (p₁ + dp) (q₁ + dq)) = true) :
    Chain (Realizes n (embed V) (dp + dq * φ)) (r / ‖embed V‖) 0
      (p₀ + q₀ * φ) (p₁ + q₁ * φ) := by
  obtain ⟨hvalid, hP, hQ⟩ := valid_and_run_of_wordCheck hM hr hcheck
  simp only [embed_linePt_zero, add_line_coordinates] at hvalid hP hQ
  exact chain_of_wordValid hn hV hValg hne hvalid hP hQ

private theorem chain_of_wordCheck_backward {M : Model} {n : ℕ} (hM : M.IsSound n) (hn : n ≠ 0)
    {r : ℝ} (hr : √(M.α + M.β * φ) ≤ r) {word : List Letter} {V : Cyc}
    (hV : embed V ≠ 0) (hValg : IsAlgebraic ℚ (embed V)) {p₀ q₀ p₁ q₁ dp dq : ℤ}
    (hne : (p₀ + q₀ * φ : ℝ) ≠ p₁ + q₁ * φ)
    (hcheck : M.wordCheck word (linePt V (p₀ + dp) (q₀ + dq)) (linePt V (p₁ + dp) (q₁ + dq))
      (linePt V p₀ q₀) (linePt V p₁ q₁) = true) :
    Chain (Realizes n (embed V) (dp + dq * φ)) (r / ‖embed V‖) 0
      (p₀ + q₀ * φ) (p₁ + q₁ * φ) := by
  obtain ⟨hvalid, hP, hQ⟩ := valid_and_run_of_wordCheck hM hr hcheck
  simp only [embed_linePt_zero, add_line_coordinates] at hvalid hP hQ
  exact chain_of_wordValid_backward hn hV hValg hne hvalid hP hQ

/-- The three fivefold words cover both translation lengths at the critical radius. -/
theorem covered_five :
    Covered 5 (embed Five.pointE) {2 * φ - 2, 4 - 2 * φ} (criticalRadius 5) 0 (-1) 2 := by
  classical
  have hr : √(pentagon.α + pentagon.β * φ) ≤ criticalRadius 5 := by
    rw [criticalRadius_five]
    simp [pentagon]
  intro d hd _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · have h₁ := chain_of_wordCheck pentagon_isSound (by decide) hr
      Five.embed_pointE_ne_zero isAlgebraic_embed_pointE
      (word := Five.word₁) (p₀ := -1) (q₀ := 0) (p₁ := 1) (q₁ := -1) (dp := -2) (dq := 2)
      (ne_of_lt (by push_cast; linarith only [Real.goldenRatio_lt_two])) (by decide)
    have h₂ := chain_of_wordCheck pentagon_isSound (by decide) hr
      Five.embed_pointE_ne_zero isAlgebraic_embed_pointE
      (word := Five.word₂) (p₀ := 1) (q₀ := -1) (p₁ := 3) (q₁ := -2) (dp := -2) (dq := 2)
      (ne_of_lt (by push_cast; linarith only [Real.goldenRatio_lt_two])) (by decide)
    convert h₁.trans h₂ using 2 <;> push_cast <;> ring
  · have h₃ := chain_of_wordCheck_backward pentagon_isSound (by decide) hr
      Five.embed_pointE_ne_zero isAlgebraic_embed_pointE
      (word := Five.word₃) (p₀ := -1) (q₀ := 0) (p₁ := -3) (q₁ := 2) (dp := 4) (dq := -2)
      (ne_of_lt (by push_cast; linarith only [Real.one_lt_goldenRatio])) (by decide)
    convert h₃ using 2 <;> push_cast <;> ring

/-- The three tenfold words cover both translation lengths at the critical radius. -/
theorem covered_ten :
    Covered 10 (embed Ten.dirU) {2 * φ - 2, 2 * φ} (criticalRadius 10)
      0 (1 - 2 * φ) (4 * φ - 2) := by
  classical
  have hr : √(Ten.model.α + Ten.model.β * φ) ≤ criticalRadius 10 :=
    Ten.sqrt_model_le (le_of_eq criticalRadius_ten.symm)
  intro d hd _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · have h₁ := chain_of_wordCheck Ten.model_isSound (by decide) hr
      Ten.embed_dirU_ne_zero isAlgebraic_embed_dirU
      (word := Ten.word₁) (p₀ := 1) (q₀ := -2) (p₁ := 1) (q₁ := -1) (dp := -2) (dq := 2)
      (ne_of_lt (by push_cast; linarith only [Real.goldenRatio_pos])) (by decide)
    have h₂ := chain_of_wordCheck Ten.model_isSound (by decide) hr
      Ten.embed_dirU_ne_zero isAlgebraic_embed_dirU
      (word := Ten.word₂) (p₀ := 1) (q₀ := -1) (p₁ := 1) (q₁ := 0) (dp := -2) (dq := 2)
      (ne_of_lt (by push_cast; linarith only [Real.goldenRatio_pos])) (by decide)
    convert h₁.trans h₂ using 2 <;> push_cast <;> ring
  · have h₃ := chain_of_wordCheck_backward Ten.model_isSound (by decide) hr
      Ten.embed_dirU_ne_zero isAlgebraic_embed_dirU
      (word := Ten.word₃) (p₀ := 1) (q₀ := -2) (p₁ := -1) (q₁ := 0) (dp := 0) (dq := 2)
      (ne_of_lt (by push_cast; linarith only [Real.one_lt_goldenRatio])) (by decide)
    convert h₃ using 2 <;> push_cast <;> ring

/-! ### Algebraicity from the covers -/

private theorem isAlgebraic_goldenRatio : IsAlgebraic ℚ (φ : ℝ) := by
  have hs : IsAlgebraic ℚ (√(5 : ℝ)) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_natCast 5
  rw [Real.goldenRatio, div_eq_mul_inv]
  have htwo : IsAlgebraic ℚ (2 : ℝ) := isAlgebraic_natCast 2
  exact (isAlgebraic_one.add hs).mul htwo.inv

/-- Algebraicity at order five follows from the covered interval walk. -/
theorem isAlgebraic_criticalRadius_five_of_covered : IsAlgebraic ℚ (criticalRadius 5) := by
  classical
  have htwo : IsAlgebraic ℚ (2 : ℝ) := isAlgebraic_natCast 2
  apply isAlgebraic_criticalRadius_of_covered Five.embed_pointE_ne_zero isAlgebraic_embed_pointE
    _ _ hasInfiniteComponent_five covered_five
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨(htwo.mul isAlgebraic_goldenRatio).sub htwo,
      (isAlgebraic_natCast 4).sub (htwo.mul isAlgebraic_goldenRatio)⟩

/-- Algebraicity at order ten follows from the covered interval walk. -/
theorem isAlgebraic_criticalRadius_ten_of_covered : IsAlgebraic ℚ (criticalRadius 10) := by
  classical
  have htwo : IsAlgebraic ℚ (2 : ℝ) := isAlgebraic_natCast 2
  apply isAlgebraic_criticalRadius_of_covered Ten.embed_dirU_ne_zero isAlgebraic_embed_dirU
    _ _ hasInfiniteComponent_ten covered_ten
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    constructor <;> linarith [Real.one_lt_goldenRatio]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨(htwo.mul isAlgebraic_goldenRatio).sub htwo, htwo.mul isAlgebraic_goldenRatio⟩

end TDCSG.CriticalRadius.IntervalWalk
