/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open Complex Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.MaskSpectrum TDCSG.Walls.StarModel
open scoped Real

namespace TDCSG.MaskSpectrumReview

local notation "R" => criticalRadius 5

/-- A bounded alternating sequence on the integer line defeats a two-site mask. -/
theorem alternating :
    ∃ c : ℂ → ℂ, c 0 = 1 ∧ (∀ z, ‖c z‖ ≤ 1) ∧ (∀ n : ℤ, ‖c n‖ = 1) ∧
      (∀ z, c z ≠ 0 → ∃ n : ℤ, (n : ℂ) = z) ∧ ¬ Summable c ∧
      ∀ z, ∑ a ∈ ({0, 1} : Finset ℂ), c (z - a) = 0 := by
  classical
  let c (z : ℂ) := if ∃ n : ℤ, (n : ℂ) = z then exp (↑(z.re * π) * I) else 0
  have h (n : ℤ) : ‖c n‖ = 1 := by
    simp only [c, ite_eq_left (show ∃ k : ℤ, (k : ℂ) = n from ⟨n, rfl⟩)]
    exact norm_exp_ofReal_mul_I _
  refine ⟨c, ?_, ?_, h, ?_, ?_, ?_⟩
  · simp [c]
  · intro z
    simp only [c]
    split
    · exact (norm_exp_ofReal_mul_I _).le
    · simp
  · intro z hz
    by_contra h
    simp [c, h] at hz
  · intro hc
    have hs := hc.norm.comp_injective (Int.cast_injective (α := ℂ))
    simp [Function.comp_def, h, summable_const_iff] at hs
  · intro z
    have he : (∃ n : ℤ, (n : ℂ) = z - 1) ↔ ∃ n : ℤ, (n : ℂ) = z := by
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, by push_cast; rw [hn, sub_add_cancel]⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n - 1, by push_cast; rfl⟩
    simp only [Finset.sum_pair zero_ne_one, sub_zero, c, he]
    split
    · rw [sub_re, one_re, sub_mul, one_mul, ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I]
      rw [div_neg, div_one, add_neg_cancel]
    · simp

/-- Summing the linear lower bounds on both sides of a distinguished coefficient. -/
theorem tent_sum (P ε : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (P - |(k : ℝ)| * ε) =
      (2 * n + 1) * P - n * (n + 1) * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [he, Finset.sum_insert, Finset.sum_insert, ih]
    · push_cast
      rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity)]
      ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

/-- The squared height of any one atom is bounded by the product of the
total mass and the uniform two-site mask error. -/
theorem pair_bound {a b : ℂ} (hab : a ≠ b) {c : ℂ → ℂ} (hc : Summable c) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ z, ‖∑ s ∈ ({a, b} : Finset ℂ), c (z - s)‖ ≤ ε) (x : ℂ) :
    ‖c x‖ ^ 2 ≤ (∑' z, ‖c z‖) * ε := by
  classical
  rcases hε.eq_or_lt with rfl | hε
  · have hz := TDCSG.Walls.MaskSpectrum.cancel {a, b} (by simp) c hc
      (fun z ↦ norm_le_zero_iff.mp (h z)) x
    simp [hz]
  let y (k : ℤ) := x + k * (a - b)
  have hi : Function.Injective y := by
    intro j k hjk
    exact Int.cast_injective (mul_right_cancel₀ (sub_ne_zero.mpr hab) (add_left_cancel hjk))
  have step (k : ℤ) : |‖c (y k)‖ - ‖c (y (k + 1))‖| ≤ ε := by
    have hs := h (y k + a)
    rw [Finset.sum_pair hab, add_sub_cancel_right,
      show y k + a - b = y (k + 1) by unfold y; push_cast; ring] at hs
    have ht := abs_norm_sub_norm_le (c (y k)) (-c (y (k + 1)))
    rw [norm_neg, sub_neg_eq_add] at ht
    exact ht.trans hs
  have lower (k : ℤ) : ‖c x‖ - |(k : ℝ)| * ε ≤ ‖c (y k)‖ := by
    induction k using Int.induction_on with
    | zero => simp [y]
    | succ j ih =>
      push_cast at ih ⊢
      rw [abs_of_nonneg (by positivity)] at ih ⊢
      linarith [(abs_le.mp (step j)).2]
    | pred j ih =>
      have hs := (abs_le.mp (step (-j - 1))).1
      rw [sub_add_cancel] at hs
      push_cast at ih ⊢
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j])] at ih ⊢
      linarith
  let n := ⌊‖c x‖ / ε⌋₊
  have hm := hc.norm.sum_le_tsum ((Finset.Icc (-(n : ℤ)) n).image y)
    (fun _ _ ↦ norm_nonneg _)
  rw [Finset.sum_image hi.injOn] at hm
  have hk := (Finset.sum_le_sum (fun k _ ↦ lower k)).trans hm
  rw [tent_sum] at hk
  have hl : n * ε ≤ ‖c x‖ := (le_div_iff₀ hε).mp (Nat.floor_le (by positivity))
  have hr : ‖c x‖ ≤ ((n : ℝ) + 1) * ε := ((div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)).le
  linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr), mul_le_mul_of_nonneg_right hk hε.le]

/-- Alternating tents attain the coefficient bound for arbitrarily
large ratios of peak height to reading error. -/
theorem sharp (N : ℕ) :
    ∃ c : ℂ → ℂ, (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) = (N : ℝ) ^ 2 ∧ ‖c 0‖ = (N : ℝ) ∧
      ∀ z, ‖∑ a ∈ ({0, 1} : Finset ℂ), c (z - a)‖ ≤ 1 := by
  classical
  obtain ⟨f, h₀, hb, hn, hi, -, hf⟩ := alternating
  let g (z : ℂ) := max ((N : ℝ) - |z.re|) 0
  let c (z : ℂ) := f z * ↑(g z)
  let J := Finset.Icc (-(N : ℤ)) N
  let F := J.image (Int.cast : ℤ → ℂ)
  have hz (z) (h : z ∉ F) : c z = 0 := by
    by_cases hzero : f z = 0
    · simp [c, hzero]
    obtain ⟨k, rfl⟩ := hi z hzero
    have he : (N : ℝ) ≤ |(k : ℝ)| := by
      by_contra! hk
      have hmem : k ∈ J :=
        Finset.mem_Icc.mpr
          ⟨by exact_mod_cast (abs_lt.mp hk).1.le, by exact_mod_cast (abs_lt.mp hk).2.le⟩
      exact h (Finset.mem_image_of_mem _ hmem)
    simp [c, g, sub_nonpos.mpr he]
  refine ⟨c, F.finite_toSet.subset (fun z h ↦ by_contra fun he ↦ h (hz z he)),
    summable_of_ne_finset_zero hz, ?_, ?_, ?_⟩
  · rw [tsum_eq_sum (s := F) (fun z he ↦ by rw [hz z he, norm_zero])]
    unfold F
    rw [Finset.sum_image (Int.cast_injective (α := ℂ)).injOn]
    have hn' (k : ℤ) (hk : k ∈ J) : ‖c k‖ = (N : ℝ) - |(k : ℝ)| * 1 := by
      have he : |(k : ℝ)| ≤ N := by
        obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
        exact abs_le.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
      unfold c
      rw [norm_mul, hn, norm_real, Real.norm_eq_abs]
      simp [g, sub_nonneg.mpr he, abs_of_nonneg]
    rw [Finset.sum_congr rfl hn', tent_sum]
    ring
  · simp [c, h₀, g]
  · intro z
    have he := hf z
    simp only [Finset.sum_pair zero_ne_one, sub_zero] at he ⊢
    have hdiff : |g z - g (z - 1)| ≤ 1 := by
      have h₁ := abs_sub_abs_le_abs_sub z.re (z.re - 1)
      have h₂ := abs_sub_abs_le_abs_sub (z.re - 1) z.re
      rw [sub_sub_cancel, abs_one] at h₁
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_one] at h₂
      simp only [g, sub_re, one_re]
      rw [abs_le]
      simp only [max_def]
      constructor <;> split_ifs <;> linarith
    unfold c
    rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he), neg_mul,
      ← sub_eq_add_neg, ← mul_sub, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb z)).trans hdiff

/-- Even on finite supports, arbitrarily small uniform mask error
is compatible with total absolute mass one. -/
theorem total_variation {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℂ → ℂ, (Function.support c).Finite ∧ Summable c ∧ (∑' z, ‖c z‖) = 1 ∧
      ∀ z, ‖∑ a ∈ ({0, 1} : Finset ℂ), c (z - a)‖ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨f, hf, hs, hm, -, h⟩ := sharp (n + 1)
  let m := (n : ℝ) + 1
  have hpos : 0 < m := by unfold m; positivity
  have hnorm : ‖((m : ℂ) ^ 2)‖ = m ^ 2 := by
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  refine ⟨fun z ↦ f z / (m : ℂ) ^ 2,
    hf.subset (fun z hz he ↦ hz (by simp [he])), hs.div_const _, ?_, ?_⟩
  · simp only [norm_div, hnorm, tsum_div_const, hm, Nat.cast_add, Nat.cast_one]
    exact div_self (pow_ne_zero _ hpos.ne')
  · intro z
    rw [← Finset.sum_div, norm_div, hnorm]
    have hle : m ≤ m ^ 2 := le_self_pow₀ (by unfold m; simp) (by decide)
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (h z) (sq_nonneg m)) ?_
    exact (one_div_le_one_div_of_le hpos hle).trans_lt hn

/-- An empty mask misses a unit atom even on the summable class. -/
theorem empty_mask : ∃ c : ℂ → ℂ, Summable c ∧ c 0 = 1 ∧
    ∀ z, ∑ a ∈ (∅ : Finset ℂ), c (z - a) = 0 := by
  classical
  refine ⟨fun z ↦ if z = 0 then 1 else 0, ?_, by simp, by simp⟩
  exact summable_of_ne_finset_zero (s := {0}) (fun z h ↦ by simpa using h)

/-- Two summable sequences giving the same occupation pattern are equal,
even when all charts are translated and the radii vary. -/
theorem compare_charts (r : ℕ → ℝ) (x u c b : ℕ → ℂ) (j : ℕ → Fin 5)
    (hr : ∀ i, R < r i) (hx : ∀ i, seedThreshold 5 (x i) ≤ r i)
    (S : ℕ → Set ℂ) (hS : ∀ i, S i = (· + u i) '' sample (x i) (j i) (r i))
    (hi : Function.Injective S) (hc : Summable c) (hb : Summable b)
    (h : ∀ p, ∑' i, (S i).indicator (fun _ ↦ c i) p =
      ∑' i, (S i).indicator (fun _ ↦ b i) p) : c = b := by
  have hs (p : ℂ) {f : ℕ → ℂ} (hf : Summable f) :
      Summable (fun i ↦ (S i).indicator (fun _ ↦ f i) p) := by
    refine .of_norm_bounded hf.norm fun i ↦ ?_
    by_cases hp : p ∈ S i <;> simp [hp]
  have he : ∀ i, c i - b i = 0 := by
    refine eq_zero_of_chart hi (fun i ↦ ⟨r i, x i, j i, u i, hr i, hx i, hS i⟩) (hc.sub hb) ?_
    intro p
    have he := sub_eq_zero.mpr (h p)
    rw [← (hs p hc).tsum_sub (hs p hb)] at he
    refine Eq.trans (tsum_congr fun i ↦ ?_) he
    by_cases hp : p ∈ S i <;> simp [hp]
  exact funext fun i ↦ sub_eq_zero.mp (he i)

#print axioms TDCSG.Walls.MaskSpectrum.cancel
#print axioms finite_tests
#print axioms uniform_menu
#print axioms eq_zero_of_chart
#print axioms eq_zero_of_reading
#print axioms slice_zero_of_continuous
#print axioms slice_mass_le
#print axioms uniform_slice
#print axioms uniform_chart
#print axioms alternating
#print axioms tent_sum
#print axioms pair_bound
#print axioms sharp
#print axioms total_variation
#print axioms empty_mask
#print axioms compare_charts

end TDCSG.MaskSpectrumReview
