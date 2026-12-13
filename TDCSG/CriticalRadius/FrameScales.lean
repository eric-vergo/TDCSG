/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameShiftRank
public import TDCSG.CriticalRadius.SwitchDiskReduction
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Short frame shifts at successive subcritical scales

At arbitrarily small margins below the critical radius, all shifts shorter
than an eighth of the margin lie on one line. If any is nonzero, halving
the margin produces a shift off that line. Otherwise every scale in a
dyadic sequence could span the next over the rationals, forcing arbitrarily
short nonzero algebraic integers in the rational span of two fixed
nonparallel algebraic integers.
-/

public section

open Complex Set Submodule TDCSG.Family

namespace TDCSG.CriticalRadius

/-- A frame shift at margin `δ` whose length is less than an eighth of the margin. -/
@[expose] def SmallFrameShiftAtScale (n : ℕ) (p : ℂ) (δ : ℝ) (d : ℂ) : Prop :=
  FrameShift n (criticalRadius n - δ) p d ∧ 8 * ‖d‖ < δ

variable {n : ℕ} {p v w d : ℂ} {δ ε : ℝ}
local notation "R" => criticalRadius n
local notation "S" => SmallFrameShiftAtScale n

private theorem exists_multiple_of_real_span (hn : n ≠ 0) (hδ : 0 < δ)
    (hv : S p δ v) (hw : S p δ w) (hd : S p (δ / 2) d)
    (h : ∃ a b : ℝ, d = a • v + b • w) :
    ∃ k : ℕ, 0 < k ∧ ∃ i j : ℤ, k • d = i • v + j • w := by
  obtain ⟨a, b, he⟩ := h
  have hle : R - δ ≤ R - δ / 2 := by linarith
  exact hd.1.exists_nsmul_eq_zsmul_add_zsmul_of_lt_criticalRadius (hv.1.mono hle)
    (hw.1.mono hle) hn he (by linarith only [hv.2, hw.2, hd.2, hδ])

private theorem exists_multiple_of_multiple (H : Submodule ℤ ℂ)
    (hv : ∃ k : ℕ, 0 < k ∧ k • v ∈ H) (hw : ∃ k : ℕ, 0 < k ∧ k • w ∈ H)
    (hd : ∃ k : ℕ, 0 < k ∧ ∃ i j : ℤ, k • d = i • v + j • w) :
    ∃ k : ℕ, 0 < k ∧ k • d ∈ H := by
  obtain ⟨a, ha, hva⟩ := hv
  obtain ⟨b, hb, hwb⟩ := hw
  obtain ⟨k, hk, i, j, he⟩ := hd
  refine ⟨a * b * k, by positivity, ?_⟩
  rw [mul_smul, he, smul_add, smul_comm _ i, smul_comm _ j]
  apply H.add_mem
  · rw [mul_comm, mul_smul]
    exact H.smul_mem _ (nsmul_mem hva _)
  · rw [mul_smul]
    exact H.smul_mem _ (nsmul_mem hwb _)

/-- A nonempty real basis at one scale cannot span the next at every small margin.
In rank one we pad the basis with zero. -/
private theorem exists_scale_not_spanning (hn : n ≠ 0) (p : ℂ) (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∀ v w, S p δ v → S p δ w → v ≠ 0 → (w = 0 ∨ determinant v w ≠ 0) →
      ∃ d, S p (δ / 2) d ∧ ∀ a b : ℝ, d ≠ a • v + b • w := by
  by_contra! h
  obtain ⟨v, w, hv, hw, hv₀, hdet, hspan⟩ := h (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
  -- Complete a one-dimensional initial basis by an integral quarter-turn.
  obtain ⟨u, hu, hdet', hwu⟩ : ∃ u, IsIntegral ℤ u ∧ determinant v u ≠ 0 ∧
      w ∈ span ℤ ({v, u} : Set ℂ) := by
    rcases hdet with rfl | hdet
    · refine ⟨I * v, (Complex.isIntegral_I ℤ).mul (hv.1.isIntegral hn), ?_, zero_mem _⟩
      rw [determinant_I_mul]
      exact mul_ne_zero (by norm_num) (normSq_pos.mpr hv₀).ne'
    exact ⟨w, hw.1.isIntegral hn, hdet, subset_span (by simp)⟩
  let H := span ℤ ({v, u} : Set ℂ)
  let t (j : ℕ) := ε / 2 / 2 * (1 / 2) ^ j
  have ht (j : ℕ) : t j ∈ Ioo 0 ε := by
    refine ⟨by unfold t; positivity, ?_⟩
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ ε / 2 / 2)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by linarith)
  have hmul (j : ℕ) : ∀ d, S p (t j) d → ∃ k : ℕ, 0 < k ∧ k • d ∈ H := by
    induction j with
    | zero =>
      intro d hd
      simp only [t, pow_zero, mul_one] at hd
      obtain ⟨k, hk, i, j, he⟩ := exists_multiple_of_real_span hn (half_pos hε)
        hv hw hd (hspan d hd)
      refine ⟨k, hk, ?_⟩
      rw [he]
      exact H.add_mem (H.smul_mem _ (subset_span (by simp))) (H.smul_mem _ hwu)
    | succ j ih =>
      intro d hd
      rw [show t (j + 1) = t j / 2 by unfold t; rw [pow_succ]; ring] at hd
      obtain ⟨x, y, hx, hy, -, -, hxy⟩ := h (t j) (ht j)
      exact exists_multiple_of_multiple H (ih x hx) (ih y hy)
        (exists_multiple_of_real_span hn (ht j).1 hx hy hd (hxy d hd))
  obtain ⟨η, hη, hbound⟩ := exists_integral_displacement_bound (hv.1.isIntegral hn) hu hdet'
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hη (by positivity : 0 < ε / 2 / 2))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have htη : t j < η := (lt_div_iff₀' (by positivity : 0 < ε / 2 / 2)).mp hj
  obtain ⟨d, _, hd, -, hd₀, -⟩ := h (t j) (ht j)
  obtain ⟨k, hk, hkd⟩ := hmul j d hd
  obtain ⟨i, l, he⟩ := mem_span_pair.mp hkd
  obtain ⟨_, _, -, -, -, -, hne⟩ := hbound d (hd.1.isIntegral hn) hd₀
    (by linarith only [hd.2, htη, hη])
  exact hne k hk i l he.symm

/-- At arbitrarily small margins the short shifts are collinear. Each nonzero one
then has an independent short shift at half the margin. -/
theorem exists_frameShift_scale_dichotomy (hn : n ≠ 0) (p : ℂ) (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, (∀ v w, S p δ v → S p δ w → determinant v w = 0) ∧
      ∀ v, S p δ v → v ≠ 0 → ∃ d, S p (δ / 2) d ∧ determinant v d ≠ 0 := by
  obtain ⟨δ, hδ, h⟩ := exists_scale_not_spanning hn p hε
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro v w hv hw
    by_contra hdet
    have hv₀ : v ≠ 0 := fun he ↦ hdet (by simp [he, determinant])
    obtain ⟨d, -, hd⟩ := h v w hv hw hv₀ (.inr hdet)
    exact hd _ _ (eq_smul_add_smul_of_determinant_ne_zero hdet)
  · intro v hv hv₀
    have hzero : S p δ 0 := ⟨FrameShift.zero _ _ _, by simpa using hδ.1⟩
    obtain ⟨d, hd, hne⟩ := h v 0 hv hzero hv₀ (.inl rfl)
    refine ⟨d, hd, fun he ↦ ?_⟩
    have hdet : determinant v (I * v) ≠ 0 := by
      rw [determinant_I_mul]
      exact mul_ne_zero (by norm_num) (normSq_pos.mpr hv₀).ne'
    apply hne (determinant d (I * v) / determinant v (I * v)) 0
    simpa [he] using eq_smul_add_smul_of_determinant_ne_zero (z := d) hdet

/-- Arbitrarily small margins exclude independent shifts shorter than an eighth
of the margin, for every seed. -/
theorem exists_scale_collinear_frameShifts (hn : n ≠ 0) (p : ℂ) (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∀ v w, S p δ v → S p δ w → determinant v w = 0 := by
  obtain ⟨δ, hδ, h, -⟩ := exists_frameShift_scale_dichotomy hn p hε
  exact ⟨δ, hδ, h⟩

/-- One nonzero short shift at every sufficiently small margin gives arbitrarily
short independent frame shifts at the critical radius itself. -/
theorem hasSmallFrameBasis_of_forall_small_scales (hn : n ≠ 0) (hε : 0 < ε)
    (h : ∀ δ ∈ Ioo 0 ε, ∃ v, S p δ v ∧ v ≠ 0) : HasSmallFrameBasis n R p := by
  intro η hη
  obtain ⟨δ, ⟨hδ, hlt⟩, -, hnext⟩ := exists_frameShift_scale_dichotomy hn p (lt_min hε hη)
  obtain ⟨hδε, hδη⟩ := lt_min_iff.mp hlt
  obtain ⟨v, hv, hv₀⟩ := h δ ⟨hδ, hδε⟩
  obtain ⟨d, hd, hdet⟩ := hnext v hv hv₀
  exact ⟨v, d, hv.1.mono (by linarith), hd.1.mono (by linarith),
    by linarith only [hv.2, hd.2, hδη, hη], hdet⟩

/-- In the absence of independent short shifts at the critical radius, some
arbitrarily small margins exclude even one nonzero short shift. -/
theorem exists_scale_frameShift_eq_zero_of_not_hasSmallFrameBasis (hn : n ≠ 0)
    (hb : ¬ HasSmallFrameBasis n R p) (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∀ d, S p δ d → d = 0 := by
  by_contra! h
  exact hb (hasSmallFrameBasis_of_forall_small_scales hn hε h)

/-- Persistent short shifts below the critical radius yield a critical switch
walk with infinitely many heights in every direction. -/
theorem hasInfiniteSwitchHeights_of_forall_small_scales (hn : n ≠ 0) (hε : 0 < ε)
    (h : ∀ δ ∈ Ioo 0 ε, ∃ v, S p δ v ∧ v ≠ 0) : HasInfiniteSwitchHeights n R p :=
  (hasInfiniteSwitchHeights_iff_hasSmallFrameBasis hn).mpr
    (hasSmallFrameBasis_of_forall_small_scales hn hε h)

end TDCSG.CriticalRadius

end
