/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk

import TDCSG.CriticalRadius.SevenUpper
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The order-seven lattice lens

The differences of the three directions of indices `1, -1, 3` generate a lattice.
The closed lens formed by disks of radius `√2` centered at `0` and `-1`
meets every coset of this lattice. The corresponding open lens misses a coset.
-/

@[expose] public section

open Complex
open scoped ComplexConjugate Real

namespace TDCSG.Seven.LatticeWalk

open CriticalRadius

/-- The clockwise generating seventh root. -/
noncomputable def clockwiseRoot : ℂ := Letter.factor 7 .a

/-- The first direction, of index `1`. -/
noncomputable def directionA : ℂ := clockwiseRoot

/-- The second direction, of index `-1`. -/
noncomputable def directionB : ℂ := clockwiseRoot⁻¹

/-- The third direction, of index `3`. -/
noncomputable def directionC : ℂ := clockwiseRoot ^ 3

/-- The vertical lattice generator. -/
noncomputable def verticalStep : ℂ := directionB - directionA

/-- The lattice generator to the next column. -/
noncomputable def columnStep : ℂ := directionA - directionC

/-- The displacement between direction `1` and the first direction. -/
noncomputable def levelStep : ℂ := 1 - directionA

/-- The real part of the first direction. -/
noncomputable def directionAReal : ℝ := directionA.re

/-- The distance of the first direction below the real axis. -/
noncomputable def directionADepth : ℝ := -directionA.im

/-- The distance of the third direction to the left of the imaginary axis. -/
noncomputable def directionCRealMagnitude : ℝ := -directionC.re

/-- The distance of the third direction below the real axis. -/
noncomputable def directionCDepth : ℝ := -directionC.im

/-- The horizontal separation between lattice columns. -/
noncomputable def columnWidth : ℝ := directionAReal + directionCRealMagnitude

/-- The vertical drop between consecutive lattice columns. -/
noncomputable def columnDrop : ℝ := directionADepth - directionCDepth

local notation "c" => directionAReal
local notation "s" => directionADepth
local notation "d" => directionCRealMagnitude
local notation "t" => directionCDepth
local notation "w" => columnWidth
local notation "h" => columnDrop
local notation "θ" => (2 * Real.cos (2 * π / 7) : ℝ)
local notation "ζ" => FoldedWalk.zeta 7

/-- The second direction is the conjugate of the first. -/
theorem directionB_eq_conj : directionB = conj directionA := by
  have hm : directionA * conj directionA = 1 := by
    rw [mul_conj', directionA, clockwiseRoot, Letter.norm_factor]
    norm_num
  exact (eq_inv_of_mul_eq_one_right hm).symm

/-- The second direction is the counterclockwise generating root. -/
theorem directionB_eq_zeta : directionB = FoldedWalk.zeta 7 := by
  rw [directionB_eq_conj, directionA, clockwiseRoot, FoldedWalk.conj_factor_a]

/-- The real part of the first direction. -/
theorem directionA_re : directionA.re = c := rfl

/-- The imaginary part of the first direction. -/
theorem directionA_im : directionA.im = -s := by simp [directionADepth]

/-- The real part of the second direction. -/
theorem directionB_re : directionB.re = c := by rw [directionB_eq_conj, conj_re, directionA_re]

/-- The imaginary part of the second direction. -/
theorem directionB_im : directionB.im = s := by rw [directionB_eq_conj, conj_im, directionADepth]

/-- The real part of the third direction. -/
theorem directionC_re : directionC.re = -d := by simp [directionCRealMagnitude]

/-- The imaginary part of the third direction. -/
theorem directionC_im : directionC.im = -t := by simp [directionCDepth]

/-- The vertical generator has no real part. -/
theorem verticalStep_re : verticalStep.re = 0 := by
  rw [verticalStep, sub_re, directionB_re, directionA_re, sub_self]

/-- The vertical spacing of the lattice. -/
theorem verticalStep_im : verticalStep.im = 2 * s := by
  rw [verticalStep, sub_im, directionB_im, directionA_im]
  ring

/-- The real part of the column generator. -/
theorem columnStep_re : columnStep.re = w := by
  rw [columnStep, sub_re, directionA_re, directionC_re, sub_neg_eq_add, columnWidth]

/-- The imaginary part of the column generator. -/
theorem columnStep_im : columnStep.im = -h := by
  rw [columnStep, sub_im, directionA_im, directionC_im, columnDrop]
  ring

/-- The real displacement of the level-changing direction from the first direction. -/
theorem levelStep_re : levelStep.re = 1 - c := by
  rw [levelStep, sub_re, one_re, directionA_re]

/-- The imaginary displacement of the level-changing direction from the first direction. -/
theorem levelStep_im : levelStep.im = s := by
  rw [levelStep, sub_im, one_im, directionADepth, zero_sub]

/-- The real part of an integer combination of the lattice generators. -/
theorem lattice_combination_re (m n : ℤ) :
    (m • verticalStep + n • columnStep).re = (n : ℝ) * w := by
  simp [zsmul_eq_mul, mul_re, verticalStep_re, columnStep_re]

/-- The imaginary part of an integer combination of the lattice generators. -/
theorem lattice_combination_im (m n : ℤ) :
    (m • verticalStep + n • columnStep).im = (m : ℝ) * (2 * s) - (n : ℝ) * h := by
  simp only [zsmul_eq_mul, add_im, mul_im, intCast_re, intCast_im, verticalStep_im, columnStep_im]
  ring

private theorem directionAReal_eq : c = θ / 2 := by
  rw [← directionA_re, ← conj_re, ← directionB_eq_conj, directionB_eq_zeta, Coeffs.zeta_re]

private theorem directionC_eq : directionC = ((θ : ℂ) ^ 2 - 1) * directionA - θ := by
  have hs : directionA + directionB = (θ : ℂ) := by
    rw [directionB_eq_conj, add_conj, directionA_re, directionAReal_eq]
    push_cast
    ring
  have hm : directionA * directionB = 1 := by
    rw [directionB_eq_conj, mul_conj', show ‖directionA‖ = 1 from Letter.norm_factor 7 .a]
    norm_num
  have hsq : directionA ^ 2 = (θ : ℂ) * directionA - 1 := by
    linear_combination directionA * hs - hm
  change directionA ^ 3 = _
  linear_combination (directionA + (θ : ℂ)) * hsq

private theorem directionCRealMagnitude_eq : d = (θ ^ 2 + θ - 1) / 2 := by
  rw [directionCRealMagnitude, directionC_eq]
  simp only [← ofReal_pow, ← ofReal_one, ← ofReal_sub, sub_re, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, directionA_re, directionAReal_eq]
  linear_combination -(1 / 2 : ℝ) * theta_polynomial

private theorem directionCDepth_eq : t = (θ ^ 2 - 1) * s := by
  rw [directionCDepth, directionC_eq]
  simp only [← ofReal_pow, ← ofReal_one, ← ofReal_sub, sub_im, mul_im, ofReal_re, ofReal_im,
    zero_mul, add_zero, sub_zero, directionA_im]
  ring

/-- The squared real and imaginary coordinates of the first direction sum to one. -/
theorem directionA_unit_coords : c ^ 2 + s ^ 2 = 1 := by
  have hs := Complex.sq_norm_sub_sq_re directionA
  rw [show ‖directionA‖ = 1 from Letter.norm_factor 7 .a, directionA_re, directionA_im] at hs
  nlinarith only [hs]

/-- The squared real and imaginary coordinates of the third direction sum to one. -/
theorem directionC_unit_coords : d ^ 2 + t ^ 2 = 1 := by
  have hs := Complex.sq_norm_sub_sq_re directionC
  have hn : ‖directionC‖ = 1 := by
    rw [directionC, norm_pow, clockwiseRoot, Letter.norm_factor, one_pow]
  rw [hn, directionC_re, directionC_im] at hs
  nlinarith only [hs]

private theorem directionADepth_pos : 0 < s := by
  have hζ : ζ = exp ((↑(2 * π / 7 : ℝ) : ℂ) * I) := by
    rw [FoldedWalk.zeta_eq_exp]
    congr 1
    push_cast
    ring
  rw [← directionB_im, directionB_eq_zeta, hζ, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- Rational bounds for the real part of the first direction. -/
theorem directionAReal_bounds : 0.623489801 < c ∧ c < 0.623489802 := by
  rw [directionAReal_eq]
  exact ⟨by linarith only [Coeffs.theta_bounds.1], by linarith only [Coeffs.theta_bounds.2]⟩

/-- Rational bounds for the depth of the first direction. -/
theorem directionADepth_bounds : 0.7818314 < s ∧ s < 0.7818315 := by
  have hlo := pow_lt_pow_left₀ directionAReal_bounds.1 (by norm_num) (n := 2) (by decide)
  have hc : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 0.623489801).trans directionAReal_bounds.1.le
  have hhi := pow_lt_pow_left₀ directionAReal_bounds.2 hc (n := 2) (by decide)
  refine ⟨(sq_lt_sq₀ (by norm_num) directionADepth_pos.le).1 ?_,
    (sq_lt_sq₀ directionADepth_pos.le (by norm_num)).1 ?_⟩ <;>
    nlinarith only [hlo, hhi, directionA_unit_coords]

/-- Rational bounds for the magnitude of the real part of the third direction. -/
theorem directionCRealMagnitude_bounds : 0.90096886 < d ∧ d < 0.90096887 := by
  have hθ : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1.246979603717467).trans Coeffs.theta_bounds.1.le
  have hlo := pow_lt_pow_left₀ Coeffs.theta_bounds.1 (by norm_num) (n := 2) (by decide)
  have hhi := pow_lt_pow_left₀ Coeffs.theta_bounds.2 hθ (n := 2) (by decide)
  rw [directionCRealMagnitude_eq]
  exact ⟨by linarith only [hlo, Coeffs.theta_bounds.1],
    by linarith only [hhi, Coeffs.theta_bounds.2]⟩

/-- Rational bounds for the depth of the third direction. -/
theorem directionCDepth_bounds : 0.4338837 < t ∧ t < 0.4338838 := by
  have hθ := pow_lt_pow_left₀ Coeffs.theta_bounds.1 (by norm_num) (n := 2) (by decide)
  have ht : 0 < t := by
    rw [directionCDepth_eq]
    exact mul_pos (by linarith only [hθ]) directionADepth_pos
  have hlo := pow_lt_pow_left₀ directionCRealMagnitude_bounds.1 (by norm_num) (n := 2) (by decide)
  have hd : 0 ≤ d := (by norm_num : (0 : ℝ) ≤ 0.90096886).trans directionCRealMagnitude_bounds.1.le
  have hhi := pow_lt_pow_left₀ directionCRealMagnitude_bounds.2 hd (n := 2) (by decide)
  refine ⟨(sq_lt_sq₀ (by norm_num) ht.le).1 ?_, (sq_lt_sq₀ ht.le (by norm_num)).1 ?_⟩ <;>
    nlinarith only [hlo, hhi, directionC_unit_coords]

/-- Rational bounds for the horizontal separation between lattice columns. -/
theorem columnWidth_bounds : 1.5244586 < w ∧ w < 1.5244587 := by
  unfold columnWidth
  exact ⟨by linarith only [directionAReal_bounds.1, directionCRealMagnitude_bounds.1],
    by linarith only [directionAReal_bounds.2, directionCRealMagnitude_bounds.2]⟩

/-- Rational bounds for the vertical drop between consecutive lattice columns. -/
theorem columnDrop_bounds : 0.3479476 < h ∧ h < 0.3479478 := by
  unfold columnDrop
  exact ⟨by linarith only [directionADepth_bounds.1, directionCDepth_bounds.2],
    by linarith only [directionADepth_bounds.2, directionCDepth_bounds.1]⟩

/-- The lattice generated by the vertical step and the step to the next column. -/
noncomputable def lattice : AddSubgroup ℂ where
  carrier := {z | ∃ m n : ℤ, z = m • verticalStep + n • columnStep}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m + m', n + n', ?_⟩
    simp only [add_zsmul]
    abel
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by simp only [neg_zsmul, neg_add]⟩

/-- A lattice element is an integer combination of the two generators. -/
theorem mem_lattice {z : ℂ} : z ∈ lattice ↔ ∃ m n : ℤ, z = m • verticalStep + n • columnStep :=
  Iff.rfl

private noncomputable def lensAbscissa : ℝ := c + (θ ^ 2 - 1) - 1 / 2

local notation "u" => lensAbscissa

private theorem lensAbscissa_bounds : 0 < u ∧ u < w / 2 := by
  have hθ : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 1.246979603717467).trans Coeffs.theta_bounds.1.le
  have hlo := pow_lt_pow_left₀ Coeffs.theta_bounds.1 (by norm_num) (n := 2) (by decide)
  have hhi := pow_lt_pow_left₀ Coeffs.theta_bounds.2 hθ (n := 2) (by decide)
  unfold lensAbscissa
  exact ⟨by linarith only [hlo, directionAReal_bounds.1],
    by linarith only [hhi, directionAReal_bounds.2, columnWidth_bounds.1]⟩

private theorem offset_mul : (θ ^ 2 - 1) * (2 * c + (θ ^ 2 - 1)) = 1 := by
  rw [directionAReal_eq]
  linear_combination θ * theta_polynomial

private theorem first_contact : (u + 1 / 2) ^ 2 + s ^ 2 = 2 := by
  unfold lensAbscissa
  linear_combination directionA_unit_coords + offset_mul

private theorem second_contact : (w - u + 1 / 2) ^ 2 + t ^ 2 = 2 := by
  have hoff : 2 * (1 + w) * (θ ^ 2 - 1) = 1 + 2 * d := by
    rw [columnWidth, directionAReal_eq, directionCRealMagnitude_eq]
    linear_combination (θ + 1) * theta_polynomial
  unfold lensAbscissa columnWidth at *
  linear_combination directionC_unit_coords + offset_mul - hoff

private noncomputable def shiftedReal (z : ℂ) : ℝ := z.re + 1 / 2

private noncomputable def lensEnergy (x y : ℝ) : ℝ := (|x| + 1 / 2) ^ 2 + y ^ 2

private theorem lensEnergy_mono {x x' y y' : ℝ} (hx : |x| ≤ |x'|) (hy : |y| ≤ |y'|) :
    lensEnergy x y ≤ lensEnergy x' y' := by
  have hx' := pow_le_pow_left₀ (show 0 ≤ |x| + 1 / 2 by positivity) (add_le_add_left hx _) 2
  have hy' := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs, sq_abs] at hy'
  exact add_le_add hx' hy'

private theorem max_sq_norm_eq_lensEnergy (z : ℂ) :
    max (‖z‖ ^ 2) (‖z + 1‖ ^ 2) = lensEnergy (shiftedReal z) z.im := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    ring
  have hz' : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im, add_zero]
    ring
  rw [hz, hz', lensEnergy, shiftedReal]
  rcases le_or_gt 0 (z.re + 1 / 2) with hp | hn
  · rw [abs_of_nonneg hp, max_eq_right (by nlinarith only [hp])]
    ring
  · rw [abs_of_neg hn, max_eq_left (by nlinarith only [hn])]
    ring

private theorem norm_le_sqrt_two_of_lensEnergy_le {z : ℂ}
    (hz : lensEnergy (shiftedReal z) z.im ≤ 2) : ‖z‖ ≤ Real.sqrt 2 ∧ ‖z + 1‖ ≤ Real.sqrt 2 := by
  rw [← max_sq_norm_eq_lensEnergy, ← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hz
  exact (max_le_iff.mp hz).imp
    ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1)
    ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1)

private theorem sqrt_two_le_norm_of_le_lensEnergy {z : ℂ}
    (hz : 2 ≤ lensEnergy (shiftedReal z) z.im) : Real.sqrt 2 ≤ ‖z‖ ∨ Real.sqrt 2 ≤ ‖z + 1‖ := by
  rw [← max_sq_norm_eq_lensEnergy, ← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hz
  exact (le_max_iff.mp hz).imp
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1)
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1)

private noncomputable def latticeTranslate (z : ℂ) (m n : ℤ) : ℂ :=
  z + (m • verticalStep + n • columnStep)

private theorem latticeTranslate_sub_mem (z : ℂ) (m n : ℤ) :
    latticeTranslate z m n - z ∈ lattice := by
  rw [latticeTranslate, add_sub_cancel_left]
  exact mem_lattice.mpr ⟨m, n, rfl⟩

private theorem latticeTranslate_shiftedReal (z : ℂ) (m n : ℤ) :
    shiftedReal (latticeTranslate z m n) = shiftedReal z + (n : ℝ) * w := by
  rw [latticeTranslate, shiftedReal, shiftedReal, add_re, lattice_combination_re]
  ring

private theorem latticeTranslate_im (z : ℂ) (m n : ℤ) :
    (latticeTranslate z m n).im = z.im + (m : ℝ) * (2 * s) - (n : ℝ) * h := by
  rw [latticeTranslate, add_im, lattice_combination_im]
  ring

private theorem exists_vertical_translate (z : ℂ) (n : ℤ) :
    ∃ m : ℤ, |(latticeTranslate z m n).im| ≤ s := by
  have hs : 0 < 2 * s := by have := directionADepth_pos; positivity
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hs (z.im - (n : ℝ) * h) (-s)
  simp only [Set.mem_Ico, zsmul_eq_mul] at hm
  exact ⟨m, abs_le.mpr (by rw [latticeTranslate_im]; constructor <;> linarith [hm.1, hm.2])⟩

private theorem lensEnergy_le_of_abs_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    lensEnergy x y ≤ (a + 1 / 2) ^ 2 + b ^ 2 := by
  have ha := (abs_nonneg x).trans hx
  have hb := (abs_nonneg y).trans hy
  simpa only [lensEnergy, abs_of_nonneg ha] using
    (lensEnergy_mono (x := x) (x' := a) (y := y) (y' := b)
      (by rwa [abs_of_nonneg ha]) (by rwa [abs_of_nonneg hb]))

private theorem interpolate_sq_le {a x₀ x₁ y₀ y₁ : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (h₀ : x₀ ^ 2 + y₀ ^ 2 = 2) (h₁ : x₁ ^ 2 + y₁ ^ 2 = 2) :
    ((1 - a) * x₀ + a * x₁) ^ 2 + ((1 - a) * y₀ + a * y₁) ^ 2 ≤ 2 := by
  have ha : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
  have hgap : 0 ≤ a * (1 - a) * ((x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2) := by positivity
  calc
    _ = (1 - a) * (x₀ ^ 2 + y₀ ^ 2) + a * (x₁ ^ 2 + y₁ ^ 2)
        - a * (1 - a) * ((x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2) := by ring
    _ ≤ 2 := by rw [h₀, h₁]; linarith only [hgap]

private theorem exists_lens_translate_of_middle {z : ℂ}
    (hlo : u < shiftedReal z) (hhi : shiftedReal z < w - u) :
    ∃ m n : ℤ,
      lensEnergy (shiftedReal (latticeTranslate z m n)) (latticeTranslate z m n).im ≤ 2 := by
  let x := shiftedReal z
  have hu := lensAbscissa_bounds
  have hgap : 0 < w - 2 * u := by linarith only [hu.2]
  let a := (x - u) / (w - 2 * u)
  have ha₀ : 0 ≤ a := div_nonneg (sub_nonneg.mpr hlo.le) hgap.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ hgap).mpr (by linarith only [hhi])
  have hx : x = (1 - a) * u + a * (w - u) := by
    have ha : a * (w - 2 * u) = x - u := div_mul_cancel₀ _ (ne_of_gt hgap)
    linear_combination -ha
  let b := (1 - a) * s + a * t
  let b' := a * s + (1 - a) * t
  have hsum : b + b' = 2 * s - h := by dsimp only [b, b', columnDrop]; ring
  have ht : h < t := by linarith only [columnDrop_bounds.2, directionCDepth_bounds.1]
  have hts : t ≤ s := by linarith only [directionCDepth_bounds.2, directionADepth_bounds.1]
  have hb : h ≤ b := ht.le.trans (by
    dsimp only [b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hts)])
  have hb' : t ≤ b' := by
    dsimp only [b']
    nlinarith only [mul_nonneg ha₀ (sub_nonneg.mpr hts)]
  have hcol₀ : (x + 1 / 2) ^ 2 + b ^ 2 ≤ 2 := by
    have he : (1 - a) * (u + 1 / 2) + a * (w - u + 1 / 2) = x + 1 / 2 := by rw [hx]; ring
    simpa only [he] using interpolate_sq_le ha₀ ha₁ first_contact second_contact
  have hcol₁ : (w - x + 1 / 2) ^ 2 + b' ^ 2 ≤ 2 := by
    have he : (1 - a) * (w - u + 1 / 2) + a * (u + 1 / 2) = w - x + 1 / 2 := by rw [hx]; ring
    simpa only [he, add_comm ((1 - a) * t)] using
      interpolate_sq_le ha₀ ha₁ second_contact first_contact
  have hx₀ : 0 ≤ x := hu.1.le.trans hlo.le
  have hx₁ : x ≤ w := by linarith only [hhi, hu.1]
  obtain ⟨m, hm⟩ := exists_vertical_translate z 0
  let y := (latticeTranslate z m 0).im
  have hy : -s ≤ y ∧ y ≤ s := abs_le.mp hm
  have hfit {k : ℤ} (hk : |(latticeTranslate z k (-1)).im| ≤ b') :
      lensEnergy (shiftedReal (latticeTranslate z k (-1))) (latticeTranslate z k (-1)).im ≤ 2 := by
    apply (lensEnergy_le_of_abs_le ?_ hk).trans hcol₁
    rw [latticeTranslate_shiftedReal]
    norm_num
    change |x + -w| ≤ w - x
    rw [← sub_eq_add_neg, abs_of_nonpos (sub_nonpos.mpr hx₁), neg_sub]
  rcases le_or_gt |y| b with hwithin | houtside
  · refine ⟨m, 0, (lensEnergy_le_of_abs_le ?_ hwithin).trans hcol₀⟩
    rw [latticeTranslate_shiftedReal]
    simp [x, abs_of_nonneg hx₀]
  · have hcases : y < -b ∨ b < y := by
      by_contra! hn
      exact houtside.not_ge (abs_le.mpr hn)
    have him : y = z.im + (m : ℝ) * (2 * s) := by
      simp [y, latticeTranslate_im]
    rcases hcases with hbelow | habove
    · have htranslate : (latticeTranslate z m (-1)).im = y + h := by
        rw [latticeTranslate_im, him]
        push_cast
        ring
      have hlow : -b' ≤ y + h := by linarith only [hy.1, hb', show h = s - t from rfl]
      have hhigh : y + h ≤ b' := by linarith only [hbelow, hb, hb', directionCDepth_bounds.1]
      exact ⟨m, -1, hfit (htranslate ▸ abs_le.mpr ⟨hlow, hhigh⟩)⟩
    · have htranslate : (latticeTranslate z (m - 1) (-1)).im = y + h - 2 * s := by
        rw [latticeTranslate_im, him]
        push_cast
        ring
      have hlow : -b' ≤ y + h - 2 * s := by linarith only [habove, hsum]
      have hhigh : y + h - 2 * s ≤ b' := by
        linarith only [hy.2, hb', directionCDepth_bounds.1, show h = s - t from rfl]
      exact ⟨m - 1, -1, hfit (htranslate ▸ abs_le.mpr ⟨hlow, hhigh⟩)⟩

private theorem exists_lens_translate_of_strip {z : ℂ} (hx₀ : 0 ≤ shiftedReal z)
    (hx₁ : shiftedReal z ≤ w) :
    ∃ m n : ℤ,
      lensEnergy (shiftedReal (latticeTranslate z m n)) (latticeTranslate z m n).im ≤ 2 := by
  rcases le_or_gt (shiftedReal z) u with hlo | hlo
  · obtain ⟨m, hm⟩ := exists_vertical_translate z 0
    refine ⟨m, 0, (lensEnergy_le_of_abs_le ?_ hm).trans first_contact.le⟩
    rw [latticeTranslate_shiftedReal]
    simpa only [Int.cast_zero, zero_mul, add_zero, abs_of_nonneg hx₀] using hlo
  rcases le_or_gt (w - u) (shiftedReal z) with hhi | hhi
  · obtain ⟨m, hm⟩ := exists_vertical_translate z (-1)
    refine ⟨m, -1, (lensEnergy_le_of_abs_le ?_ hm).trans first_contact.le⟩
    rw [latticeTranslate_shiftedReal]
    norm_num
    rw [← sub_eq_add_neg, abs_of_nonpos (sub_nonpos.mpr hx₁)]
    linarith only [hhi]
  exact exists_lens_translate_of_middle hlo hhi

/-- The closed radius-`√2` lens around `0` and `-1` meets every coset of the lattice. -/
theorem exists_lens_translate (z : ℂ) :
    ∃ y : ℂ, y - z ∈ lattice ∧ ‖y‖ ≤ Real.sqrt 2 ∧ ‖y + 1‖ ≤ Real.sqrt 2 := by
  have hw : 0 < w := by linarith only [columnWidth_bounds.1]
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hw (shiftedReal z) 0
  simp only [Set.mem_Ico, zero_add, zsmul_eq_mul] at hn
  let z' := latticeTranslate z 0 n
  have hx : 0 ≤ shiftedReal z' ∧ shiftedReal z' ≤ w := by
    dsimp only [z']
    rw [latticeTranslate_shiftedReal]
    exact ⟨hn.1, hn.2.le⟩
  obtain ⟨m, n', hfit⟩ := exists_lens_translate_of_strip hx.1 hx.2
  let y := latticeTranslate z' m n'
  have hyz : y - z ∈ lattice := by
    rw [← sub_add_sub_cancel y z' z]
    exact lattice.add_mem (latticeTranslate_sub_mem z' m n') (latticeTranslate_sub_mem z 0 n)
  exact ⟨y, hyz, norm_le_sqrt_two_of_lensEnergy_le hfit⟩

private theorem lensEnergy_ge_two_of_columnWidth_le {x y : ℝ} (hx : w ≤ |x|) :
    2 ≤ lensEnergy x y := by
  have hw : 1 < w := by linarith only [columnWidth_bounds.1]
  have hsq := pow_le_pow_left₀ (show 0 ≤ w + 1 / 2 by linarith) (add_le_add_left hx (1 / 2)) 2
  unfold lensEnergy
  nlinarith only [hw, hsq, sq_nonneg (w - 1), sq_nonneg y]

/-- The open radius-`√2` lens around `0` and `-1` misses a coset of the lattice. -/
theorem exists_lens_obstruction :
    ∃ z : ℂ, ∀ y : ℂ, y - z ∈ lattice → Real.sqrt 2 ≤ ‖y‖ ∨ Real.sqrt 2 ≤ ‖y + 1‖ := by
  let z : ℂ := ⟨u - 1 / 2, s⟩
  have hz : shiftedReal z = u := by simp [z, shiftedReal]
  have hzi : z.im = s := rfl
  refine ⟨z, fun y hy ↦ sqrt_two_le_norm_of_le_lensEnergy ?_⟩
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hy
  have hy : y = latticeTranslate z m n := by rw [latticeTranslate, ← hmn]; abel
  rw [hy, latticeTranslate_shiftedReal, latticeTranslate_im, hz, hzi]
  have hs := directionADepth_pos
  have ht : 0 < t := by linarith only [directionCDepth_bounds.1]
  have hu := lensAbscissa_bounds
  have hw : 0 ≤ w := by linarith only [columnWidth_bounds.1]
  rcases eq_or_ne n 0 with rfl | hn₀
  · have hym : s ≤ |s + (m : ℝ) * (2 * s)| := by
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        exact le_abs.mpr (.inl (by linarith only [mul_nonneg hm' hs.le]))
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        exact le_abs.mpr (.inr (by linarith only [
          mul_le_mul_of_nonneg_right hm' (by linarith : 0 ≤ 2 * s)]))
    have henergy : lensEnergy u s = 2 := by
      simpa only [lensEnergy, abs_of_pos hu.1] using first_contact
    norm_num
    calc
      2 = lensEnergy u s := henergy.symm
      _ ≤ _ := lensEnergy_mono le_rfl (by simpa only [abs_of_pos hs] using hym)
  rcases eq_or_ne n (-1) with rfl | hn₁
  · have hx : |u - w| = w - u := by rw [abs_of_neg (by linarith [hu.2] : u - w < 0)]; ring
    have hym : t ≤ |s + (m : ℝ) * (2 * s) + h| := by
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        exact le_abs.mpr (.inl (by linarith only [columnDrop_bounds.1, directionADepth_bounds.1,
          directionCDepth_bounds.2, mul_nonneg hm' hs.le]))
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        exact le_abs.mpr (.inr (by
          rw [columnDrop]
          linarith only [mul_le_mul_of_nonneg_right hm' (by linarith : 0 ≤ 2 * s)]))
    have hwu : 0 ≤ w - u := by linarith only [hu.2, hw]
    have henergy : lensEnergy (w - u) t = 2 := by
      simpa only [lensEnergy, abs_of_nonneg hwu] using second_contact
    norm_num
    rw [← sub_eq_add_neg]
    calc
      2 = lensEnergy (w - u) t := henergy.symm
      _ ≤ _ := lensEnergy_mono (by rw [hx, abs_of_nonneg hwu])
        (by simpa only [abs_of_pos ht] using hym)
  apply lensEnergy_ge_two_of_columnWidth_le
  rcases le_or_gt n (-2) with hn | hn
  · have hn' : (n : ℝ) ≤ -2 := by exact_mod_cast hn
    exact le_abs.mpr (.inr (by linarith only [hu.2, hw, mul_le_mul_of_nonneg_right hn' hw]))
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact le_abs.mpr (.inl (by linarith only [hu.1, mul_le_mul_of_nonneg_right hn' hw]))

end TDCSG.Seven.LatticeWalk

end
