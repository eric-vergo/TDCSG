/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ScaleRecoveryBasic
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Recovering the width and folded cut among arbitrary laws

Three raw readings at the first positive multiples of a fixed step identify
the width and a single interior folded cut, against any starting law.
A midpoint cut needs only the first two readings.
-/

@[expose] public section

open Real MeasureTheory

namespace TDCSG.Continuation.ScaleRecovery

open ReciprocalGrid

noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {L W p s : ℝ}

/-- The folding that a raw exit reading sees. -/
def fold (t : ℝ) : ℝ := |1 - 2 * t|

private theorem fold_eq_iff (t s : ℝ) : fold t = fold s ↔ t = s ∨ t = 1 - s := by
  rw [fold, fold, abs_eq_abs]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- The probability distribution of the reflected coordinate. -/
def foldedLaw (μ : Measure ℝ) : Measure ℝ := μ.map fold

theorem foldedLaw_eq_dirac (hs : ∀ᵐ t ∂μ, t = s ∨ t = 1 - s) :
    foldedLaw μ = Measure.dirac (fold s) := by
  rw [foldedLaw, Measure.map_congr (hs.mono fun t ht ↦ (fold_eq_iff t s).mpr ht),
    Measure.map_const, measure_univ, one_smul]

private theorem interior_coord (hW : 0 < W) (hp : 0 < p) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    coord W p s < denominator W p := by
  have h : |1 - 2 * s| < 1 := abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  unfold coord denominator
  rw [cosh_lt_cosh]
  simp only [abs_mul, abs_of_pos hW, abs_of_pos hp]
  nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hW) hp]

private theorem target_data (W p s : ℝ) :
    let C := denominator W p
    let a := raw (Measure.dirac s) W p
    coord W p s = a * C ∧
    raw (Measure.dirac s) W (2 * p) = (2 * a ^ 2 * C ^ 2 - 1) / (2 * C ^ 2 - 1) ∧
    raw (Measure.dirac s) W (3 * p) = (4 * a ^ 3 * C ^ 2 - 3 * a) / (4 * C ^ 2 - 3) := by
  dsimp only
  let C := denominator W p
  let a := raw (Measure.dirac s) W p
  have ha : coord W p s = a * C := by
    unfold a raw FiniteClock.profile
    rw [integral_dirac]
    exact (div_mul_cancel₀ _ (cosh_pos _).ne').symm
  have hc : 1 ≤ C := denominator_one_le W p
  refine ⟨ha, ?_, ?_⟩
  · have he : raw (Measure.dirac s) W (2 * p) * (2 * C ^ 2 - 1) =
        2 * (a * C) ^ 2 - 1 := by
      rw [raw, integral_dirac, FiniteClock.profile]
      rw [show (1 - 2 * s) * W * (2 * p) = 2 * ((1 - 2 * s) * W * p) by ring,
        show W * (2 * p) = 2 * (W * p) by ring, two_mul_cosh, two_mul_cosh]
      change (2 * coord W p s ^ 2 - 1) / (2 * C ^ 2 - 1) * (2 * C ^ 2 - 1) = _
      rw [div_mul_cancel₀ _ (by nlinarith), ha]
    apply (eq_div_iff (by nlinarith : 2 * C ^ 2 - 1 ≠ 0)).mpr
    linear_combination he
  · change raw (Measure.dirac s) W (3 * p) = (4 * a ^ 3 * C ^ 2 - 3 * a) / (4 * C ^ 2 - 3)
    have hp' : 0 < C := by linarith
    have hd : 4 * C ^ 2 - 3 ≠ 0 := by nlinarith
    rw [raw, integral_dirac, FiniteClock.profile,
      show (1 - 2 * s) * W * (3 * p) = 3 * ((1 - 2 * s) * W * p) by ring,
      show W * (3 * p) = 3 * (W * p) by ring, three_mul_cosh, three_mul_cosh]
    change (4 * coord W p s ^ 3 - 3 * coord W p s) / (4 * C ^ 3 - 3 * C) = _
    rw [ha, show 4 * C ^ 3 - 3 * C = C * (4 * C ^ 2 - 3) by ring]
    field_simp [hp'.ne', hd]

private theorem coeffs {C a : ℝ} (hC : 1 ≤ C) :
    let b := (2 * a ^ 2 * C ^ 2 - 1) / (2 * C ^ 2 - 1)
    let e := (4 * a ^ 3 * C ^ 2 - 3 * a) / (4 * C ^ 2 - 3)
    let k := (1 - a ^ 2) / (2 * C ^ 2 - 1)
    let q := a * (3 - 2 * C ^ 2) / (4 * C ^ 2 - 3)
    a ^ 2 - b = k ∧ (1 - b) / 2 = k * C ^ 2 ∧
    e - 2 * a * b + a ^ 3 = -q * k ∧
    3 * (a - e) / 4 + a * b - a = q * k * C ^ 2 := by
  have h₂ : 2 * C ^ 2 - 1 ≠ 0 := by nlinarith
  have h₃ : 4 * C ^ 2 - 3 ≠ 0 := by nlinarith
  dsimp only
  have h₂' : -1 + C ^ 2 * 2 ≠ 0 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [h₂]
    ring
  · field_simp [h₂]
    ring
  all_goals
    field_simp [h₂, h₃]
    ring_nf
    field_simp [h₂, h₂', h₃]
    ring

/-- Exact discrepancy formulas, valid without any assumption on the number of cuts.
The second centered moment and its coordinate-weighted version use the same
center `a * c`, even if the first reading has an error. -/
theorem discrepancies (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (L W p s : ℝ) :
    let c := denominator L p
    let C := denominator W p
    let a := raw (Measure.dirac s) W p
    let δ₁ := raw μ L p - a
    let δ₂ := raw μ L (2 * p) - raw (Measure.dirac s) W (2 * p)
    let δ₃ := raw μ L (3 * p) - raw (Measure.dirac s) W (3 * p)
    let V := (1 - a ^ 2) / (2 * C ^ 2 - 1) * (C ^ 2 - c ^ 2)
    let q := a * c * (3 - 2 * C ^ 2) / (4 * C ^ 2 - 3)
    (∫ t, (coord L p t - a * c) ^ 2 ∂μ) =
      V + (c ^ 2 - 1 / 2) * δ₂ - 2 * a * c ^ 2 * δ₁ ∧
    (∫ t, coord L p t * (coord L p t - a * c) ^ 2 ∂μ) =
      q * V + (c ^ 3 - 3 * c / 4) * δ₃ - 2 * a * c * (c ^ 2 - 1 / 2) * δ₂ +
      ((a * c) ^ 2 + 3 / 4) * c * δ₁ := by
  dsimp only
  let c := denominator L p
  let C := denominator W p
  let a := raw (Measure.dirac s) W p
  let b := raw (Measure.dirac s) W (2 * p)
  let e := raw (Measure.dirac s) W (3 * p)
  let k := (1 - a ^ 2) / (2 * C ^ 2 - 1)
  let q := a * (3 - 2 * C ^ 2) / (4 * C ^ 2 - 3)
  obtain ⟨_, hb, he⟩ := target_data W p s
  obtain ⟨h₁, h₂, h₃, h₄⟩ := coeffs (a := a) (denominator_one_le W p)
  change b = _ at hb
  change e = _ at he
  rw [← hb] at h₁ h₂ h₃ h₄
  rw [← he] at h₃ h₄
  change a ^ 2 - b = k at h₁
  change (1 - b) / 2 = k * C ^ 2 at h₂
  change e - 2 * a * b + a ^ 3 = -q * k at h₃
  change 3 * (a - e) / 4 + a * b - a = q * k * C ^ 2 at h₄
  obtain ⟨hm₁, hm₂, hm₃⟩ := moments hμ L p
  obtain ⟨hc₂, hc₃⟩ := centered hμ L p (a * c)
  rw [hc₂, hc₃, hm₃, hm₂, hm₁]
  have hq : a * c * (3 - 2 * C ^ 2) / (4 * C ^ 2 - 3) = c * q := by unfold q; ring
  rw [hq]
  unfold q k a b c C e at *
  constructor
  · linear_combination -(denominator L p) ^ 2 * h₁ + h₂
  · linear_combination (denominator L p) ^ 3 * h₃ + denominator L p * h₄

private theorem target_first_bounds (hW : 0 < W) (hp : 0 < p) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    raw (Measure.dirac s) W p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx : 1 ≤ coord W p s := one_le_cosh _
  have ha := (target_data W p s).1
  have hl := denominator_one_le W p
  refine ⟨pos_of_mul_pos_left (by linarith [ha] : 0 < _ * denominator W p)
    (by linarith), ?_⟩
  have ht := interior_coord hW hp hs
  rw [ha] at ht
  exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using ht) (by linarith)

private theorem square_integrable (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (L p a : ℝ) : Integrable (fun t ↦ (coord L p t - a) ^ 2) μ := by
  apply coord_integrable hμ
  unfold coord
  fun_prop

private theorem square_le_weighted (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1) (L p a : ℝ) :
    (∫ t, (coord L p t - a) ^ 2 ∂μ) ≤
      ∫ t, coord L p t * (coord L p t - a) ^ 2 ∂μ := by
  apply integral_mono (square_integrable hμ _ _ _) (coord_integrable hμ ?_) fun t ↦ ?_
  · unfold coord
    fun_prop
  · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_cosh _)

private theorem support_of_square (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (hW : 0 < W) (hp : 0 < p)
    (he : (∫ t, (coord W p t - coord W p s) ^ 2 ∂μ) = 0) :
    ∀ᵐ t ∂μ, t = s ∨ t = 1 - s := by
  have hh := (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg (coord W p t - coord W p s))
    (square_integrable hμ W p _)).mp he
  filter_upwards [hh] with t ht
  apply (coord_eq_iff hW hp t s).mp
  exact sub_eq_zero.mp (by nlinarith [show (coord W p t - coord W p s) ^ 2 = 0 from ht])

private theorem width_eq (hL : 0 < L) (hW : 0 < W) (hp : 0 < p)
    (he : denominator L p = denominator W p) : L = W :=
  (denominator_strictMonoOn hp).injOn hL.le hW.le he

private theorem first_two (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (hW : 0 < W) (hp : 0 < p) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : raw μ L p = raw (Measure.dirac s) W p)
    (h₂ : raw μ L (2 * p) = raw (Measure.dirac s) W (2 * p)) :
    let c := denominator L p
    let C := denominator W p
    let a := raw (Measure.dirac s) W p
    let k := (1 - a ^ 2) / (2 * C ^ 2 - 1)
    0 < k ∧ c ≤ C ∧
      (∫ t, (coord L p t - a * c) ^ 2 ∂μ) = k * (C ^ 2 - c ^ 2) := by
  intro c C a k
  have hc := denominator_one_le L p
  have hC := denominator_one_le W p
  have ha := target_first_bounds hW hp hs
  have hk : 0 < k := div_pos (by nlinarith [ha.1, ha.2]) (by nlinarith)
  have hV := (discrepancies hμ L W p s).1
  rw [sub_eq_zero.mpr h₁, sub_eq_zero.mpr h₂, mul_zero, mul_zero, add_zero, sub_zero] at hV
  change _ = k * (C ^ 2 - c ^ 2) at hV
  have hn : 0 ≤ k * (C ^ 2 - c ^ 2) := hV ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
  have hsq := nonneg_of_mul_nonneg_right hn hk
  exact ⟨hk, by nlinarith [sq_nonneg (c - C)], hV⟩

private theorem third_coefficient_lt {c C a : ℝ} (hc : 1 ≤ c) (hcC : c ≤ C)
    (hC : 1 < C) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    a * c * (3 - 2 * C ^ 2) / (4 * C ^ 2 - 3) < 1 := by
  apply (div_lt_one (by nlinarith)).mpr
  by_cases ht : 0 ≤ 3 - 2 * C ^ 2
  · have hm : a * c ≤ C := (mul_le_of_le_one_left (by linarith) ha.2.le).trans hcC
    have hpoly : C * (3 - 2 * C ^ 2) < 4 * C ^ 2 - 3 := by
      have hk : 0 < (C - 1) * (2 * C ^ 2 + 6 * C + 3) := by positivity
      nlinarith only [hk]
    exact (mul_le_mul_of_nonneg_right hm ht).trans_lt hpoly
  · have hn := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha.1.le (by linarith : 0 ≤ c)) (le_of_not_ge ht)
    nlinarith

/-- Three equally spaced positive raw readings of an interior single cut identify
the width and the complete folded law among all probability laws on `[0,1]`. -/
theorem three_readings (hL : 0 < L) (hW : 0 < W) (hp : 0 < p) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : raw μ L p = raw (Measure.dirac s) W p)
    (h₂ : raw μ L (2 * p) = raw (Measure.dirac s) W (2 * p))
    (h₃ : raw μ L (3 * p) = raw (Measure.dirac s) W (3 * p)) :
    L = W ∧ ∀ᵐ t ∂μ, t = s ∨ t = 1 - s := by
  let C := denominator W p
  let c := denominator L p
  let a := raw (Measure.dirac s) W p
  let k := (1 - a ^ 2) / (2 * C ^ 2 - 1)
  let V := k * (C ^ 2 - c ^ 2)
  let q := a * c * (3 - 2 * C ^ 2) / (4 * C ^ 2 - 3)
  obtain ⟨hk, hcC, hV⟩ := first_two hμ hW hp hs h₁ h₂
  change 0 < k at hk
  change (∫ t, (coord L p t - a * c) ^ 2 ∂μ) = V at hV
  have hI := (discrepancies hμ L W p s).2
  rw [sub_eq_zero.mpr h₁, sub_eq_zero.mpr h₂, sub_eq_zero.mpr h₃, mul_zero, mul_zero,
    mul_zero, add_zero, sub_zero, add_zero] at hI
  change (∫ t, coord L p t * (coord L p t - a * c) ^ 2 ∂μ) = q * V at hI
  have hq : q < 1 := third_coefficient_lt (denominator_one_le L p) hcC
    (Real.one_lt_cosh.mpr (mul_pos hW hp).ne') (target_first_bounds hW hp hs)
  have hv := square_le_weighted hμ L p (a * c)
  rw [hV, hI] at hv
  have hz : V = 0 := by
    have hnonneg : 0 ≤ V := hV ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
    by_contra! hne
    have hpos := hnonneg.lt_of_ne hne.symm
    linarith [mul_lt_mul_of_pos_right hq hpos]
  have hc : c = C := by
    have he := (mul_eq_zero.mp hz).resolve_left hk.ne'
    apply (sq_eq_sq₀ (by linarith [denominator_one_le L p])
      (by linarith [denominator_one_le W p])).mp
    linarith
  have hw := width_eq hL hW hp hc
  refine ⟨hw, support_of_square hμ hW hp ?_⟩
  have ht : a * c = coord W p s := hc ▸ (target_data W p s).1.symm
  rw [ht, hw, hz] at hV
  exact hV

/-- A midpoint law requires just the first two raw readings. -/
theorem midpoint_readings (hL : 0 < L) (hW : 0 < W) (hp : 0 < p)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : raw μ L p = raw (Measure.dirac (1 / 2)) W p)
    (h₂ : raw μ L (2 * p) = raw (Measure.dirac (1 / 2)) W (2 * p)) :
    L = W ∧ μ = Measure.dirac (1 / 2) := by
  let a := raw (Measure.dirac (1 / 2)) W p
  have hmid : coord W p (1 / 2) = 1 := by norm_num [coord]
  have ha : a * denominator W p = 1 := (target_data W p (1 / 2)).1.symm.trans hmid
  obtain ⟨_, hc, hV⟩ := first_two hμ hW hp (s := 1 / 2) (by norm_num) h₁ h₂
  have hlow : 1 ≤ moment μ L p 1 := by
    have h := integral_mono (integrable_const (1 : ℝ))
      (coord_integrable hμ (show Continuous (coord L p) by unfold coord; fun_prop))
      (fun t ↦ one_le_cosh ((1 - 2 * t) * L * p))
    simpa [moment, integral_const, probReal_univ] using h
  rw [(moments hμ L p).1, h₁, mul_comm] at hlow
  change 1 ≤ a * denominator L p at hlow
  have hapos : 0 < a := (target_first_bounds hW hp (s := 1 / 2) (by norm_num)).1
  have he : denominator L p = denominator W p :=
    hc.antisymm (le_of_mul_le_mul_left (ha ▸ hlow) hapos)
  have hw := width_eq hL hW hp he
  refine ⟨hw, ?_⟩
  have hv : (∫ t, (coord W p t - coord W p (1 / 2)) ^ 2 ∂μ) = 0 := by
    rw [hw, ← (target_data W p (1 / 2)).1] at hV
    simpa using hV
  have hs := support_of_square hμ hW hp hv
  have hs' : (fun t ↦ t) =ᵐ[μ] (fun _ ↦ (1 / 2 : ℝ)) := hs.mono fun t ht ↦ by
    rcases ht with ht | ht <;> linarith
  simpa [Measure.map_const] using Measure.map_congr hs'

/-- A Dirac starting law has the calibrated single-cut profile. -/
theorem dirac_profile (W s u : ℝ) :
    raw (Measure.dirac s) W u = FiniteClock.profile W (fold s * W) u := by
  rw [raw, integral_dirac, FiniteClock.profile, FiniteClock.profile, fold]
  rcases le_total 0 (1 - 2 * s) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_mul, neg_mul, cosh_neg]

/-- Candidate denominator produced by the double-angle inverse. -/
def denominatorFrom (a b : ℝ) : ℝ := √((1 - b) / (2 * (a ^ 2 - b)))

/-- The recovered width from the first two readings of a certified single cut. -/
def widthFrom (p a b : ℝ) : ℝ := arcosh (denominatorFrom a b) / p

/-- The recovered reflected starting coordinate of a certified single cut. -/
def foldFrom (a b : ℝ) : ℝ := arcosh (a * denominatorFrom a b) / arcosh (denominatorFrom a b)

/-- The formulas return both parameters on any interior single-cut transcript. -/
theorem formulas (hW : 0 < W) (hp : 0 < p) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let a := raw (Measure.dirac s) W p
    let b := raw (Measure.dirac s) W (2 * p)
    widthFrom p a b = W ∧ foldFrom a b = fold s := by
  intro a b
  have hF : 0 ≤ fold s := abs_nonneg _
  have hF' : fold s < 1 := abs_lt.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hBW : fold s * W < W := mul_lt_of_lt_one_left hW hF'
  have hf := (FiniteClock.denominator_sq (mul_nonneg hF hW.le) hBW hp).2
  rw [← dirac_profile, ← dirac_profile] at hf
  change cosh (W * p) ^ 2 = (1 - b) / (2 * (a ^ 2 - b)) at hf
  have hC : denominatorFrom a b = cosh (W * p) := by
    rw [denominatorFrom, ← hf, Real.sqrt_sq (cosh_pos _).le]
  have hx : a * cosh (W * p) = cosh (fold s * W * p) := by
    rw [show a = raw (Measure.dirac s) W p from rfl, dirac_profile, FiniteClock.profile,
      div_mul_cancel₀ _ (cosh_pos _).ne']
  rw [widthFrom, foldFrom, hC, hx, arcosh_cosh (by positivity), arcosh_cosh (by positivity)]
  constructor
  · exact mul_div_cancel_right₀ _ hp.ne'
  · rw [mul_assoc]
    exact mul_div_cancel_right₀ _ (mul_pos hW hp).ne'

/-- The data recover the width and the entire folded probability law. -/
theorem inverse_three (hL : 0 < L) (hW : 0 < W) (hp : 0 < p) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : raw μ L p = raw (Measure.dirac s) W p)
    (h₂ : raw μ L (2 * p) = raw (Measure.dirac s) W (2 * p))
    (h₃ : raw μ L (3 * p) = raw (Measure.dirac s) W (3 * p)) :
    let a := raw μ L p
    let b := raw μ L (2 * p)
    L = widthFrom p a b ∧ foldedLaw μ = Measure.dirac (foldFrom a b) := by
  dsimp only
  obtain ⟨hw, hfold⟩ := three_readings hL hW hp hs hμ h₁ h₂ h₃
  obtain ⟨hf, hf'⟩ := formulas hW hp hs
  rw [h₁, h₂, hf, hf']
  exact ⟨hw, foldedLaw_eq_dirac hfold⟩

/-- For a midpoint certificate the two readings already give the formula for the width. -/
theorem inverse_midpoint (hL : 0 < L) (hW : 0 < W) (hp : 0 < p)
    (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : raw μ L p = raw (Measure.dirac (1 / 2)) W p)
    (h₂ : raw μ L (2 * p) = raw (Measure.dirac (1 / 2)) W (2 * p)) :
    L = widthFrom p (raw μ L p) (raw μ L (2 * p)) ∧ μ = Measure.dirac (1 / 2) := by
  rw [h₁, h₂, (formulas hW hp (s := 1 / 2) (by norm_num)).1]
  exact midpoint_readings hL hW hp hμ h₁ h₂

end

end TDCSG.Continuation.ScaleRecovery
