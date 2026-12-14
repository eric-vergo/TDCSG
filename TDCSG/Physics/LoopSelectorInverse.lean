/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.LoopSelector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Stable inversion of two positive selector errors

Clipping to the physical range preserves the input error bound. The two phases
`1` and `-I` recover both quadratures, including a zero overlap.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.Holography.LoopSelector

open SimplexDetector

/-- Clip an error reading to the range for a unit-input quadrature. -/
def clippedError (m t : ℝ) : ℝ := max (error m (-1)) (min (error m 1) t)

/-- Recover a quadrature from one possibly noisy squared optimum. -/
def readQuadrature (m t : ℝ) : ℝ := Real.sqrt (16 * m ^ 2 * clippedError m t) - 3

/-- Recover the amplitude from the readings at relative phases `1` and `-I`. -/
def readAmplitude (m t₀ t₁ : ℝ) : ℂ := ⟨readQuadrature m t₀, readQuadrature m t₁⟩

theorem error_mono {m x y : ℝ} (hx : -1 ≤ x) (hxy : x ≤ y) : error m x ≤ error m y := by
  unfold error
  have hsum : 0 ≤ 6 + x + y := by linarith
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hsum])
    (by positivity)

private theorem error_range {m x : ℝ} (hx : |x| ≤ 1) :
    error m x ∈ Set.Icc (error m (-1)) (error m 1) :=
  ⟨error_mono le_rfl (abs_le.mp hx).1, error_mono (abs_le.mp hx).1 (abs_le.mp hx).2⟩

private theorem clip_range (m t : ℝ) :
    clippedError m t ∈ Set.Icc (error m (-1)) (error m 1) :=
  ⟨le_max_left _ _, max_le (error_mono le_rfl (by norm_num)) (min_le_left _ _)⟩

private theorem clip_error {m x t ε : ℝ} (hx : |x| ≤ 1) (ht : |t - error m x| ≤ ε) :
    |clippedError m t - error m x| ≤ ε := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  obtain ⟨hlo, hhi⟩ := error_range (m := m) hx
  have hε := (abs_nonneg _).trans ht
  apply abs_le.mpr
  constructor
  · unfold clippedError
    have hm : error m x - ε ≤ min (error m 1) t :=
      le_min (by linarith) (by linarith)
    have := hm.trans (le_max_right (error m (-1)) _)
    linarith
  · unfold clippedError
    have hm : max (error m (-1)) (min (error m 1) t) ≤ error m x + ε :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    linarith

private theorem read_spec {m t : ℝ} (hm : 0 < m) :
    |readQuadrature m t| ≤ 1 ∧ error m (readQuadrature m t) = clippedError m t := by
  obtain ⟨hlo, hhi⟩ := clip_range m t
  have hden : 0 < 16 * m ^ 2 := by positivity
  have hlo' : 4 ≤ 16 * m ^ 2 * clippedError m t := by
    have h : (3 + (-1 : ℝ)) ^ 2 ≤ clippedError m t * (16 * m ^ 2) :=
      (div_le_iff₀ hden).mp hlo
    linarith
  have hhi' : 16 * m ^ 2 * clippedError m t ≤ 16 := by
    have h : clippedError m t * (16 * m ^ 2) ≤ (3 + (1 : ℝ)) ^ 2 :=
      (le_div_iff₀ hden).mp hhi
    linarith
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num] at hlo'
  have h₂ := Real.sqrt_le_sqrt hlo'
  have h₄ := Real.sqrt_le_sqrt hhi'
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h₂
  have hroot : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hroot] at h₄
  refine ⟨abs_le.mpr ⟨by unfold readQuadrature; linarith, by unfold readQuadrature; linarith⟩, ?_⟩
  have h := Real.sq_sqrt (show 0 ≤ 16 * m ^ 2 * clippedError m t by linarith)
  apply (div_eq_iff hden.ne').2
  simpa [error, readQuadrature, mul_comm] using h

/-- The uniform inverse bound on the entire physical interval, including its endpoints. -/
theorem inverse_lipschitz {m x y : ℝ} (hm : 0 < m) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x - y| ≤ 4 * m ^ 2 * |error m x - error m y| := by
  have hden : 0 < 16 * m ^ 2 := by positivity
  have hmin : 4 ≤ 6 + x + y := by linarith [(abs_le.mp hx).1, (abs_le.mp hy).1]
  have hfactor : error m x - error m y = (x - y) * ((6 + x + y) / (16 * m ^ 2)) := by
    unfold error
    rw [← sub_div, ← mul_div_assoc]
    ring_nf
  rw [hfactor, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hden.le)]
  have hlo : 1 ≤ 4 * m ^ 2 * ((6 + x + y) / (16 * m ^ 2)) := by
    rw [← mul_div_assoc, le_div_iff₀ hden]
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hmin)]
  calc
    |x - y| = |x - y| * 1 := (mul_one _).symm
    _ ≤ |x - y| * (4 * m ^ 2 * ((6 + x + y) / (16 * m ^ 2))) :=
      mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
    _ = _ := by ring

/-- A reading of the true squared optimum to error `ε` gives this quadrature bound. -/
theorem readQuadrature_error {m x t ε : ℝ} (hm : 0 < m) (hx : |x| ≤ 1)
    (ht : |t - error m x| ≤ ε) :
    |readQuadrature m t - x| ≤ 4 * m ^ 2 * ε := by
  obtain ⟨hr, he⟩ := read_spec (t := t) hm
  exact (inverse_lipschitz hm hr hx).trans (by
    rw [he]
    exact mul_le_mul_of_nonneg_left (clip_error hx ht) (by positivity))

/-- Bounds both quadratures and the Euclidean error for unequal reading accuracies. -/
theorem readAmplitude_error {m t₀ t₁ ε₀ ε₁ : ℝ} {B : ℂ} (hm : 0 < m) (hB : ‖B‖ ≤ 1)
    (h₀ : |t₀ - error m B.re| ≤ ε₀) (h₁ : |t₁ - error m B.im| ≤ ε₁) :
    ‖readAmplitude m t₀ t₁ - B‖ ≤ 4 * m ^ 2 * Real.sqrt (ε₀ ^ 2 + ε₁ ^ 2) := by
  have hr := readQuadrature_error hm ((Complex.abs_re_le_norm B).trans hB) h₀
  have hi := readQuadrature_error hm ((Complex.abs_im_le_norm B).trans hB) h₁
  have hs₀ : (readQuadrature m t₀ - B.re) ^ 2 ≤ (4 * m ^ 2 * ε₀) ^ 2 :=
    sq_le_sq.mpr (hr.trans (le_abs_self _))
  have hs₁ : (readQuadrature m t₁ - B.im) ^ 2 ≤ (4 * m ^ 2 * ε₁) ^ 2 :=
    sq_le_sq.mpr (hi.trans (le_abs_self _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Complex.sub_re, Complex.sub_im, readAmplitude, ← pow_two]
  nlinarith only [hs₀, hs₁]

/-- Complementary phases also recover one quadrature without a reference. -/
theorem opposite_phase_difference {m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    m ^ 2 * (simplexWeight 0 x ^ 2 / m ^ 2 - simplexWeight 0 (-x) ^ 2 / m ^ 2) = x := by
  unfold simplexWeight
  rw [← sub_div, mul_div_cancel₀]
  · ring
  · exact pow_ne_zero _ hm

/-- A single fixed phase has the same response on two distinct unit amplitudes. -/
theorem one_phase_collision (m : ℝ) {phase : ℂ} (hphase : ‖phase‖ = 1) :
    ∃ B C : ℂ, ‖B‖ = 1 ∧ ‖C‖ = 1 ∧ B ≠ C ∧
      error m (phase * B).re = error m (phase * C).re := by
  let B := (starRingEnd ℂ) phase * Complex.I
  have hB : ‖B‖ = 1 := by simp [B, hphase]
  have hprod : phase * B = Complex.I := by
    dsimp only [B]
    rw [← mul_assoc, Complex.mul_conj', hphase]
    simp
  refine ⟨B, -B, hB, by simpa using hB, ?_, ?_⟩
  · intro h
    have hi := congrArg (phase * ·) h
    rw [mul_neg, hprod] at hi
    have := congrArg Complex.im hi
    norm_num at this
  · simp [mul_neg, hprod]

/-- The balanced reference maximizes the minimum slope among increasing affine
simplex weights with range in `[0,1]` on the quadrature interval. -/
theorem affine_slope_bound {a b : ℝ} (hb : 0 ≤ b) (h : a + b ≤ 1) :
    2 * b * (a - b) ≤ 1 / 4 := by
  nlinarith [mul_nonneg hb (sub_nonneg.mpr h), sq_nonneg (b - 1 / 4)]

/-- Two actual positive selector optima suffice to recover the amplitude of any
unit input pair in the prepared code. -/
theorem recover {ι A H K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {v : A} {s e : ι → A} {k : ℝ} {g : ι → K} {X Y : H}
    (hs : Frame k v s) (he : Orthonormal ℂ e) (hg : Orthonormal ℂ g)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) {E₀ E₁ t₀ t₁ ε₀ ε₁ : ℝ}
    (hE₀ : IsLeast {E | Realizable (labels s e X Y 1 (1 / 2)) g E} E₀)
    (hE₁ : IsLeast {E | Realizable (labels s e X Y (-Complex.I) (1 / 2)) g E} E₁)
    (h₀ : |t₀ - E₀| ≤ ε₀) (h₁ : |t₁ - E₁| ≤ ε₁) :
    ‖readAmplitude (k + 1) t₀ t₁ - ⟪X, Y⟫_ℂ‖ ≤
      4 * (k + 1) ^ 2 * Real.sqrt (ε₀ ^ 2 + ε₁ ^ 2) := by
  have h₀' := hE₀.unique (optimal hs he hg hX hY (phase := 1) (by norm_num))
  have h₁' := hE₁.unique (optimal hs he hg hX hY (phase := -Complex.I) (by simp))
  have hB : ‖⟪X, Y⟫_ℂ‖ ≤ 1 := by
    simpa [hX, hY] using (norm_inner_le_norm X Y : ‖⟪X, Y⟫_ℂ‖ ≤ ‖X‖ * ‖Y‖)
  have him : quadrature X Y (-Complex.I) = (⟪X, Y⟫_ℂ).im := by
    simp [quadrature, Complex.mul_re]
  rw [h₀'] at h₀
  rw [h₁', him] at h₁
  simp only [quadrature, one_mul] at h₀
  exact readAmplitude_error (by linarith [hs.large]) hB h₀ h₁

/-- Recover a controlled unitary amplitude using fixed tags and three right letters. -/
theorem recover_three {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : H} (hX : ‖X‖ = 1) (U : H ≃ₗᵢ[ℂ] H) {E₀ E₁ t₀ t₁ ε₀ ε₁ : ℝ}
    (hE₀ : IsLeast {E | Realizable
      (labels Three.triangle Three.basis X (U X) 1 (1 / 2)) Three.basis E} E₀)
    (hE₁ : IsLeast {E | Realizable
      (labels Three.triangle Three.basis X (U X) (-Complex.I) (1 / 2)) Three.basis E} E₁)
    (h₀ : |t₀ - E₀| ≤ ε₀) (h₁ : |t₁ - E₁| ≤ ε₁) :
    ‖readAmplitude 3 t₀ t₁ - ⟪X, U X⟫_ℂ‖ ≤ 36 * Real.sqrt (ε₀ ^ 2 + ε₁ ^ 2) := by
  have hY : ‖U X‖ = 1 := by rw [U.norm_map, hX]
  simpa only [show (2 + 1 : ℝ) = 3 by norm_num, show (4 * 3 ^ 2 : ℝ) = 36 by norm_num] using
    recover Three.frame Three.orthonormal Three.orthonormal hX hY hE₀ hE₁ h₀ h₁

end TDCSG.Physics.Holography.LoopSelector
