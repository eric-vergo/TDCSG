/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicTorusField
public import TDCSG.CriticalRadius.CubicTorusRank

/-!
# Tiny integral sides for a fixed planar rotation

Treat the real and imaginary parts of a sheared torus mark as one row of coefficients.
A subsequence with tiny jumps still supplies two independent rows.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicTorus

open Set Submodule CubicRank QuarticTracks

variable {N : ℕ} {S : Set ℂ} {a ε : ℝ} {v w : ℂ}

open Complex

private def Allowed (S : Set ℂ) (a : ℝ) (v z : ℂ) : Prop :=
  z.re • v ∈ span ℤ S ∧ z.im • v ∈ span ℤ S ∧ (a * z.re + a ^ 2 * z.im) • v ∈ span ℤ S

private def row (a t : ℝ) (n : ℕ) : ℂ :=
  0 + Int.fract (n * (a * t)) • (1 : ℂ) + Int.fract (n * t) • (I - (a : ℂ))

private theorem allowed {t : ℝ} (hv : v ∈ span ℤ S) (ha : a • v ∈ span ℤ S)
    (ht : t • v ∈ span ℤ S) (hz : (a ^ 2 * t) • v ∈ span ℤ S) (i j : ℕ) :
    Allowed S a v (row a t i - row a t j) := by
  have hm (n : ℕ) : Allowed S a v (row a t n) := by
    have hr : (row a t n).re = (⌊(n : ℝ) * t⌋ : ℝ) * a - ⌊(n : ℝ) * (a * t)⌋ := by
      simp [row, Int.fract, -Int.self_sub_floor]
      ring
    have hi : (row a t n).im = (n : ℝ) * t - ⌊(n : ℝ) * t⌋ := by
      simp [row, Int.fract, -Int.self_sub_floor]
    have he : a * (row a t n).re + a ^ 2 * (row a t n).im =
        n * (a ^ 2 * t) - ⌊(n : ℝ) * (a * t)⌋ * a := by
      rw [hr, hi]
      ring
    unfold Allowed
    rw [he, hr, hi]
    simp only [sub_smul, mul_smul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
    exact ⟨sub_mem (zsmul_mem ha _) (zsmul_mem hv _),
      sub_mem (nsmul_mem ht _) (zsmul_mem hv _),
      sub_mem (nsmul_mem (by rwa [← mul_smul]) _) (zsmul_mem ha _)⟩
  obtain ⟨hi, hi', hi''⟩ := hm i
  obtain ⟨hj, hj', hj''⟩ := hm j
  unfold Allowed
  rw [sub_re, sub_im, mul_sub, mul_sub, sub_add_sub_comm, sub_smul, sub_smul, sub_smul]
  exact ⟨sub_mem hi hj, sub_mem hi' hj', sub_mem hi'' hj''⟩

private theorem small_jumps (a t : ℝ) (hε : 0 < ε) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ z ∈ CubicItinerary.jumps (row a t) f, ‖z‖ < ε := by
  have bound (n : ℕ) : row a t n ∈ Metric.closedBall 0 (1 + ‖I - (a : ℂ)‖) := by
    have aux (x : ℝ) (v : ℂ) : ‖Int.fract x • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
    rw [Metric.mem_closedBall, dist_zero_right, row, zero_add]
    exact (norm_add_le _ _).trans (add_le_add ((aux _ _).trans_eq norm_one) (aux _ _))
  obtain ⟨_, -, g, hg, hc⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq ε hε
  refine ⟨fun i ↦ g (k + i), fun i j hij ↦ hg (by omega), ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [← dist_eq_norm]
  exact hk _ (by omega) _ (by omega)

private theorem select {T : Set ℂ} (h₁ : (1 : ℂ) ∈ span ℚ T)
    (h₂ : I - (a : ℂ) ∈ span ℚ T) :
    ∃ z ∈ T, ∃ u ∈ T, z.re * u.im - z.im * u.re ≠ 0 := by
  have test (s t : ℝ) (h : ∀ z ∈ T, s * z.re + t * z.im = 0)
      (z : ℂ) (hz : z ∈ span ℚ T) : s * z.re + t * z.im = 0 := by
    induction hz using span_induction with
    | mem z hz => exact h z hz
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_re, add_im]
      linarith
    | smul q x _ hx =>
      rw [← Rat.cast_smul_eq_qsmul ℝ, smul_re, smul_im, smul_eq_mul, smul_eq_mul]
      linear_combination (q : ℝ) * hx
  obtain ⟨z, hz, hne⟩ : ∃ z ∈ T, z.re ≠ 0 := by
    by_contra! hn
    simpa using test 1 0 (by simpa using hn) _ h₁
  refine ⟨z, hz, ?_⟩
  by_contra! hn
  have h (u : ℂ) (hu : u ∈ T) : -z.im * u.re + z.re * u.im = 0 := by linarith [hn u hu]
  have hz' : z.im = 0 := by simpa using test _ _ h _ h₁
  exact hne (by simpa [hz'] using test _ _ h _ h₂)

private theorem combine {z u : ℂ} (hi : LinearIndependent ℝ ![v, w])
    (h : z.re * u.im - z.im * u.re ≠ 0) :
    LinearIndependent ℝ ![z.re • v + u.re • w, z.im • v + u.im • w] := by
  refine LinearIndependent.pair_iff.mpr fun s t he ↦ ?_
  rw [smul_add, smul_add, add_add_add_comm, smul_smul, smul_smul, smul_smul, smul_smul,
    ← add_smul, ← add_smul] at he
  obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.mp hi _ _ he
  constructor
  · apply (mul_eq_zero.mp (show s * (z.re * u.im - z.im * u.re) = 0 by
      linear_combination u.im * hx - z.im * hy)).resolve_right h
  · apply (mul_eq_zero.mp (show t * (z.re * u.im - z.im * u.re) = 0 by
      linear_combination z.re * hy - u.re * hx)).resolve_right h

/-- Tiny independent integral sides and their prescribed combined shift. -/
theorem sides_of_directions (hi : LinearIndependent ℚ ![(1 : ℝ), a, a ^ 2])
    {p q r : ℚ} (he : a ^ 2 * (a - p) = q * a + r)
    (hv : v ∈ span ℚ S) (hav : a • v ∈ span ℚ S)
    (hw : w ∈ span ℚ S) (haw : a • w ∈ span ℚ S)
    (hvw : LinearIndependent ℝ ![v, w]) (hε : 0 < ε) :
    ∃ x y : ℂ, ‖x‖ + ‖y‖ < ε ∧ LinearIndependent ℝ ![x, y] ∧
      x ∈ span ℤ S ∧ y ∈ span ℤ S ∧ a • x + a ^ 2 • y ∈ span ℤ S := by
  obtain ⟨c, hc, hv₁, hv₂, hv₃, hv₄⟩ := clear_direction he hv hav
  obtain ⟨d, hd, hw₁, hw₂, hw₃, hw₄⟩ := clear_direction he hw haw
  let V := c • v
  let W := d • w
  have hind : LinearIndependent ℝ ![V, W] := by
    refine LinearIndependent.pair_iff.mpr fun s t ht ↦ ?_
    unfold V W at ht
    rw [smul_smul, smul_smul] at ht
    obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.mp hvw _ _ ht
    exact ⟨(mul_eq_zero.mp hs).resolve_right hc.ne', (mul_eq_zero.mp ht).resolve_right hd.ne'⟩
  let δ := ε / (1 + 2 * (‖V‖ + ‖W‖))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨f, hf, hl⟩ := small_jumps a (a - p) hδ
  let T := CubicItinerary.jumps (row a (a - p)) f
  have hs : span ℚ T = span ℚ {(1 : ℂ), I - (a : ℂ),
      (a * (a - p)) • (1 : ℂ) + (a - p) • (I - (a : ℂ))} :=
    span_jumps (shear hi p) 0 1 (I - (a : ℂ)) hf
  obtain ⟨z, hz, u, hu, hn⟩ := select (T := T) (a := a)
    (by rw [hs]; exact subset_span (by simp)) (by rw [hs]; exact subset_span (by simp))
  refine ⟨z.re • V + u.re • W, z.im • V + u.im • W, ?_, combine hind hn, ?_⟩
  · have bound {s t : ℝ} (hs : |s| ≤ ‖z‖) (ht : |t| ≤ ‖u‖) :
        ‖s • V + t • W‖ ≤ δ * (‖V‖ + ‖W‖) := by
      apply (norm_add_le _ _).trans
      rw [norm_smul s V, norm_smul t W, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (hs.trans (hl z hz).le) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (ht.trans (hl u hu).le) (norm_nonneg _))
    have hδε : δ * (1 + 2 * (‖V‖ + ‖W‖)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [bound (abs_re_le_norm z) (abs_re_le_norm u),
      bound (abs_im_le_norm z) (abs_im_le_norm u)]
  · have hz' : Allowed S a V z := by
      obtain ⟨i, rfl⟩ := hz
      exact allowed hv₁ hv₂ hv₃ hv₄ _ _
    have hu' : Allowed S a W u := by
      obtain ⟨i, rfl⟩ := hu
      exact allowed hw₁ hw₂ hw₃ hw₄ _ _
    refine ⟨add_mem hz'.1 hu'.1, add_mem hz'.2.1 hu'.2.1, ?_⟩
    rw [smul_add, smul_add, add_add_add_comm, smul_smul a z.re, smul_smul _ z.im,
      smul_smul a u.re, smul_smul _ u.im, ← add_smul, ← add_smul]
    exact add_mem hz'.2.2 hu'.2.2

/-- No line is needed for this fixed, genuinely planar motion in the rank-four case. -/
theorem sides (hN : 3 ≤ N) (hd : N.totient = 6)
    (ha : Irrational a) (hk : (a : ℂ) ∈ cyclotomicField N)
    (hS : span ℚ S ≤ (cyclotomicField N).toSubmodule)
    (hr : 4 ≤ Module.finrank ℚ (span ℚ S)) (hl : ¬ Line N (span ℚ S)) (hε : 0 < ε) :
    ∃ x y : ℂ, ‖x‖ + ‖y‖ < ε ∧ LinearIndependent ℝ ![x, y] ∧
      x ∈ span ℤ S ∧ y ∈ span ℤ S ∧ a • x + a ^ 2 • y ∈ span ℤ S := by
  obtain ⟨v, w, hi, hv, hav, hw, haw⟩ := directions hN hd ha hk hS hr hl
  obtain ⟨p, q, r, he⟩ := reduction hN hd ha hk
  exact sides_of_directions (powers hN hd ha hk) he hv hav hw haw hi hε

end TDCSG.CriticalRadius.Sturmian.CubicTorus
