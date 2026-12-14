/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameRateRank
import TDCSG.CriticalRadius.LineDegree

/-!
# Separation in a rational span of short cyclotomic integers

The vector being separated can have unbounded word length. Integrality of that
vector and small generators in a real-independent rational plane suffice.
-/

@[expose] public section

open Complex Set Submodule
open scoped ComplexConjugate

namespace TDCSG.CriticalRadius.FrameRate

variable {N : ℕ} {v w u z : ℂ} {H R : ℝ}

private theorem exchange (hd : determinant u w ≠ 0)
    (hu : u ∈ span ℚ ({v, w} : Set ℂ)) :
    span ℚ ({v, w} : Set ℂ) ≤ span ℚ ({u, w} : Set ℂ) := by
  have hn : u ∉ span ℚ ({w} : Set ℂ) := by
    intro h
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp h
    rw [← Rat.cast_smul_eq_qsmul ℝ] at hd
    apply hd
    simp only [determinant, smul_re, smul_im, smul_eq_mul]
    ring
  exact span_le.mpr (insert_subset_iff.mpr ⟨mem_span_insert_exchange hu hn,
    singleton_subset_iff.mpr (subset_span (by simp))⟩)

private theorem det_swap (v w : ℂ) : determinant w v = -determinant v w := by
  unfold determinant
  ring

/-- A short real basis spanning all the short elements rationally. We can complete
a line using either one or the primitive rotation. -/
theorem short_basis (hN : 3 ≤ N) (hH : 1 ≤ H) (hd : determinant v w ≠ 0)
    {S : Set ℂ} (hS : S ⊆ span ℚ ({v, w} : Set ℂ))
    (hs : ∀ x ∈ S, CyclotomicSize N H x) :
    ∃ a b, CyclotomicSize N H a ∧ CyclotomicSize N H b ∧ determinant a b ≠ 0 ∧
      span ℚ S ≤ span ℚ ({a, b} : Set ℂ) := by
  have hq : CyclotomicSize N H (Letter.factor N .a) := by
    simpa using (CyclotomicSize.factor_pow (n := N) (by omega) 1).mono hH
  have h₁ := (CyclotomicSize.one N).mono hH
  have him := im_factor_a_ne_zero hN
  by_cases hex : ∃ a ∈ S, a ≠ 0
  · obtain ⟨a, ha, ha₀⟩ := hex
    obtain ⟨t, ht, hsub⟩ : ∃ t, determinant a t ≠ 0 ∧ S ⊆ span ℚ ({t, a} : Set ℂ) := by
      by_cases h : determinant a w = 0
      · have h' : determinant a v ≠ 0 := by
          intro h'
          apply ha₀
          have he := eq_smul_add_smul_of_determinant_ne_zero (z := a) hd
          simpa [h, det_swap a v, h'] using he
        have ha' := hS ha
        rw [pair_comm] at ha'
        exact ⟨v, h', by rw [pair_comm]; exact fun _ hx ↦ exchange h' ha' (by
          rw [pair_comm]; exact hS hx)⟩
      exact ⟨w, h, by rw [pair_comm]; exact fun _ hx ↦ exchange h (hS ha) (hS hx)⟩
    by_cases hex' : ∃ b ∈ S, determinant b a ≠ 0
    · obtain ⟨b, hb, hb₀⟩ := hex'
      exact ⟨b, a, hs b hb, hs a ha, hb₀,
        (span_le.mpr hsub).trans (exchange hb₀ (hsub hb))⟩
    have hline (b : ℂ) : span ℚ S ≤ span ℚ ({a, b} : Set ℂ) := by
      apply span_le.mpr
      intro x hx
      obtain ⟨i, j, rfl⟩ := mem_span_pair.mp (hsub hx)
      have he : determinant (i • t + j • a) a = 0 := by_contra fun h ↦ hex' ⟨_, hx, h⟩
      rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ,
        (determinant_smul_add_smul ..).1, det_swap a t] at he
      have hi : i = 0 := by exact_mod_cast (mul_eq_zero.mp he).resolve_right (neg_ne_zero.mpr ht)
      exact mem_span_pair.mpr ⟨j, 0, by simp [hi]⟩
    by_cases hi : a.im = 0
    · have hr : a.re ≠ 0 := fun he ↦ ha₀ (Complex.ext he hi)
      exact ⟨a, _, hs a ha, hq, by simp [determinant, hi, hr, him], hline _⟩
    exact ⟨a, _, hs a ha, h₁, by simp [determinant, hi], hline _⟩
  refine ⟨_, _, h₁, hq, by simp [determinant, him], span_le.mpr ?_⟩
  intro x hx
  rw [show x = 0 from by_contra fun h ↦ hex ⟨x, hx, h⟩]
  exact zero_mem _

private theorem det_eq (v w : ℂ) : (determinant v w : ℂ) = I * (v * conj w - conj v * w) := by
  apply Complex.ext <;> simp [determinant, mul_re, mul_im]
  ring

private theorem det_le (v w : ℂ) : |determinant v w| ≤ 2 * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, det_eq, norm_mul, norm_I, one_mul]
  simpa only [norm_mul, norm_conj, two_mul, add_mul] using norm_sub_le (v * conj w) (conj v * w)

private theorem size_rat (hz : CyclotomicSize N R z)
    (hv : CyclotomicSize N H v) (hw : CyclotomicSize N H w)
    {a b : ℚ} (he : a • v + b • w = z) :
    CyclotomicSize N (|(a : ℝ)| * H + |(b : ℝ)| * H) z := by
  obtain ⟨z, rfl, hi, _⟩ := hz
  obtain ⟨v, rfl, _, hv⟩ := hv
  obtain ⟨w, rfl, _, hw⟩ := hw
  have e : z = (a : cyclotomicField N) * v + (b : cyclotomicField N) * w := by
    apply Subtype.ext
    change (z : ℂ) = (cyclotomicField N).val (↑a * v + ↑b * w)
    rw [map_add, map_mul, map_mul, map_ratCast, map_ratCast]
    simpa only [← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul] using! he.symm
  refine ⟨z, rfl, hi, fun φ ↦ ?_⟩
  rw [e, map_add, map_mul, map_mul, map_ratCast, map_ratCast]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ratCast, norm_ratCast]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv φ) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hw φ) (abs_nonneg _))

private theorem short_pair_gap (hN : 3 ≤ N) (hd : determinant v w ≠ 0)
    (hv : CyclotomicSize N H v) (hw : CyclotomicSize N H w)
    (hz : CyclotomicSize N R z) (hne : z ≠ 0) (hspan : z ∈ span ℚ ({v, w} : Set ℂ)) :
    1 ≤ ‖z‖ * (4 * H ^ 2) ^ (N.totient / 2 - 1) := by
  let e := N.totient / 2 - 1
  let K := 4 * H ^ 2
  have hH := hv.nonneg
  have hK : 0 ≤ K := by unfold K; positivity
  have hdet : 1 ≤ |determinant v w| * K ^ e := by
    have hsize := ((hv.mul hw.conj).sub (hv.conj.mul hw)).mono
      (show H * H + H * H ≤ K by unfold K; nlinarith [sq_nonneg H])
    have hne' : v * conj w - conj v * w ≠ 0 := by
      intro h
      exact hd (ofReal_eq_zero.mp (by rw [det_eq, h, mul_zero]))
    rw [← Real.norm_eq_abs, ← Complex.norm_real, det_eq, norm_mul, norm_I, one_mul]
    exact hsize.one_le_mul_pow hN hne'
  obtain ⟨a, b, he⟩ := mem_span_pair.mp hspan
  have hs := size_rat hz hv hw he
  rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ] at he
  obtain ⟨ha, hb⟩ := determinant_smul_add_smul v w a b
  rw [he] at ha hb
  have hc (x : ℚ) (hx : |(x : ℝ) * determinant v w| ≤ 2 * ‖z‖ * H) :
      |(x : ℝ)| * H ≤ 2 * ‖z‖ * H * K ^ e * H := by
    rw [abs_mul] at hx
    have h := mul_le_mul_of_nonneg_left hdet (abs_nonneg (x : ℝ))
    rw [mul_one, ← mul_assoc] at h
    exact mul_le_mul_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_right hx (by positivity))) hH
  have ha' := hc a (by rw [← ha]; exact (det_le z w).trans (by gcongr; exact hw.norm_le))
  have hb' := hc b (by rw [← hb, det_swap z v, abs_neg]
                       exact (det_le z v).trans (by gcongr; exact hv.norm_le))
  have hbound : |(a : ℝ)| * H + |(b : ℝ)| * H ≤ ‖z‖ * K * K ^ e := by
    refine (add_le_add ha' hb').trans_eq ?_
    unfold K
    ring
  have h := (hs.mono hbound).one_le_mul_pow hN hne
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (Nat.succ_ne_zero e)).mp
  rw [one_pow, pow_succ]
  refine h.trans_eq ?_
  change ‖z‖ * (‖z‖ * K * K ^ e) ^ e = (‖z‖ * K ^ e) ^ e * (‖z‖ * K ^ e)
  simp only [mul_pow]
  ring

/-- A separation bound independent of the coefficients of the integral vector. -/
theorem span_gap (hN : 3 ≤ N) (hH : 1 ≤ H) (hd : determinant v w ≠ 0)
    (hspan : z ∈ span ℚ {u ∈ span ℚ ({v, w} : Set ℂ) | CyclotomicSize N H u})
    (hz : CyclotomicSize N R z) (hne : z ≠ 0) :
    1 ≤ ‖z‖ * (4 * H ^ 2) ^ (N.totient / 2 - 1) := by
  obtain ⟨a, b, ha, hb, hd', hle⟩ := short_basis hN hH hd
    (S := {u ∈ span ℚ ({v, w} : Set ℂ) | CyclotomicSize N H u})
    (fun _ h ↦ h.1) (fun _ h ↦ h.2)
  exact short_pair_gap hN hd' ha hb hz hne (hle hspan)

end TDCSG.CriticalRadius.FrameRate

end
