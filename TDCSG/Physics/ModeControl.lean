/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ModeControlIteration
import Mathlib.Tactic

/-! # The two-mode optimum over all finite joint decoders -/

@[expose] public noncomputable section

namespace TDCSG.Physics.ModeControl

open MarkerTilt MarkerOptimum
open scoped ComplexConjugate

variable {q u v b c x y s t : ℝ}

private theorem preferred_cost (q : ℝ) :
    1 - rating q (preferred q) ((1 - 2 * q) * preferred q)
      (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) / 100 = loss q := by
  let d := Real.sqrt (1 / 2)
  let a := preferred q
  let r := 1 - 2 * q
  have hd : d ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ha : a ^ 2 + (r * a) ^ 2 = 1 := preferred_normalized q
  have he : Real.sqrt ((1 + r ^ 2) / 2) = d * (a + r ^ 2 * a) := by
    have h₀ : 0 < a := preferred_pos q
    have h₁ : 0 ≤ d := Real.sqrt_nonneg _
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    symm
    rw [mul_pow, hd]
    linear_combination (1 + r ^ 2) / 2 * ha
  have hf : rating q a (r * a) d d = 82 + 18 * (d * (a + r ^ 2 * a)) := by
    unfold rating
    change (8 * d + d + a) ^ 2 + (1 - q) * (8 * d + d + r * a) ^ 2 +
      q * (8 * d + d - r * a) ^ 2 = _
    unfold r at *
    linarith only [ha, hd]
  change 1 - rating q a (r * a) d d / 100 = 9 / 50 * (1 - Real.sqrt ((1 + r ^ 2) / 2))
  rw [he]
  linarith only [hf]

/-- Optimizing the two modes strictly improves the one-mode minimum. -/
theorem Best.lt_loss (h : Best q u v b c) (hp : 0 < q) (hl : q < 1) :
    1 - rating q u v b c / 100 < loss q := by
  obtain ⟨s, t, hst, hg⟩ := symmetric_gain q (preferred q) (preferred_pos q) hp hl
  have hm := h.maximal ⟨hp.le, hl.le⟩ (preferred_normalized q) hst
  linarith only [hg.trans_le hm, preferred_cost q]

/-- Evaluating the residual at equal amplitudes bounds the gain over the
original encoder by a quadratic function of marker error. -/
theorem Best.gain (h : Best q u v b c) (hq : q ∈ Set.Icc 0 (1 / 2)) :
    0 ≤ 9 / 50 * q - (1 - rating q u v b c / 100) ∧
      100 * (K - 2) * (9 / 50 * q - (1 - rating q u v b c / 100)) ≤ 83 * q ^ 2 := by
  let d := Real.sqrt (1 / 2)
  have hd : d ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hunit : d ^ 2 + d ^ 2 = 1 := by linarith only [hd]
  have hk : K = 8 * d := rfl
  have hu : K ≤ 6 := by nlinarith only [hk, hd]
  have hq' : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans (by norm_num)⟩
  have hf : rating q d d d d = 100 - 18 * q := by
    change (8 * d + d + d) ^ 2 + (1 - q) * (8 * d + d + d) ^ 2 +
      q * (8 * d + d - d) ^ 2 = _
    linarith only [hd, congrArg (q * ·) hd]
  refine ⟨by linarith only [h.maximal hq' hunit hunit, hf], ?_⟩
  have hr := residual hq' (show K - 1 ≤ 9 - 8 * q by linarith only [hu, hq.2])
    (show K - 1 ≤ 9 - q by linarith only [hu, hq.2]) hunit hunit h.1 h.2.1
  rw [hf, hk] at hr
  rw [hk]
  linarith only [hr, congrArg (q ^ 2 * ·) hd]

private theorem gain_upper (h : Best q u v b c) (hq : q ∈ Set.Icc 0 (1 / 2)) :
    9 / 50 * q - (1 - rating q u v b c / 100) ≤ 23 / 100 * q ^ 2 := by
  have hk : 83 ≤ 23 * (K - 2) := by
    have hk₂ : K ^ 2 = 32 := by
      rw [K, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith only [hk₂, two_lt_K]
  have hg := h.gain hq
  linarith only [mul_le_mul_of_nonneg_right hk hg.1, hg.2]

private theorem length_gain {A B L d : ℝ} (hd : d ^ 2 = 1 / 2)
    (hpos : 0 < L) (hL : L ^ 2 = A ^ 2 + B ^ 2) (hmax : L ≤ 10)
    (hdiff : 2 * q ^ 2 ≤ (A - B) ^ 2) : q ^ 2 ≤ 20 * (L - d * (A + B)) := by
  have hs : (d * (A + B)) ^ 2 = (A + B) ^ 2 / 2 := by rw [mul_pow, hd]; ring
  have hle : d * (A + B) ≤ L := by nlinarith only [hL, hpos, hs, sq_nonneg (A - B)]
  have hu : L + d * (A + B) ≤ 20 := by linarith only [hle, hmax]
  linarith only [hL, hs, hdiff, mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hle)]

/-- The improvement over the one-mode minimum has exact order `q²` on the
whole marker range. The lower bound uses one symmetric update. -/
theorem Best.single_gap (h : Best q u v b c) (hq : q ∈ Set.Icc 0 (1 / 2)) :
    q ^ 2 / 1000 ≤ loss q - (1 - rating q u v b c / 100) ∧
    loss q - (1 - rating q u v b c / 100) ≤ 23 / 100 * q ^ 2 := by
  constructor
  case right =>
    have hl : loss q ≤ 9 / 50 * q := by
      rcases hq.1.eq_or_lt with he | hp
      · rw [← he]
        norm_num [loss]
      · exact (loss_lt q hp).le
    linarith only [hl, gain_upper h hq]
  have hq' : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans (by norm_num)⟩
  let d := Real.sqrt (1 / 2)
  let x := preferred q
  let y := (1 - 2 * q) * x
  let A := K + x
  let B := K + (1 - 2 * q) * y
  let L := Real.sqrt (A ^ 2 + B ^ 2)
  have hd : d ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hx : 0 < x := preferred_pos q
  have hxy : x ^ 2 + y ^ 2 = 1 := preferred_normalized q
  have hk : 0 < K := by linarith only [two_lt_K]
  have hk' : K ≤ 6 := by nlinarith only [show K = 8 * d from rfl, hd]
  have ha : 0 < A := add_pos hk hx
  have hl : 0 < L := by unfold L; positivity
  have hL : L ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hu : L ≤ 10 := by
    have hu₁ := (abs_le.mp (abs_le_one hxy)).2
    have hu₂ : (1 - 2 * q) * y ≤ 1 := by
      nlinarith only [coeff_sq_le hq' y, hxy, sq_nonneg x]
    have h₁ : A ^ 2 ≤ 7 ^ 2 := pow_le_pow_left₀ ha.le (by unfold A; linarith only [hk', hu₁]) _
    have h₂ : B ^ 2 ≤ 7 ^ 2 := by
      have h₀ : 0 ≤ B := by
        unfold B y
        rw [← mul_assoc, ← sq]
        positivity
      exact pow_le_pow_left₀ h₀ (by unfold B; linarith only [hk', hu₂]) _
    nlinarith only [hL, h₁, h₂]
  have hdif : 2 * q ^ 2 ≤ (A - B) ^ 2 := by
    have h₁ : 1 / 2 ≤ x ^ 2 := by
      change x ^ 2 + ((1 - 2 * q) * x) ^ 2 = 1 at hxy
      linarith only [hxy, coeff_sq_le hq' x]
    have h₂ : 2 * q * x ≤ A - B := by
      unfold A B y
      linarith only [mul_nonneg (mul_nonneg hq.1 hx.le) (sub_nonneg.mpr hq.2)]
    have h₃ := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hq.1) hx.le) h₂ 2
    linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (sq_nonneg q)]
  have hw : (A / L) ^ 2 + (B / L) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hL, div_self (by positivity)]
  have hs : A * (A / L) + B * (B / L) = L := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sq, ← sq, ← hL, sq,
      mul_div_cancel_right₀ _ hl.ne']
  have he : rating q x y (A / L) (B / L) - rating q x y d d = 2 * (L - d * (A + B)) := by
    generalize A / L = s, B / L = t at hs hw ⊢
    simp only [rating, show 8 * Real.sqrt (1 / 2) = K from rfl]
    unfold A B at hs ⊢
    linarith only [hs, hw, hd]
  have hf : 1 - rating q x y d d / 100 = loss q := preferred_cost q
  linarith only [he, hf, h.maximal hq' hxy hw, length_gain hd hl hL hu hdif]

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
  (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1)

/-- All normalized real two-mode encoders and complete finite joint decoders. -/
def family (a : Bool → ℂ) (z : Bool → Z → ℂ) : Set ℝ :=
  {e | ∃ x y s t : ℝ, x ^ 2 + y ^ 2 = 1 ∧ s ^ 2 + t ^ 2 = 1 ∧ e ∈ costs a z (both x y s t)}

/-- Every two-mode candidate is an admissible isometry with a complete decoder. -/
theorem family_subset_errors : family a z ⊆ MarkerRate.errors a z := by
  rintro e ⟨x, y, s, t, hxy, hst, he⟩
  exact ⟨_, both_isometry hxy hst, he⟩

include ha hz

omit [DecidableEq Z] in
theorem error_mem : (1 - bias a z) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hb := bias_mem a ha z hz
  constructor <;> linarith only [hb.1, hb.2]

omit [DecidableEq Z] in
private theorem error_unit : (1 - bias a z) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(error_mem a ha z hz).1, (error_mem a ha z hz).2.trans (by norm_num)⟩

/-- A physical converse including the penalty for amplitude errors even after
optimizing the joint decoder. -/
theorem joint_gap (h : Best ((1 - bias a z) / 2) u v b c)
    (hxy : x ^ 2 + y ^ 2 = 1) (hst : s ^ 2 + t ^ 2 = 1)
    {e : ℝ} (he : e ∈ costs a z (both x y s t)) :
    (K - 2) * ((|x| - u) ^ 2 + (|y| - v) ^ 2 + (|s| - b) ^ 2 + (|t| - c) ^ 2) ≤
      100 * (e - (1 - rating ((1 - bias a z) / 2) u v b c / 100)) := by
  have hg := h.gap (error_unit a ha z hz) (x := |x|) (y := |y|) (s := |s|) (t := |t|)
    (by simpa only [sq_abs] using hxy) (by simpa only [sq_abs] using hst)
  linarith only [hg, (isLeast_both a ha z hz x y s t).2 he]

/-- Some joint decoder attains the optimum on given unit modes if and only if
their absolute amplitudes are exactly the maximizing quadruple. -/
theorem attain_iff (h : Best ((1 - bias a z) / 2) u v b c)
    (hxy : x ^ 2 + y ^ 2 = 1) (hst : s ^ 2 + t ^ 2 = 1) :
    1 - rating ((1 - bias a z) / 2) u v b c / 100 ∈ costs a z (both x y s t) ↔
      |x| = u ∧ |y| = v ∧ |s| = b ∧ |t| = c := by
  have hi := isLeast_both a ha z hz x y s t
  constructor
  · intro he
    exact h.eq_of_ge (error_unit a ha z hz) (by simpa only [sq_abs] using hxy)
      (by simpa only [sq_abs] using hst) (by linarith only [hi.2 he])
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hi.1

/-- Simultaneous minimum over the signed two-mode family and all finite
joint decoders of the marker and the received 27 rows. -/
theorem isLeast_family (h : Best ((1 - bias a z) / 2) u v b c) :
    IsLeast (family a z) (1 - rating ((1 - bias a z) / 2) u v b c / 100) := by
  obtain ⟨hu, hv, hb, hc⟩ := h.nonneg (error_mem a ha z hz)
  refine ⟨⟨u, v, b, c, h.1, h.2.1, (attain_iff a ha z hz h h.1 h.2.1).mpr
    ⟨abs_of_pos hu, abs_of_nonneg hv, abs_of_pos hb, abs_of_pos hc⟩⟩, ?_⟩
  rintro e ⟨x, y, s, t, hxy, hst, he⟩
  have hg := joint_gap a ha z hz h hxy hst he
  have hk : 0 ≤ K - 2 := sub_nonneg.mpr two_lt_K.le
  have hp := (mul_nonneg hk (by positivity)).trans hg
  linarith only [hp]

/-- The actual optimum over the two-mode family strictly beats every
single-mode encoder and joint decoder at positive marker error. -/
theorem improves_single (h : Best ((1 - bias a z) / 2) u v b c)
    (hp : 0 < (1 - bias a z) / 2) (hxy : x ^ 2 + y ^ 2 = 1)
    {e : ℝ} (he : e ∈ costs a z (singleMode x y)) :
    1 - rating ((1 - bias a z) / 2) u v b c / 100 < e :=
  (h.lt_loss hp ((error_mem a ha z hz).2.trans_lt (by norm_num))).trans_le
    ((isLeast_single a ha z hz).2 ⟨x, y, hxy, he⟩)

/-- Uniform quartic remainder in the marker overlap. The fixed, one-mode
and two-mode optima all have the same leading quadratic coefficient. -/
theorem leading :
    let s := ‖a false‖ ^ 2 * ‖a true‖ ^ 2 * MarkerRate.overlap z ^ 2
    ∃ e : ℝ, IsLeast (family a z) e ∧ |e - 9 / 50 * s| ≤ 1 / 5 * s ^ 2 := by
  intro s
  let q := (1 - bias a z) / 2
  have hq : q ∈ Set.Icc (0 : ℝ) (1 / 2) := error_mem a ha z hz
  obtain ⟨⟨u, v, b, c⟩, h, -⟩ := existsUnique_best (q := q)
    ⟨hq.1, hq.2.trans (by norm_num)⟩
  change Best q u v b c at h
  let e := 1 - rating q u v b c / 100
  refine ⟨e, isLeast_family a ha z hz h, abs_le.mpr ?_⟩
  obtain ⟨-, -, he, hs⟩ := MarkerOptimum.leading a ha z hz
  change q = s + q ^ 2 at he
  change q ^ 2 ≤ 4 * s ^ 2 at hs
  have hg := h.gain hq
  change 0 ≤ 9 / 50 * q - e ∧ 100 * (K - 2) * (9 / 50 * q - e) ≤ 83 * q ^ 2 at hg
  constructor
  · have hu : 9 / 50 * q - e ≤ 23 / 100 * q ^ 2 := gain_upper h hq
    linarith only [hu, he, hs]
  · rcases hq.1.eq_or_lt with h₀ | hp
    · linarith only [h₀, he, hg.1, congrArg (· ^ 2) h₀, sq_nonneg s]
    let d := Real.sqrt ((1 + (1 - 2 * q) ^ 2) / 2)
    have hd : d ^ 2 = (1 + (1 - 2 * q) ^ 2) / 2 := Real.sq_sqrt (by positivity)
    have hd₀ : 1 / 2 ≤ d := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (1 - 2 * q)])
    have hd₁ : d ≤ 1 := by nlinarith only [hd, he, show 0 ≤ s by unfold s; positivity]
    have ha' : 1 - d ≤ 4 / 3 * s := by
      linarith only [hd, he, mul_nonneg (sub_nonneg.mpr hd₀) (sub_nonneg.mpr hd₁)]
    have hl : e < 9 / 50 * (1 - d) := h.lt_loss hp (hq.2.trans_lt (by norm_num))
    linarith only [hl, hd, he, pow_le_pow_left₀ (sub_nonneg.mpr hd₁) ha' 2, sq_nonneg s]

end TDCSG.Physics.ModeControl
