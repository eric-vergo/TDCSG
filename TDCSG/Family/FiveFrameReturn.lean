/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five
public import TDCSG.Family.FiveChordDensity
import TDCSG.Family.FrameReturn
import TDCSG.Family.SegmentLineChord
import TDCSG.Family.SplitChordExamples

/-!
# Two families of frames on the fivefold critical chord

Starting at the right disk's boundary point `-E`, the empty word and the inverse left
turn both land on the chord. Each of their linear factors, `1` and `ζ`, therefore
gives dense endpoints on the entire chord. Short differences within the two families
yield independent frame shifts without enlarging the radius.
-/

@[expose] public section

open Metric Set
open scoped goldenRatio Real

namespace TDCSG.Family

open CriticalRadius Five Five.Cyc

/-- The negative endpoint of the fivefold critical chord lies on the right circle. -/
theorem five_neg_pointE_mem_diskBoundary :
    -embed pointE ∈ diskBoundary (criticalRadius 5) := by
  right
  rw [mem_sphere, dist_eq_norm, rightCenter, ← neg_add', norm_neg, criticalRadius_five,
    ← norm_embed_pointE_add_one_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The inverse left turn is active at the negative endpoint of the critical chord. -/
theorem five_neg_pointE_mem_left :
    -embed pointE ∈ closedBall leftCenter (criticalRadius 5) := by
  have h := mem_closedBall_of_memCheckAt (α := 3) (β := 1) (c := left)
    (v := (-1 : ℤ) • pointE) (by decide)
    (r := criticalRadius 5) (by rw [criticalRadius_five]; simp)
  simpa only [embed_smul, Int.cast_neg, Int.cast_one, neg_one_mul,
    show embed left = leftCenter from embed_center .a] using h

/-- The inverse left turn reaches the first subdivision point of the critical chord. -/
theorem five_inverse_left_mem_frameEndpoints :
    (1 - φ) • embed pointE ∈ frameEndpoints 5 (criticalRadius 5) (-embed pointE) Five.zeta := by
  refine ⟨[.aInv], ⟨five_neg_pointE_mem_left, five_neg_pointE_mem_left, trivial⟩, fun z ↦ ?_⟩
  have he := pentagon_isSound.embed_step .aInv ((-1 : ℤ) • pointE)
  rw [show pentagon.step .aInv ((-1 : ℤ) • pointE) = chordPt 1 (-1) by decide, embed_chordPt,
    ← Complex.real_smul, embed_smul] at he
  push_cast at he
  rw [neg_one_mul, neg_one_mul, ← sub_eq_add_neg] at he
  rw [he, globalWord, globalWord, Letter.glob, Letter.glob,
    show Letter.aInv.factor 5 = Five.zeta by simp [Letter.factor, Five.zeta]]
  ring

/-- The frames of either linear part have dense endpoints even after restricting to
endpoints lying on the fivefold critical chord. -/
theorem five_chord_dense_frameEndpoints {α : ℂ} (hα : α = 1 ∨ α = Five.zeta) :
    segment ℝ (-embed pointE) (embed pointE) ⊆
      closure (frameEndpoints 5 (criticalRadius 5) (-embed pointE) α ∩
        segment ℝ (-embed pointE) (embed pointE)) := by
  have hstart : ∃ z ∈ segment ℝ (-embed pointE) (embed pointE),
      z ∈ frameEndpoints 5 (criticalRadius 5) (-embed pointE) α := by
    rcases hα with rfl | rfl
    · exact ⟨_, left_mem_segment ℝ _ _, [], trivial, by simp [globalWord]⟩
    · refine ⟨_, ?_, five_inverse_left_mem_frameEndpoints⟩
      rw [segment_eq_image']
      refine ⟨(2 - φ) / 2, ⟨by linarith [Real.goldenRatio_lt_two],
        by linarith [Real.goldenRatio_pos]⟩, ?_⟩
      simp only [Complex.real_smul]
      push_cast
      ring
  obtain ⟨z, hz, he⟩ := hstart
  let u := (2 * φ - 2) • embed pointE
  have htotal : -embed pointE + (1 + (φ - 1)) • u = embed pointE := by
    unfold u
    rw [← mul_smul,
      show (1 + (φ - 1)) * (2 * φ - 2) = 2 by linear_combination 2 * Real.goldenRatio_sq,
      two_smul, neg_add_cancel_left]
  have hd := segment_subset_closure_frameEndpoints_of_split_chord
    (sub_pos.2 Real.one_lt_goldenRatio) (by simpa using Real.goldenRatio_irrational.sub_ratCast 1)
    five_chord_wordCovers.1 five_chord_wordCovers.2 (z := z) (by rwa [htotal]) he
  rwa [htotal] at hd

/-- The critical chord is in the endpoint closure for both the identity and the
primitive fifth root as linear factor. -/
theorem five_chord_subset_closure_frameEndpoints {α : ℂ} (hα : α = 1 ∨ α = Five.zeta) :
    segment ℝ (-embed pointE) (embed pointE) ⊆
      closure (frameEndpoints 5 (criticalRadius 5) (-embed pointE) α) :=
  (five_chord_dense_frameEndpoints hα).trans (closure_mono inter_subset_left)

/-- The negative endpoint admits arbitrarily close returns with factor `ζ` at the
critical radius itself. -/
theorem five_neg_pointE_mem_closure_frameEndpoints_zeta :
    -embed pointE ∈ closure (frameEndpoints 5 (criticalRadius 5) (-embed pointE) Five.zeta) :=
  five_chord_subset_closure_frameEndpoints (.inr rfl) (left_mem_segment ℝ _ _)

/-- Two families of frames with factors `1` and a nonreal `α`, each dense on the
same nondegenerate segment, give independent shifts at the original radius. -/
theorem hasSmallFrameBasis_of_dense_frameEndpoints {n : ℕ} {r : ℝ} {x p q α : ℂ}
    (hn : n ≠ 0) (hpq : p ≠ q) (hα : ‖α‖ = 1) (him : α.im ≠ 0)
    (h₁ : segment ℝ p q ⊆ closure (frameEndpoints n r x 1 ∩ segment ℝ p q))
    (h₂ : segment ℝ p q ⊆ closure (frameEndpoints n r x α ∩ segment ℝ p q)) :
    HasSmallFrameBasis n r x := by
  intro ε hε
  have hK : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨b, hb, c, hc, hbc, s, hs, hs'⟩ :=
    exists_short_forward_difference hpq h₁ hK (half_pos hε)
  obtain ⟨d, hd, e, he, hde, t, ht, ht'⟩ :=
    exists_short_forward_difference hpq h₂ hK (half_pos hε)
  refine ⟨_, _, frameShift_of_mem_frameEndpoints hn hb hc,
    frameShift_of_mem_frameEndpoints hn hd he, ?_, ?_⟩
  · rw [div_one, norm_div, hα, div_one]
    linarith
  · have hinv : α⁻¹.im ≠ 0 := by
      rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.mpr him)
        (mt Complex.normSq_eq_zero.mp (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)))
    have hv : Complex.normSq (q - p) ≠ 0 :=
      mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hpq.symm)
    have hdet (v : ℂ) : determinant (s • v) (t • v / α) =
        2 * s * t * Complex.normSq v * α⁻¹.im := by
      simp only [determinant, div_eq_mul_inv, Complex.smul_re, Complex.smul_im,
        Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
      ring
    rw [div_one, hs', ht', hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') ht.ne') hv) hinv

/-- The primitive fifth root of unity is nonreal. -/
theorem five_zeta_im_ne_zero : Five.zeta.im ≠ 0 := by
  intro h
  have he := Complex.conj_eq_iff_im.mpr h
  rw [Five.conj_zeta] at he
  have hi : (4 : ℕ) = 1 := Five.isPrimitiveRoot_zeta.pow_inj (by decide) (by decide)
    (he.trans (pow_one _).symm)
  exact (by decide : (4 : ℕ) ≠ 1) hi

/-- At the negative chord endpoint the order-five critical radius already admits
arbitrarily short pairs of linearly independent frame shifts. -/
theorem five_neg_pointE_hasSmallFrameBasis :
    HasSmallFrameBasis 5 (criticalRadius 5) (-embed pointE) :=
  hasSmallFrameBasis_of_dense_frameEndpoints (by decide)
    (neg_ne_self.mpr Five.embed_pointE_ne_zero) Five.norm_zeta five_zeta_im_ne_zero
    (five_chord_dense_frameEndpoints (.inl rfl)) (five_chord_dense_frameEndpoints (.inr rfl))

end TDCSG.Family

end
