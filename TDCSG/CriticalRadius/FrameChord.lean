/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameTile
public import TDCSG.CriticalRadius.SliceOrders
public import TDCSG.Family.WordCover

import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord
import TDCSG.ForMathlib.FiniteBoundedSteps

/-!
# Chords from small frame shifts

Collinear shifts with irrational ratio in the integer span of small frame shifts give
two words that act as a wrapped translation on a chord. They also produce a split chord
whose two covers each consist of a single word.
-/

@[expose] public section

open Complex Relation Set
open TDCSG.Family
open scoped BigOperators

namespace TDCSG.CriticalRadius

private theorem exists_word_of_frameShift {n : ℕ} {s r : ℝ} {p v : ℂ}
    (hv : FrameShift n s p v) :
    ∃ w, (∀ z, globalWord n w z = z + v) ∧
      ∀ y : ℂ, ‖y‖ ≤ r - s → ‖y + v‖ ≤ r - s → WordValid n r w (p + y) (p + y) := by
  obtain ⟨u, b, hf, hg⟩ := hv
  obtain ⟨f, hfv, hfg, _⟩ := exists_word_of_reachableFrame hf
  obtain ⟨g, hgv, hgg, _⟩ := exists_word_of_reachableFrame hg
  have he (z : ℂ) : globalWord n g z = globalWord n f (z + v) := by
    rw [hgg, hfg]
    change u * z + (b + u * v) = u * (z + v) + b
    ring
  refine ⟨g ++ f.reverse.map inverseLetter, fun z ↦ ?_, fun y hy hyv ↦ ?_⟩
  · rw [globalWord_append, he z, globalWord_reverse_inverse]
  · refine (wordValid_append_iff _ _ _).2 ⟨(wordValid_add hgv).mono (by linarith), ?_⟩
    rw [he, add_assoc]
    exact wordValid_reverse_inverse ((wordValid_add hfv).mono (by linarith))

/-- An integer combination of short shifts gives a word acting by translation near the seed
when both the sum of the step lengths and the final displacement fit in a quarter of the
radius margin. -/
theorem exists_word_of_mem_frameShift_closure_of_sum_le {ι : Type*} [Fintype ι]
    {n : ℕ} {s r : ℝ} {p d : ℂ} {v : ι → ℂ} (hv : ∀ i, FrameShift n s p (v i))
    (hsum : ∑ i, ‖v i‖ ≤ (r - s) / 4) (hd : d ∈ AddSubgroup.closure (range v))
    (hdsmall : ‖d‖ ≤ (r - s) / 4) :
    ∃ w, (∀ z, globalWord n w z = z + d) ∧
      ∀ y : ℂ, ‖y‖ ≤ (r - s) / 4 → WordValid n r w (p + y) (p + y) := by
  let P : Set ℂ := {d | ∃ w, (∀ z, globalWord n w z = z + d) ∧
    ∀ y : ℂ, ‖y‖ ≤ (r - s) / 4 → WordValid n r w (p + y) (p + y)}
  have hzero : 0 ∈ P := ⟨[], fun z ↦ (add_zero z).symm, fun _ _ ↦ trivial⟩
  have hstep {u : ℂ} (hu : FrameShift n s p u) {z : ℂ} (hz : ‖z‖ ≤ (r - s) / 2)
      (hzu : ‖z + u‖ ≤ (r - s) / 2) (hzP : z ∈ P) : z + u ∈ P := by
    obtain ⟨w, hw, hwvalid⟩ := hzP
    obtain ⟨f, hf, hfvalid⟩ := exists_word_of_frameShift (r := r) hu
    refine ⟨w ++ f, fun t ↦ ?_, fun y hy ↦ ?_⟩
    · rw [globalWord_append, hf, hw, add_assoc]
    · have h₁ : ‖y + z‖ ≤ r - s := (norm_add_le _ _).trans (by linarith [norm_nonneg y])
      have h₂ : ‖y + z + u‖ ≤ r - s := by
        rw [add_assoc]
        exact (norm_add_le _ _).trans (by linarith [norm_nonneg y])
      refine (wordValid_append_iff _ _ _).2 ⟨hwvalid y hy, ?_⟩
      rw [hw, add_assoc]
      exact hfvalid _ h₁ h₂
  obtain ⟨c, hc⟩ := AddSubgroup.mem_closure_range_iff_of_fintype.1 hd
  refine hc ▸ sum_zsmul_mem_of_bounded_steps v c hzero (fun i z hz hzv ↦ ?_)
  have hbound : ‖∑ j, c j • v j‖ + ∑ j, ‖v j‖ ≤ (r - s) / 2 := by
    rw [← hc]
    linarith
  refine ⟨hstep (hv i) (hz.trans hbound) (hzv.trans hbound), fun h ↦ ?_⟩
  have he : z + v i + -v i = z := add_neg_cancel_right z (v i)
  exact he ▸ hstep (hv i).neg (hzv.trans hbound) (he.symm ▸ hz.trans hbound) h

private theorem exists_word_of_mem_frameShift_closure {n : ℕ} {s r : ℝ} {p d : ℂ}
    {v : Fin 4 → ℂ} (hv : ∀ i, FrameShift n s p (v i))
    (hsmall : ∀ i, ‖v i‖ < (r - s) / 16) (hd : d ∈ AddSubgroup.closure (range v))
    (hdsmall : ‖d‖ ≤ (r - s) / 4) :
    ∃ w, (∀ z, globalWord n w z = z + d) ∧
      ∀ y : ℂ, ‖y‖ ≤ (r - s) / 4 → WordValid n r w (p + y) (p + y) := by
  have hsum : ∑ i, ‖v i‖ ≤ (r - s) / 4 := by
    rw [Fin.sum_univ_four]
    linarith [hsmall 0, hsmall 1, hsmall 2, hsmall 3]
  exact exists_word_of_mem_frameShift_closure_of_sum_le hv hsum hd hdsmall

/-- Algebraic complex numbers approximate every complex number. -/
theorem exists_algebraic_near (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ, IsAlgebraic ℚ q ∧ ‖q - p‖ < ε := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show p.re - ε / 2 < p.re + ε / 2 by linarith)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (show p.im - ε / 2 < p.im + ε / 2 by linarith)
  have hI : IsAlgebraic ℚ I := isAlgebraic_of_pow_eq_one (n := 4) (by norm_num) I_pow_four
  refine ⟨(a : ℂ) + (b : ℂ) * I,
    (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul hI), ?_⟩
  apply (norm_le_abs_re_add_abs_im _).trans_lt
  simp only [sub_re, add_re, ratCast_re, mul_I_re, ratCast_im, neg_zero, add_zero,
    sub_im, add_im, mul_I_im, zero_add]
  have ha : |(a : ℝ) - p.re| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hb : |(b : ℝ) - p.im| < ε / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

private theorem exists_small_irrational_smul_mem {G : AddSubgroup ℂ} {x : ℂ} {α ε : ℝ}
    (hα : Irrational α) (h₁ : x ∈ G) (h₂ : α • x ∈ G)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ β : ℝ, 0 < β ∧ β < ε ∧ Irrational β ∧ β • x ∈ G := by
  have hd : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa only [div_one] using hα)
  obtain ⟨β, hβG, hβ, hβε⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hε)
  obtain ⟨m, k, rfl⟩ := AddSubgroup.mem_closure_pair.1 hβG
  simp only [zsmul_eq_mul, mul_one] at hβ hβε ⊢
  have hm : m ≠ 0 := by
    intro hm
    simp only [hm, Int.cast_zero, zero_mul, zero_add] at hβ hβε
    have hk : k < 1 := by exact_mod_cast hβε.trans_le hε'
    have hk' : 0 < k := by exact_mod_cast hβ
    omega
  refine ⟨_, hβ, hβε, (irrational_intCast_mul_iff.2 ⟨hm, hα⟩).add_intCast k, ?_⟩
  rw [add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  exact G.add_mem (G.zsmul_mem h₂ _) (G.zsmul_mem h₁ _)

private theorem exists_small_collinear_steps {G : AddSubgroup ℂ} {x : ℂ} {α ε : ℝ}
    (hx : x ≠ 0) (hα : Irrational α) (h₁ : x ∈ G) (h₂ : α • x ∈ G) (hε : 0 < ε) :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ δ < β ∧ Irrational (δ / β) ∧
      β • x ∈ G ∧ δ • x ∈ G ∧ β * ‖x‖ < ε := by
  have hxn := norm_pos_iff.mpr hx
  obtain ⟨β, hβ, hβbound, hβirr, hβG⟩ :=
    exists_small_irrational_smul_mem hα h₁ h₂
      (lt_min zero_lt_one (div_pos hε hxn)) (min_le_left ..)
  have hβnorm : β * ‖x‖ < ε := (lt_div_iff₀ hxn).mp (hβbound.trans_le (min_le_right ..))
  -- Reduce the unit displacement modulo the small positive displacement.
  let δ : ℝ := 1 - (⌊β⁻¹⌋ : ℝ) * β
  have hratio : δ / β = β⁻¹ - (⌊β⁻¹⌋ : ℝ) := by
    dsimp only [δ]
    rw [sub_div, one_div, mul_div_cancel_right₀ _ hβ.ne']
  have hδ : 0 < δ := by
    rw [← div_pos_iff_of_pos_right hβ, hratio, sub_pos]
    exact lt_of_le_of_ne (Int.floor_le _) ((hβirr.inv.ne_int _).symm)
  have hδβ : δ < β := by
    rw [← div_lt_one hβ, hratio]
    exact Int.fract_lt_one _
  have hδirr : Irrational (δ / β) := by
    rw [hratio]
    exact hβirr.inv.sub_intCast _
  have hδG : δ • x ∈ G := by
    dsimp only [δ]
    rw [sub_smul, one_smul, mul_smul, Int.cast_smul_eq_zsmul]
    exact G.sub_mem h₁ (G.zsmul_mem hβG _)
  exact ⟨β, δ, hβ, hδ, hδβ, hδirr, hβG, hδG, hβnorm⟩

private theorem hasWordCover_segment_of_word {n : ℕ} {r s : ℝ} {p u v : ℂ} {w : List Letter}
    (hglob : ∀ z, globalWord n w z = z + u)
    (hvalid : ∀ y : ℂ, ‖y‖ ≤ s → WordValid n r w (p + y) (p + y)) (hv : ‖v‖ ≤ s) :
    HasWordCover n r 1 (segment ℝ p (p + v)) u := by
  classical
  refine ⟨{w}, by simp, ?_⟩
  intro z hz
  rw [segment_eq_image' ℝ] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  simp only [add_sub_cancel_left]
  refine ⟨w, Finset.mem_singleton_self _, hglob, hvalid _ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv

/-- Four small frame shifts with an irrational collinear pair in their integer span give
a split chord with one word for each translation at the enlarged radius. -/
theorem exists_hasSplitChord_of_small_frameShifts {n : ℕ} {s r : ℝ} {p : ℂ} {v : Fin 4 → ℂ}
    (hs : s < r) (hv : ∀ i, FrameShift n s p (v i)) (hsmall : ∀ i, ‖v i‖ < (r - s) / 16)
    {x : ℂ} {α : ℝ} (hx : x ≠ 0) (hα : Irrational α)
    (h₁ : x ∈ AddSubgroup.closure (range v)) (h₂ : α • x ∈ AddSubgroup.closure (range v)) :
    ∃ ε > 0, HasSplitChord n r 1 ε := by
  obtain ⟨β, δ, hβ, hδ, hδβ, hδirr, hβG, hδG, hβnorm⟩ :=
    exists_small_collinear_steps hx hα h₁ h₂ (show 0 < (r - s) / 8 by linarith)
  have hnorm {t : ℝ} (ht₀ : 0 ≤ t) (htβ : t ≤ β) : ‖t • x‖ ≤ (r - s) / 4 := by
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    exact (mul_le_mul_of_nonneg_right htβ (norm_nonneg _)).trans (by linarith)
  have hβsmall := hnorm hβ.le le_rfl
  have hδsmall := hnorm hδ.le hδβ.le
  obtain ⟨f, hf, hfvalid⟩ := exists_word_of_mem_frameShift_closure hv hsmall hβG hβsmall
  obtain ⟨w, hw, hwvalid⟩ := exists_word_of_mem_frameShift_closure hv hsmall hδG hδsmall
  have hne : β • x ≠ 0 := smul_ne_zero hβ.ne' hx
  refine ⟨‖β • x‖ + ‖δ • x‖, add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hne) (norm_nonneg _),
    p, β • x, δ • x, hne, ⟨δ / β, div_pos hδ hβ, hδirr, ?_⟩, le_rfl,
    hasWordCover_segment_of_word hf hfvalid hδsmall,
    hasWordCover_segment_of_word hw hwvalid hβsmall⟩
  rw [smul_smul, div_mul_cancel₀ _ hβ.ne']

/-- Four small frame shifts whose integer span contains a nonzero vector and an irrational
multiple of it give an algebraic chord at the enlarged radius. -/
theorem hasAlgebraicChord_of_small_frameShifts {n : ℕ} (hn : n ≠ 0) {s r : ℝ}
    {p : ℂ} {v : Fin 4 → ℂ} (hs : s < r) (hv : ∀ i, FrameShift n s p (v i))
    (hsmall : ∀ i, ‖v i‖ < (r - s) / 16) {x : ℂ} {α : ℝ} (hx : x ≠ 0)
    (hα : Irrational α) (h₁ : x ∈ AddSubgroup.closure (Set.range v))
    (h₂ : α • x ∈ AddSubgroup.closure (Set.range v)) : HasAlgebraicChord n r := by
  let G := AddSubgroup.closure (range v)
  let ε := (r - s) / 8
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have halg {z : ℂ} (hz : z ∈ G) : IsAlgebraic ℚ z := by
    change z ∈ AddSubgroup.closure (range v) at hz
    induction hz using AddSubgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact (hv i).isAlgebraic hn
    | zero => exact isAlgebraic_zero
    | add _ _ _ _ ha hb => exact ha.add hb
    | neg _ _ ha => exact ha.neg
  obtain ⟨β, δ, hβ, hδ, hδβ, hδirr, hβG, hδG, hβnorm⟩ :=
    exists_small_collinear_steps hx hα h₁ h₂ hε
  have hnorm {t : ℝ} (ht : |t| ≤ β) : ‖t • x‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht hxn.le).trans hβnorm.le
  obtain ⟨w, hw, hwvalid⟩ := exists_word_of_mem_frameShift_closure hv hsmall hδG
    ((hnorm (by rw [abs_of_pos hδ]; exact hδβ.le)).trans (by dsimp [ε]; linarith))
  obtain ⟨f, hf, hfvalid⟩ := exists_word_of_mem_frameShift_closure hv hsmall
    (by rw [sub_smul]; exact G.sub_mem hδG hβG : (δ - β) • x ∈ G)
    ((hnorm (by rw [abs_of_neg (sub_neg.mpr hδβ)]; linarith)).trans
      (by dsimp [ε]; linarith))
  obtain ⟨q, hqa, hq⟩ := exists_algebraic_near p hε
  have hseed (t : ℝ) (ht : t ∈ Ico 0 β) : ‖q - p + t • x‖ ≤ (r - s) / 4 := by
    have ht' : ‖t • x‖ ≤ ε := hnorm (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
    exact (norm_add_le _ _).trans ((add_le_add hq.le ht').trans (by dsimp only [ε]; linarith))
  have hpoint (t : ℝ) : p + (q - p + t • x) = q + (t : ℂ) * x := by
    rw [real_smul]
    ring
  refine ⟨q, x, [w, f], hx, hqa, halg h₁, ?_⟩
  refine infinite_chordReach_of_wrapped_translation (a := 0) (b := β) (δ := δ)
    ⟨le_rfl, hβ⟩ hδ (by simpa only [sub_zero] using hδβ) ?_ ?_ ?_
  · intro t ht _
    refine ReflTransGen.single ⟨w, by simp, ?_⟩
    rw [← hpoint t, IntervalWalk.applyWord_eq_globalWord_of_valid (hwvalid _ (hseed t ht)),
      hw, hpoint]
    simp only [ofReal_add, real_smul]
    ring
  · intro t ht _
    refine ReflTransGen.single ⟨f, by simp, ?_⟩
    rw [← hpoint t, IntervalWalk.applyWord_eq_globalWord_of_valid (hfvalid _ (hseed t ht)),
      hf, hpoint]
    simp only [sub_zero, ofReal_sub, ofReal_add, real_smul]
    ring
  · intro k m h
    rw [sub_zero] at h
    by_contra hk
    apply (irrational_intCast_mul_iff.2 ⟨hk, hδirr⟩).ne_int (-m)
    rw [Int.cast_neg, ← mul_div_assoc, div_eq_iff hβ.ne']
    linarith

end TDCSG.CriticalRadius

end
