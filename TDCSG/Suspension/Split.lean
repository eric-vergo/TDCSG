/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Family.SplitChord
import TDCSG.Family.ShiftWord
import TDCSG.Family.RepeatWord

/-!
# Irrational returns on a straight section

An affine return on a half-open chord gives a split chord of the same length.
Conversely, every split chord gives such a return after normalizing its length.
At the critical radius either condition forces algebraicity.
-/

@[expose] public section

namespace TDCSG.Suspension

open CriticalRadius Family Set

/-- A finite library of valid words implements an irrational rotation in affine coordinates. -/
def AffineReturn (n : ℕ) (r : ℝ) (p D : ℂ) (τ : ℝ) (W : Finset (List Letter)) : Prop :=
  D ≠ 0 ∧ τ ∈ Ioo 0 1 ∧ Irrational τ ∧ ∀ x ∈ Ico (0 : ℝ) 1,
    ∃ w ∈ W, WordValid n r w (p + x • D) (p + x • D) ∧
      applyWord n r w (p + x • D) = p + Int.fract (x + τ) • D

variable {n : ℕ} {r τ b : ℝ} {p D d : ℂ} {W : Finset (List Letter)}

private theorem closed_action (n : ℕ) (r : ℝ) (w : List Letter)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | WordValid n r w (f x) (f x) ∧ globalWord n w (f x) = g x} := by
  induction w generalizing f with
  | nil => simpa [WordValid, globalWord] using isClosed_eq hf hg
  | cons l w ih =>
    have hc : Continuous (fun x ↦ l.glob n (f x)) := by unfold Letter.glob; fun_prop
    have h := (Metric.isClosed_closedBall (x := l.center) (ε := r)).preimage hf
    convert h.inter (h.inter (ih hc)) using 1
    ext
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, WordValid, globalWord, and_assoc]

private theorem translation {w : List Letter} {x y : ℂ} (hne : x ≠ y)
    (hx : globalWord n w x = x + d) (hy : globalWord n w y = y + d) (z : ℂ) :
    globalWord n w z = z + d := by
  let t := (z - x) / (y - x)
  have ha (a b : ℂ) : globalWord n w (a + t * (b - a)) =
      globalWord n w a + t * (globalWord n w b - globalWord n w a) := by
    clear hx hy
    induction w generalizing a b with
    | nil => rfl
    | cons l w ih => simp only [globalWord, l.glob_affine, ih]
  have hz : x + t * (y - x) = z := by
    unfold t
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm), add_sub_cancel]
  rw [← hz, ha, hx, hy]
  ring

private theorem chord_image (p D : ℂ) (hb : 0 ≤ b) :
    (fun x : ℝ ↦ p + x • D) '' Icc 0 b = segment ℝ p (p + b • D) := by
  have h := image_segment ℝ
    (AffineMap.const ℝ ℝ p + (LinearMap.toSpanSingleton ℝ ℂ D).toAffineMap) 0 b
  rw [segment_eq_Icc hb] at h
  change (fun x : ℝ ↦ p + x • D) '' Icc 0 b = segment ℝ (p + (0 : ℝ) • D) (p + b • D) at h
  simpa only [zero_smul, add_zero] using h

private theorem cover_branch (hD : D ≠ 0) (hb : 0 < b)
    (h : ∀ x ∈ Ico 0 b, ∃ w ∈ W, WordValid n r w (p + x • D) (p + x • D) ∧
      globalWord n w (p + x • D) = p + x • D + d) :
    HasWordCover n r W.card (segment ℝ p (p + b • D)) d := by
  rw [← chord_image p D hb.le]
  refine ⟨W, le_rfl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  let S (w : W) := {x : ℝ | WordValid n r w.val (p + x • D) (p + x • D) ∧
    globalWord n w.val (p + x • D) = p + x • D + d}
  have hc : t ∈ closure (⋃ w : W, S w \ {t}) := by
    have hs : Ico 0 b \ {t} ⊆ ⋃ w : W, S w \ {t} := by
      intro x hx
      obtain ⟨w, hw, he⟩ := h x hx.1
      exact mem_iUnion.mpr ⟨⟨w, hw⟩, he, hx.2⟩
    apply closure_mono hs
    rcases ht.1.eq_or_lt with h0 | h0
    · subst t
      exact closure_mono (show Ioo 0 b ⊆ Ico 0 b \ {0} from fun x hx ↦
        ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩) (by rw [closure_Ioo hb.ne]; exact ht)
    · exact closure_mono (show Ioo 0 t ⊆ Ico 0 b \ {t} from fun x hx ↦
        ⟨⟨hx.1.le, hx.2.trans_le ht.2⟩, hx.2.ne⟩)
        (by rw [closure_Ioo h0.ne]; exact ⟨h0.le, le_rfl⟩)
  rw [closure_iUnion_of_finite] at hc
  obtain ⟨w, hw⟩ := mem_iUnion.mp hc
  have hs : IsClosed (S w) := closed_action n r w.val (by fun_prop) (by fun_prop)
  have he := closure_minimal sdiff_subset hs hw
  obtain ⟨x, _, hx, hxt⟩ := mem_closure_iff.mp hw univ isOpen_univ (mem_univ _)
  exact ⟨w.val, w.property, translation (fun h ↦ hxt (smul_left_injective ℝ hD
    (add_left_cancel h))) hx.2 he.2, he.1⟩

/-- Both closed branches admit translation covers, with no additional endpoint assumptions. -/
theorem AffineReturn.hasSplitChord (h : AffineReturn n r p D τ W) :
    HasSplitChord n r W.card ‖D‖ := by
  classical
  obtain ⟨hD, ⟨ht, ht'⟩, hi, hw⟩ := h
  have hb := sub_pos.mpr ht'
  have step (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      ∃ w ∈ W, WordValid n r w (p + x • D) (p + x • D) ∧
        globalWord n w (p + x • D) = p + Int.fract (x + τ) • D := by
    obtain ⟨w, hm, hv, he⟩ := hw x hx
    rw [IntervalWalk.applyWord_eq_globalWord_of_valid hv] at he
    exact ⟨w, hm, hv, he⟩
  refine ⟨p, τ • D, (1 - τ) • D, smul_ne_zero ht.ne' hD,
    ⟨(1 - τ) / τ, div_pos hb ht, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [sub_div, one_div, div_self ht.ne']
    simpa using hi.inv.sub_ratCast 1
  · rw [smul_smul, div_mul_cancel₀ _ ht.ne']
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hb.le,
      ← add_mul, add_sub_cancel, one_mul]
  · apply cover_branch hD hb
    intro x hx
    obtain ⟨w, hm, hv, he⟩ := step x ⟨hx.1, by linarith [hx.2]⟩
    refine ⟨w, hm, hv, ?_⟩
    rw [he, Int.fract_eq_self.mpr ⟨add_nonneg hx.1 ht.le, by linarith [hx.2]⟩,
      add_smul, add_assoc]
  · let V := W.image fun w ↦ w.reverse.map inverseLetter
    refine HasWordCover.mono_card (M := V.card) (cover_branch (W := V) hD ht ?_)
      Finset.card_image_le
    intro x hx
    obtain ⟨w, hm, hv, he⟩ := step (x + (1 - τ)) ⟨add_nonneg hx.1 hb.le, by linarith [hx.2]⟩
    rw [add_assoc, sub_add_cancel, Int.fract_add_one,
      Int.fract_eq_self.mpr ⟨hx.1, hx.2.trans ht'⟩] at he
    refine ⟨_, Finset.mem_image_of_mem _ hm, he ▸ wordValid_reverse_inverse hv, ?_⟩
    rw [← he, globalWord_reverse_inverse, he, add_smul, add_assoc]

/-- A finite-word affine return at the critical radius forces algebraicity for every order. -/
theorem AffineReturn.isAlgebraic_criticalRadius
    (h : AffineReturn n (criticalRadius n) p D τ W) :
    IsAlgebraic ℚ (criticalRadius n) :=
  h.hasSplitChord.isAlgebraic_criticalRadius

/-- Normalizing a split chord gives an affine return. The two libraries together cost at most
twice the original bound on either branch. -/
theorem affineReturn_of_hasSplitChord {M : ℕ} {ε : ℝ} (h : HasSplitChord n r M ε) :
    ∃ p D τ W, AffineReturn n r p D τ W ∧ ε ≤ ‖D‖ ∧ W.card ≤ 2 * M := by
  classical
  obtain ⟨p, u, _, hu, ⟨a, ha, hi, rfl⟩, hwidth, hU, hV⟩ := h
  let D := (1 + a) • u
  let τ := (1 + a)⁻¹
  have hL : 1 < 1 + a := lt_add_of_pos_right _ ha
  have hpos := zero_lt_one.trans hL
  have ht : τ ∈ Ioo 0 1 := ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hL⟩
  have hτ : τ • D = u := inv_smul_smul₀ hpos.ne' _
  have hb : (1 - τ) • D = a • u := by
    rw [sub_smul, one_smul, hτ]
    simp [D, add_smul]
  rw [← hb, ← chord_image p D (sub_nonneg.mpr ht.2.le)] at hU
  rw [← hτ, ← chord_image p D ht.1.le] at hV
  obtain ⟨U, hUc, hU⟩ := hU
  obtain ⟨V, hVc, hV⟩ := hV
  let R := V.image fun w ↦ w.reverse.map inverseLetter
  refine ⟨p, D, τ, U ∪ R, ⟨smul_ne_zero hpos.ne' hu, ht, ?_, ?_⟩, ?_, ?_⟩
  · simpa [τ] using (hi.ratCast_add 1).inv
  · intro x hx
    by_cases h : x + τ < 1
    · obtain ⟨w, hm, hg, hv⟩ := hU _ ⟨x, ⟨hx.1, by linarith⟩, rfl⟩
      refine ⟨w, Finset.mem_union_left _ hm, hv, ?_⟩
      rw [IntervalWalk.applyWord_eq_globalWord_of_valid hv, hg,
        Int.fract_eq_self.mpr ⟨add_nonneg hx.1 ht.1.le, h⟩, add_smul, hτ, add_assoc]
    · have hy : x + τ - 1 ∈ Icc 0 τ := ⟨by linarith, by linarith [hx.2]⟩
      obtain ⟨w, hm, hg, hv⟩ := hV _ ⟨_, hy, rfl⟩
      have he : globalWord n w (p + (x + τ - 1) • D) = p + x • D := by
        rw [hg, hτ, ← hb, add_assoc, ← add_smul, show x + τ - 1 + (1 - τ) = x by ring]
      have hv' := wordValid_reverse_inverse hv
      rw [he] at hv'
      refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm), hv', ?_⟩
      rw [IntervalWalk.applyWord_eq_globalWord_of_valid hv', ← he, globalWord_reverse_inverse,
        ← Int.fract_sub_one, Int.fract_eq_self.mpr ⟨hy.1, hy.2.trans_lt ht.2⟩]
  · simpa only [D, norm_smul, Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg ha.le,
      add_mul, one_mul] using hwidth
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hUc (Finset.card_image_le.trans hVc))

end TDCSG.Suspension
