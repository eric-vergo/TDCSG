/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.WordCover
public import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.IntervalExamples
import TDCSG.CriticalRadius.Statements
import TDCSG.Family.ShiftWord

/-!
# Split chords at orders five and ten

The critical chord at each order supplies a two-word cover for one positive
translation and a one-word cover for the other.
-/

@[expose] public section

open Set
open scoped goldenRatio Real

namespace TDCSG.Family

open CriticalRadius Five Five.Cyc
open CriticalRadius.IntervalWalk (globalWord_translation_of_endpoints valid_and_run_of_wordCheck)

private theorem smul_image_Icc (V : ℂ) {p q : ℝ} (hpq : p ≤ q) :
    (fun t : ℝ ↦ t • V) '' Icc p q = segment ℝ (p • V) (q • V) := by
  rw [← segment_eq_Icc hpq]
  exact image_segment ℝ (LinearMap.toSpanSingleton ℝ ℂ V).toAffineMap p q

private theorem checked_word {M : Model} {n : ℕ} (hM : M.IsSound n) (hn : n ≠ 0)
    {r : ℝ} (hr : √(M.α + M.β * φ) ≤ r) {w : List Letter} {V : Cyc}
    (hV : embed V ≠ 0) {p₀ q₀ p₁ q₁ dp dq : ℤ}
    (hlt : (p₀ + q₀ * φ : ℝ) < p₁ + q₁ * φ)
    (hcheck : M.wordCheck w (linePt V p₀ q₀) (linePt V p₁ q₁)
      (linePt V (p₀ + dp) (q₀ + dq)) (linePt V (p₁ + dp) (q₁ + dq)) = true) :
    (∀ t ∈ Icc (p₀ + q₀ * φ : ℝ) (p₁ + q₁ * φ),
      WordValid n r w (t • embed V) (t • embed V)) ∧
      (∀ z, globalWord n w z = z + (dp + dq * φ : ℝ) • embed V) := by
  obtain ⟨hw, hp, hq⟩ := valid_and_run_of_wordCheck hM hr hcheck
  rw [embed_linePt, embed_linePt, ← Complex.real_smul, ← Complex.real_smul] at hw
  have hemp (p q : ℤ) : embed (linePt V p q) = embed V * linePoint (p + q * φ) 0 := by
    rw [embed_linePt, linePoint]
    simp [mul_comm]
  have hadd (p q : ℤ) : ((p + dp : ℤ) : ℝ) + (q + dq : ℤ) * φ =
      (p + q * φ) + (dp + dq * φ) := by
    push_cast
    ring
  simp only [hemp, hadd] at hp hq
  have htrans := (globalWord_translation_of_endpoints (a := 0) (b := dp + dq * φ) hn hV hlt.ne
    (by simpa only [add_zero] using hp) (by simpa only [add_zero] using hq)).2
  refine ⟨fun t ht ↦ wordValid_self_of_mem_segment hw ?_, ?_⟩
  · rw [← smul_image_Icc _ hlt.le]
    exact mem_image_of_mem _ ht
  · simpa only [sub_zero, Complex.real_smul, mul_comm (embed V)] using htrans

private theorem wordCovers_of_three_words {n : ℕ} {r : ℝ} {V : ℂ}
    {p t a b : ℝ} (ha : 0 < a) (hb : 0 < b) {A B C : List Letter}
    (hA : (∀ x ∈ Icc p t, WordValid n r A (x • V) (x • V)) ∧
      (∀ z, globalWord n A z = z + a • V))
    (hB : (∀ x ∈ Icc t (p + b), WordValid n r B (x • V) (x • V)) ∧
      (∀ z, globalWord n B z = z + a • V))
    (hC : (∀ x ∈ Icc (p + b) (p + a + b), WordValid n r C (x • V) (x • V)) ∧
      (∀ z, globalWord n C z = z + (-b) • V)) :
    HasWordCover n r 2 (segment ℝ (p • V) (p • V + b • V)) (a • V) ∧
      HasWordCover n r 2 (segment ℝ (p • V) (p • V + a • V)) (b • V) := by
  classical
  constructor
  · rw [← add_smul, ← smul_image_Icc V (by linarith)]
    refine ⟨{A, B}, Finset.card_le_two, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x t with hxt | htx
    · exact ⟨A, Finset.mem_insert_self _ _, hA.2, hA.1 x ⟨hx.1, hxt⟩⟩
    · exact ⟨B, by simp, hB.2, hB.1 x ⟨htx, hx.2⟩⟩
  · rw [← add_smul, ← smul_image_Icc V (by linarith)]
    refine ⟨{C.reverse.map inverseLetter}, by simp, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, Finset.mem_singleton_self _, fun z ↦ ?_, ?_⟩
    · have hz := globalWord_reverse_inverse n C (z + b • V)
      rwa [hC.2, neg_smul, add_neg_cancel_right] at hz
    · have h := wordValid_reverse_inverse (hC.1 (x + b) (by
        exact ⟨add_le_add_left hx.1 _, add_le_add_left hx.2 _⟩))
      rwa [hC.2, ← add_smul, add_neg_cancel_right] at h

private theorem hasSplitChord_of_wordCovers {n : ℕ} {r : ℝ} {p u v : ℂ} {ρ : ℝ}
    (hu : u ≠ 0) (hρ : 0 < ρ) (hirr : Irrational ρ) (hratio : v = ρ • u)
    (hc : HasWordCover n r 2 (segment ℝ p (p + v)) u ∧
      HasWordCover n r 2 (segment ℝ p (p + u)) v) :
    ∃ ε > 0, HasSplitChord n r 2 ε :=
  ⟨‖u‖ + ‖v‖, add_pos_of_pos_of_nonneg (norm_pos_iff.2 hu) (norm_nonneg _),
    p, u, v, hu, ⟨ρ, hρ, hirr, hratio⟩, le_rfl, hc⟩

/-- The two translation covers on the fivefold chord, based at its negative endpoint. -/
theorem five_chord_wordCovers :
    let u := (2 * φ - 2) • embed pointE
    let v := (φ - 1) • u
    HasWordCover 5 (criticalRadius 5) 2 (segment ℝ (-embed pointE) (-embed pointE + v)) u ∧
      HasWordCover 5 (criticalRadius 5) 2 (segment ℝ (-embed pointE) (-embed pointE + u)) v := by
  have hr : √(pentagon.α + pentagon.β * φ) ≤ criticalRadius 5 := by
    rw [criticalRadius_five]
    simp [pentagon]
  have h₁ := checked_word pentagon_isSound (by decide) hr Five.embed_pointE_ne_zero
    (w := Five.word₁) (p₀ := -1) (q₀ := 0) (p₁ := 1) (q₁ := -1) (dp := -2) (dq := 2)
    (by push_cast; linarith only [Real.goldenRatio_lt_two]) (by decide)
  have h₂ := checked_word pentagon_isSound (by decide) hr Five.embed_pointE_ne_zero
    (w := Five.word₂) (p₀ := 1) (q₀ := -1) (p₁ := 3) (q₁ := -2) (dp := -2) (dq := 2)
    (by push_cast; linarith only [Real.goldenRatio_lt_two]) (by decide)
  have h₃ := checked_word pentagon_isSound (by decide) hr Five.embed_pointE_ne_zero
    (w := Five.word₃) (p₀ := 3) (q₀ := -2) (p₁ := 1) (q₁ := 0) (dp := -4) (dq := 2)
    (by push_cast; linarith only [Real.one_lt_goldenRatio]) (by decide)
  dsimp only
  rw [← mul_smul, show (φ - 1) * (2 * φ - 2) = 4 - 2 * φ by
    linear_combination 2 * Real.goldenRatio_sq]
  refine (neg_one_smul ℝ (embed pointE)) ▸ wordCovers_of_three_words
    (V := embed pointE) (p := -1) (t := 1 - φ) (a := 2 * φ - 2) (b := 4 - 2 * φ)
    (by linarith only [Real.one_lt_goldenRatio]) (by linarith only [Real.goldenRatio_lt_two])
    (A := Five.word₁) (B := Five.word₂) (C := Five.word₃) ?_ ?_ ?_
  · convert h₁ using 2 <;> push_cast <;> ring_nf
  · convert h₂ using 2 <;> push_cast <;> ring_nf
  · convert h₃ using 2 <;> push_cast <;> ring_nf

/-- The fivefold critical chord gives a split chord of positive width with at most two
words per cover. -/
theorem exists_hasSplitChord_five : ∃ ε > 0, HasSplitChord 5 (criticalRadius 5) 2 ε := by
  refine hasSplitChord_of_wordCovers (ρ := φ - 1) ?_ (sub_pos.2 Real.one_lt_goldenRatio)
    (by simpa using Real.goldenRatio_irrational.sub_ratCast 1) rfl five_chord_wordCovers
  exact smul_ne_zero (by linarith only [Real.one_lt_goldenRatio]) Five.embed_pointE_ne_zero

/-- The tenfold critical chord gives a split chord of positive width with at most two
words per cover. -/
theorem exists_hasSplitChord_ten : ∃ ε > 0, HasSplitChord 10 (criticalRadius 10) 2 ε := by
  have hr : √(Ten.model.α + Ten.model.β * φ) ≤ criticalRadius 10 :=
    Ten.sqrt_model_le (le_of_eq criticalRadius_ten.symm)
  have h₁ := checked_word Ten.model_isSound (by decide) hr Ten.embed_dirU_ne_zero
    (w := Ten.word₁) (p₀ := 1) (q₀ := -2) (p₁ := 1) (q₁ := -1) (dp := -2) (dq := 2)
    (by push_cast; linarith only [Real.goldenRatio_pos]) (by decide)
  have h₂ := checked_word Ten.model_isSound (by decide) hr Ten.embed_dirU_ne_zero
    (w := Ten.word₂) (p₀ := 1) (q₀ := -1) (p₁ := 1) (q₁ := 0) (dp := -2) (dq := 2)
    (by push_cast; linarith only [Real.goldenRatio_pos]) (by decide)
  have h₃ := checked_word Ten.model_isSound (by decide) hr Ten.embed_dirU_ne_zero
    (w := Ten.word₃) (p₀ := 1) (q₀ := 0) (p₁ := -1) (q₁ := 2) (dp := 0) (dq := -2)
    (by push_cast; linarith only [Real.one_lt_goldenRatio]) (by decide)
  have ha : 0 < 2 * φ - 2 := by linarith only [Real.one_lt_goldenRatio]
  refine hasSplitChord_of_wordCovers (ρ := φ + 1)
    (smul_ne_zero ha.ne' Ten.embed_dirU_ne_zero) (by positivity)
    (by simpa using Real.goldenRatio_irrational.add_ratCast 1) ?_
    (wordCovers_of_three_words (p := 1 - 2 * φ) (t := 1 - φ) (b := 2 * φ)
      ha (by positivity) (A := Ten.word₁) (B := Ten.word₂) (C := Ten.word₃) ?_ ?_ ?_)
  · rw [← mul_smul, show (φ + 1) * (2 * φ - 2) = 2 * φ by
      linear_combination 2 * Real.goldenRatio_sq]
  · convert h₁ using 2 <;> push_cast <;> ring_nf
  · convert h₂ using 2 <;> push_cast <;> ring_nf
  · convert h₃ using 2 <;> push_cast <;> ring_nf

/-- The fivefold split chord persists at all radii above the critical radius. -/
theorem exists_hasSplitChord_five_forall_gt :
    ∃ ε > 0, ∀ r > criticalRadius 5, HasSplitChord 5 r 2 ε := by
  obtain ⟨ε, hε, h⟩ := exists_hasSplitChord_five
  exact ⟨ε, hε, fun _ hr ↦ h.mono hr.le⟩

/-- The tenfold split chord persists at all radii above the critical radius. -/
theorem exists_hasSplitChord_ten_forall_gt :
    ∃ ε > 0, ∀ r > criticalRadius 10, HasSplitChord 10 r 2 ε := by
  obtain ⟨ε, hε, h⟩ := exists_hasSplitChord_ten
  exact ⟨ε, hε, fun _ hr ↦ h.mono hr.le⟩

end TDCSG.Family

end
