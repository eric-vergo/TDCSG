/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TDCSG.Walls.StarLowerAffine
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TDCSG.Walls.PentagridFaces

/-!
# A Borel transversal on opposite fivefold tracks

The paired parameters `t = 1/2 + s` and `u = 1/2 + α s` avoid independent
translations for a generic slope. Exclude the countably many source parameters
that admit a rotation into either track or a pair of translations exchanging
the two sites.
-/

@[expose] public section

open Complex MeasureTheory Set TDCSG.CriticalRadius

namespace TDCSG.Five

private theorem not_countable_openInterval {a b : ℝ} (hab : a < b) : ¬ (Ioo a b).Countable := by
  intro h
  have hz := h.measure_zero volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  exact (sub_pos.mpr hab).not_ge hz

private noncomputable def trackCrossings (v c c' : ℂ) : Set ℝ :=
  range fun p : Fin 5 × Label ↦ -(((dir p.1 * c + Label.proj p.2 - c') / v).im) / (dir p.1).im

private theorem countable_trackCrossings (v c c' : ℂ) : (trackCrossings v c c').Countable :=
  countable_range _

private theorem globalWord_translation_of_notMem_trackCrossings {v c c' : ℂ} (hv : v ≠ 0)
    {s t : ℝ} {w : List Letter} (hs : s ∉ trackCrossings v c c')
    (h : globalWord 5 w (c + (s : ℂ) * v) = c' + (t : ℂ) * v) :
    ∃ k : Label, ∀ z, globalWord 5 w z = z + Label.proj k := by
  obtain ⟨d, k, _, hw, -, -⟩ := Label.globalWord_affine_bound w
  have hd : dir d = 1 := by
    by_contra he
    have hdn : d ≠ 0 := fun he' ↦ he (he' ▸ dir_zero)
    have hi : (dir d).im ≠ 0 := by
      simpa using Label.dir_difference_im_ne_zero (j := 0) hdn
    have he' : dir d * (s : ℂ) + (dir d * c + Label.proj k - c') / v = (t : ℂ) := by
      rw [hw] at h
      apply mul_right_cancel₀ hv
      rw [add_mul, div_mul_cancel₀ _ hv]
      linear_combination h
    have hIm : (dir d).im * s + ((dir d * c + Label.proj k - c') / v).im = 0 := by
      simpa [mul_im, add_im] using congrArg Complex.im he'
    apply hs
    exact ⟨(d, k), (div_eq_iff hi).2 (by linear_combination -hIm)⟩
  exact ⟨k, fun z ↦ by rw [hw, hd, one_mul]⟩

private theorem re_proj_div_of_translate {v c c' : ℂ} (hv : v ≠ 0) {k : Label} {s t : ℝ}
    (h : c + (s : ℂ) * v + Label.proj k = c' + (t : ℂ) * v) :
    ((Label.proj k + (c - c')) / v).re = t - s := by
  have he : (Label.proj k + (c - c')) / v = ((t - s : ℝ) : ℂ) := by
    apply (div_eq_iff hv).2
    push_cast
    linear_combination h
  exact congrArg Complex.re he

/-- The opposite tracks admit a Borel family of pairs that cannot be identified by independent
fivefold words, except by two identity maps at equal inputs. An exchange of the sites is also
impossible under independent words. -/
theorem exists_measurableEmbedding_pairedTransversal (a v : ℂ) (hv : v ≠ 0) :
    ∃ η : ℂ → ℝ × ℝ, MeasurableEmbedding η ∧
      (∀ x, η x ∈ Ioo 0 1 ×ˢ Ioo 0 1) ∧
      (∀ (x y : ℂ) (g h : List Letter),
        globalWord 5 g (a + ((η x).1 : ℂ) * v) = a + ((η y).1 : ℂ) * v →
        globalWord 5 h (-a - ((η x).2 : ℂ) * v) = -a - ((η y).2 : ℂ) * v →
        x = y ∧ (∀ z, globalWord 5 g z = z) ∧ ∀ z, globalWord 5 h z = z) ∧
      ∀ (x y : ℂ) (g h : List Letter),
        globalWord 5 g (a + ((η x).1 : ℂ) * v) = -a - ((η y).2 : ℂ) * v →
        globalWord 5 h (-a - ((η x).2 : ℂ) * v) ≠ a + ((η y).1 : ℂ) * v := by
  let projection (k : Label) := (Label.proj k / v).re
  let slopes : Set ℝ := range fun p : Label × Label ↦ -projection p.2 / projection p.1
  obtain ⟨α, hαI, hα⟩ : ∃ α ∈ Ioo (0 : ℝ) 1, α ∉ slopes := by
    by_contra! h
    exact not_countable_openInterval zero_lt_one ((countable_range _).mono h)
  let main (s : ℝ) := 1 / 2 + s
  let opp (s : ℝ) := -(1 / 2 + α * s)
  have hmain : Function.Injective main := fun _ _ h ↦ add_left_cancel h
  have hopp : Function.Injective opp := by
    intro s t h
    change -(1 / 2 + α * s) = -(1 / 2 + α * t) at h
    exact mul_left_cancel₀ hαI.1.ne' (by linarith)
  let rotations := (main ⁻¹' (trackCrossings v a a ∪ trackCrossings v a (-a))) ∪
    (opp ⁻¹' (trackCrossings v (-a) a ∪ trackCrossings v (-a) (-a)))
  have hrot : rotations.Countable :=
    (((countable_trackCrossings ..).union (countable_trackCrossings ..)).preimage hmain).union
      (((countable_trackCrossings ..).union (countable_trackCrossings ..)).preimage hopp)
  let swapA (k : Label) := -((Label.proj k + (a - -a)) / v).re - 1
  let swapB (k : Label) := ((Label.proj k + (-a - a)) / v).re - 1
  let swaps : Set ℝ := range fun p : Label × Label ↦
    (swapA p.1 - α * swapB p.2) / (1 - α ^ 2)
  have hswaps : swaps.Countable := countable_range _
  let S := Ioo (-(1 / 2) : ℝ) (1 / 2) \ (rotations ∪ swaps)
  have hS : MeasurableSet S := measurableSet_Ioo.diff (hrot.union hswaps).measurableSet
  have hSc : ¬ Countable S := fun h ↦
    not_countable_openInterval (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)
      (h.to_set.of_sdiff (hrot.union hswaps))
  have := hS.standardBorel
  have hℂ : ¬ Countable ℂ := fun h ↦ by
    have := h
    exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) ofReal_injective.countable
  let e : ℂ ≃ᵐ S := PolishSpace.measurableEquivOfNotCountable hℂ hSc
  let param (s : ℝ) := (main s, -opp s)
  have hparam : Continuous param := by
    dsimp [param, main, opp]
    fun_prop
  have hparaminj : Function.Injective param := fun _ _ h ↦ hmain (congrArg Prod.fst h)
  have havoidL (s : S) : main s ∉ trackCrossings v a a ∪ trackCrossings v a (-a) :=
    fun h ↦ s.2.2 (Or.inl (Or.inl h))
  have havoidR (s : S) : opp s ∉ trackCrossings v (-a) a ∪ trackCrossings v (-a) (-a) :=
    fun h ↦ s.2.2 (Or.inl (Or.inr h))
  refine ⟨fun x ↦ param (e x), (hparam.continuousOn.measurableEmbedding hS hparaminj.injOn).comp
    e.measurableEmbedding, ?_, ?_, ?_⟩
  · intro x
    have hαx : |α * (e x : ℝ)| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hαI.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hαI.2.le).trans_lt (abs_lt.mpr (e x).2.1)
    obtain ⟨hx₁, hx₂⟩ := (e x).2.1
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hαx
    change 1 / 2 + (e x : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      -(-(1 / 2 + α * (e x : ℝ))) ∈ Ioo (0 : ℝ) 1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro x y g h hg hh
    change globalWord 5 g (a + (main (e x) : ℂ) * v) = a + (main (e y) : ℂ) * v at hg
    have hh' : globalWord 5 h (-a + (opp (e x) : ℂ) * v) = -a + (opp (e y) : ℂ) * v := by
      simpa only [param, ofReal_neg, sub_eq_add_neg, neg_mul, neg_neg] using hh
    obtain ⟨k, hgk⟩ := globalWord_translation_of_notMem_trackCrossings hv
      (fun h ↦ havoidL (e x) (Or.inl h)) hg
    obtain ⟨l, hhl⟩ := globalWord_translation_of_notMem_trackCrossings hv
      (fun h ↦ havoidR (e x) (Or.inr h)) hh'
    rw [hgk] at hg
    rw [hhl] at hh'
    have hk : projection k = (e y : ℝ) - (e x : ℝ) := by
      simpa only [projection, sub_self, add_zero, main, add_sub_add_left_eq_sub] using
        re_proj_div_of_translate hv hg
    have hl : projection l = -(α * ((e y : ℝ) - (e x : ℝ))) := by
      have he := re_proj_div_of_translate hv hh'
      simp only [sub_self, add_zero, opp, neg_sub_neg, add_sub_add_left_eq_sub] at he
      change (Label.proj l / v).re = _
      linarith
    have hs : (e x : ℝ) = (e y : ℝ) := by
      by_contra hne
      have hn : projection k ≠ 0 := hk.trans_ne (sub_ne_zero.mpr (Ne.symm hne))
      apply hα
      refine ⟨(k, l), ?_⟩
      change -projection l / projection k = α
      rw [div_eq_iff hn, hk, hl, neg_neg]
    have he := e.injective (Subtype.ext hs)
    subst y
    have hkz := add_left_cancel (hg.trans (add_zero _).symm)
    have hlz := add_left_cancel (hh'.trans (add_zero _).symm)
    exact ⟨rfl, fun z ↦ by rw [hgk, hkz, add_zero], fun z ↦ by rw [hhl, hlz, add_zero]⟩
  · intro x y g h hg hh
    have hg' : globalWord 5 g (a + (main (e x) : ℂ) * v) = -a + (opp (e y) : ℂ) * v := by
      simpa only [param, ofReal_neg, sub_eq_add_neg, neg_mul, neg_neg] using hg
    have hh' : globalWord 5 h (-a + (opp (e x) : ℂ) * v) = a + (main (e y) : ℂ) * v := by
      simpa only [param, ofReal_neg, sub_eq_add_neg, neg_mul, neg_neg] using hh
    obtain ⟨k, hgk⟩ := globalWord_translation_of_notMem_trackCrossings hv
      (fun h ↦ havoidL (e x) (Or.inr h)) hg'
    obtain ⟨l, hhl⟩ := globalWord_translation_of_notMem_trackCrossings hv
      (fun h ↦ havoidR (e x) (Or.inl h)) hh'
    rw [hgk] at hg'
    rw [hhl] at hh'
    have hk : swapA k = (e x : ℝ) + α * (e y : ℝ) := by
      have he := re_proj_div_of_translate hv hg'
      dsimp only [swapA, opp, main] at he ⊢
      linarith
    have hl : swapB l = α * (e x : ℝ) + (e y : ℝ) := by
      have he := re_proj_div_of_translate hv hh'
      dsimp only [swapB, opp, main] at he ⊢
      linarith
    apply (e x).2.2
    refine Or.inr ⟨(k, l), ?_⟩
    change (swapA k - α * swapB l) / (1 - α ^ 2) = (e x : ℝ)
    have hne : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by
      nlinarith [mul_pos hαI.1 (sub_pos.mpr hαI.2)]))
    apply (div_eq_iff hne).2
    linear_combination hk - α * hl

end TDCSG.Five

end
