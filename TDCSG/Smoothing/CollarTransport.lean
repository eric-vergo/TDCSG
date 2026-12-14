/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Invariant
public import TDCSG.Smoothing.RandomTwistWords

/-!
# Marked crossings before first entry

Discount the first letter whenever it leaves a marked patch. Integrating the finite
first-hit recursion against a cutoff charges every marked departure to the same
inverse-twist drift, independently of the horizon. The undiscounted first-hit
probability costs at most one such drift per tick.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace TDCSG.Smoothing.CollarTransport

open RandomTwist

variable {p s : ℝ} {f g : ℝ → ℝ} {U H : Set ℂ} {φ h : ℂ → ℝ}

/-- Total absolute drift under the inverse letters with the original weights. -/
def flux (p : ℝ) (f g : ℝ → ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ x, |drift p (twist 0 (-f)) (twist 1 (-g)) φ x|

/-- Multiply a first-letter contribution by a discount on the marked patch. -/
def weight (U : Set ℂ) (s : ℝ) (x : ℂ) : ℝ := by
  classical
  exact if x ∈ U then s else 1

open Classical in
/-- Expected discount to the power of the number of marked first letters up to
first entry in H, with zero contribution from paths still waiting after n ticks. -/
def entry (p s : ℝ) (f g : ℝ → ℝ) (U H : Set ℂ) : ℕ → ℂ → ℝ
  | 0 => H.indicator fun _ ↦ 1
  | n + 1 => H.piecewise (fun _ ↦ 1) (fun x ↦
      p * (weight U s x * entry p s f g U H n (twist 0 f x)) +
      (1 - p) * entry p s f g U H n (twist 1 g x))

private theorem weighted_integrable (hφ : Integrable φ) (hh : Measurable h)
    (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x ↦ φ x * h x) := by
  refine hφ.mul_bdd (c := 1) hh.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

private theorem duality (c : ℂ) (hf : Measurable f) (hm : Measurable φ)
    (hh : Measurable h) :
    (∫ x, φ x * h (twist c f x)) = ∫ x, φ (twist c (-f) x) * h x := by
  have ha := measurePreserving_volume_twist c hf
  have hi := measurePreserving_volume_twist c hf.neg
  have hprod : Measurable (fun x ↦ φ (twist c (-f) x) * h x) :=
    (hm.comp hi.measurable).mul hh
  have he := integral_map (μ := volume) ha.measurable.aemeasurable
    (hprod.aestronglyMeasurable (μ := Measure.map (twist c f) volume))
  rw [ha.map_eq] at he
  simpa only [twist_neg_twist] using he.symm

/-- One step tested against a cutoff costs at most the absolute inverse drift.
The test itself need not be integrable. -/
theorem average_bound (p : ℝ) (hf : Measurable f) (hg : Measurable g)
    (hm : Measurable φ) (hφ : Integrable φ) (hh : Measurable h)
    (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    (∫ x, φ x * average p (twist 0 f) (twist 1 g) h x) ≤
      (∫ x, φ x * h x) + flux p f g φ := by
  have ha := measurePreserving_volume_twist 0 hf
  have hc := measurePreserving_volume_twist 1 hg
  have hi := (measurePreserving_volume_twist 0 hf.neg).integrable_comp_of_integrable hφ
  have hj := (measurePreserving_volume_twist 1 hg.neg).integrable_comp_of_integrable hφ
  have hd : Integrable (drift p (twist 0 (-f)) (twist 1 (-g)) φ) :=
    ((hi.const_mul p).add (hj.const_mul (1 - p))).sub hφ
  have h₁ := weighted_integrable hφ (hh.comp ha.measurable) (fun x ↦ hb _)
  have h₂ := weighted_integrable hφ (hh.comp hc.measurable) (fun x ↦ hb _)
  have h₃ := weighted_integrable hi hh hb
  have h₄ := weighted_integrable hj hh hb
  simp only [Function.comp_def] at h₁ h₂ h₃ h₄
  simp only [average, mul_add, mul_left_comm (φ _) p, mul_left_comm (φ _) (1 - p)]
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul,
    duality 0 hf hm hh, duality 1 hg hm hh, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₃.const_mul _) (h₄.const_mul _), flux,
    ← integral_add (weighted_integrable hφ hh hb) hd.abs]
  apply integral_mono ((h₃.const_mul p).add (h₄.const_mul (1 - p)))
    ((weighted_integrable hφ hh hb).add hd.abs)
  intro x
  let d := drift p (twist 0 (-f)) (twist 1 (-g)) φ x
  have hle : d * h x ≤ |d| :=
    (mul_le_mul_of_nonneg_right (le_abs_self d) (hb x).1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hb x).2)
  dsimp [d, drift, average] at hle ⊢
  linear_combination hle

private theorem entry_mem {x : ℂ} (hx : x ∈ H) (n : ℕ) :
    entry p s f g U H n x = 1 := by
  cases n <;> simp [entry, hx]

private theorem weight_bounds (hs : s ∈ Icc (0 : ℝ) 1) (x : ℂ) :
    weight U s x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ U <;> simp [weight, hx, hs]

/-- A finite discounted first-hit value is a subprobability. -/
theorem entry_bounds (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (x : ℂ) : entry p s f g U H n x ∈ Icc (0 : ℝ) 1 := by
  classical
  induction n generalizing x with
  | zero => by_cases hx : x ∈ H <;> simp [entry, hx]
  | succ n ih =>
    by_cases hx : x ∈ H
    · simp [entry_mem hx]
    rw [entry, piecewise_eq_of_notMem _ _ _ hx]
    have hw := weight_bounds (U := U) hs x
    have ha := ih (twist 0 f x)
    have hb := ih (twist 1 g x)
    have hq := sub_nonneg.mpr hp.2
    refine ⟨add_nonneg (mul_nonneg hp.1 (mul_nonneg hw.1 ha.1)) (mul_nonneg hq hb.1), ?_⟩
    exact (add_le_add (mul_le_of_le_one_right hp.1
      ((mul_le_of_le_one_right hw.1 ha.2).trans hw.2))
      (mul_le_of_le_one_right hq hb.2)).trans_eq (by ring)

/-- Borel patches and targets give Borel discounted entry probabilities. -/
theorem measurable_entry (hf : Measurable f) (hg : Measurable g)
    (hU : MeasurableSet U) (hH : MeasurableSet H) (n : ℕ) :
    Measurable (entry p s f g U H n) := by
  induction n with
  | zero => exact measurable_const.indicator hH
  | succ n ih =>
    have hw : Measurable (weight U s) := measurable_const.piecewise hU measurable_const
    have ha := ih.comp (measurePreserving_volume_twist 0 hf).measurable
    have hb := ih.comp (measurePreserving_volume_twist 1 hg).measurable
    rw [entry]
    exact measurable_const.piecewise hH
      ((measurable_const.mul (hw.mul ha)).add (measurable_const.mul hb))

/-- Extending the horizon retains all earlier contributions. -/
theorem entry_mono (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (x : ℂ) : entry p s f g U H n x ≤ entry p s f g U H (n + 1) x := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases hx : x ∈ H
    · simp [entry_mem hx]
    rw [entry, indicator_of_notMem hx]
    exact (entry_bounds hp hs _ _).1
  | succ n ih =>
    by_cases hx : x ∈ H
    · simp [entry_mem hx]
    simp only [entry,
      piecewise_eq_of_notMem _ _ _ hx]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (ih _) (weight_bounds hs x).1) hp.1)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hp.2))

/-- Discounting actual first-letter crossings controls the transform after the
crossing, integrated over starting sites of that letter. No hitting-time
hypothesis or regularity of the boundary of either set is needed. -/
theorem marked_entry (hp : p ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hg : Measurable g) (hU : MeasurableSet U) (hH : MeasurableSet H)
    (hm : Measurable φ) (hφ : Integrable φ) (hn : ∀ x, 0 ≤ φ x)
    (hu : ∀ x ∈ U, φ x = 1) (he : ∀ x ∈ H, φ x = 0) (n : ℕ) :
    p * (1 - s) * (∫ x in U, entry p s f g U H n (twist 0 f x)) ≤ flux p f g φ := by
  classical
  let h := entry p s f g U H n
  have hh : Measurable h := measurable_entry hf hg hU hH n
  have hb : ∀ x, h x ∈ Icc (0 : ℝ) 1 := entry_bounds hp hs n
  have ha := measurePreserving_volume_twist 0 hf
  have hc := measurePreserving_volume_twist 1 hg
  have h₁ := weighted_integrable hφ (hh.comp ha.measurable) (fun x ↦ hb _)
  have h₂ := weighted_integrable hφ (hh.comp hc.measurable) (fun x ↦ hb _)
  have h₃ := weighted_integrable hφ hh hb
  let a := twist 0 f
  let b := twist 1 g
  have ht : Integrable (fun x ↦ φ x * average p a b h x) := by
    simp only [average, mul_add, mul_left_comm (φ _) p, mul_left_comm (φ _) (1 - p)]
    exact (h₁.const_mul p).add (h₂.const_mul (1 - p))
  let m := U.indicator fun x ↦ h (a x)
  have hi : Integrable m := by
    convert h₁.indicator hU using 1
    ext x
    by_cases hx : x ∈ U
    · simp [m, a, hx, hu x hx]
    · simp [m, hx]
  have hstep : ∀ x, φ x * h x + p * (1 - s) * m x ≤ φ x * average p a b h x := by
    intro x
    by_cases hx : x ∈ H
    · have hxu : x ∉ U := fun h' ↦ zero_ne_one ((he x hx).symm.trans (hu x h'))
      simp [m, hxu, he x hx]
    have hm' := mul_le_mul_of_nonneg_left
      (entry_mono (f := f) (g := g) (U := U) hp hs n x (H := H)) (hn x)
    rw [entry, piecewise_eq_of_notMem _ _ _ hx] at hm'
    by_cases hxu : x ∈ U
    · simp only [hu x hxu, weight, hxu, ↓reduceIte] at hm'
      simp only [m, a, b, h, indicator_of_mem hxu, average, hu x hxu]
      linear_combination hm'
    · simpa only [m, a, b, h, indicator_of_notMem hxu, average, weight, hxu, ↓reduceIte,
        one_mul, mul_zero, add_zero] using hm'
  have hi' := (integral_mono (h₃.add (hi.const_mul (p * (1 - s)))) ht hstep).trans
    (average_bound p hf hg hm hφ hh hb)
  simp only [Pi.add_apply] at hi'
  rw [integral_add h₃ (hi.const_mul _), integral_const_mul, add_le_add_iff_left] at hi'
  simpa only [m, h, a, integral_indicator hU] using hi'

/-- Every first hit through tick n, including time zero, costs at most n times
the flux when weighted by a nonnegative cutoff vanishing on the target. -/
theorem early_entry (hp : p ∈ Icc (0 : ℝ) 1) (hf : Measurable f) (hg : Measurable g)
    (hH : MeasurableSet H) (hm : Measurable φ) (hφ : Integrable φ)
    (he : ∀ x ∈ H, φ x = 0) (n : ℕ) :
    (∫ x, φ x * hitProbability p (twist 0 f) (twist 1 g) H n x) ≤
      (n : ℝ) * flux p f g φ := by
  let a := twist 0 f
  let b := twist 1 g
  have ha := measurePreserving_volume_twist 0 hf
  have hb := measurePreserving_volume_twist 1 hg
  classical
  have hmeas (k : ℕ) : Measurable (hitProbability p a b H k) := by
    induction k with
    | zero => exact measurable_const.indicator hH
    | succ k ih =>
      have hu : hitProbability p a b H (k + 1) =
          H.piecewise (fun _ ↦ 1) (average p a b (hitProbability p a b H k)) := by
        ext x
        by_cases hx : x ∈ H <;> simp [hx, hitProbability_succ_of_notMem]
      rw [hu]
      exact measurable_const.piecewise hH ((measurable_const.mul (ih.comp ha.measurable)).add
        (measurable_const.mul (ih.comp hb.measurable)))
  induction n with
  | zero =>
    have hz : (fun x ↦ φ x * hitProbability p a b H 0 x) = fun _ ↦ (0 : ℝ) := by
      ext x
      by_cases hx : x ∈ H <;> simp [hitProbability, hx, he]
    simp [a, b] at hz
    simp [hz]
  | succ n ih =>
    have hstep (x : ℂ) : φ x * hitProbability p a b H (n + 1) x =
        φ x * average p a b (hitProbability p a b H n) x := by
      by_cases hx : x ∈ H
      · simp [he x hx]
      rw [hitProbability_succ_of_notMem H n hx]
    dsimp only [a, b] at hstep
    simp only [hstep]
    apply (average_bound p hf hg hm hφ (hmeas n)
      (fun x ↦ ⟨hitProbability_nonneg hp.1 hp.2 H n x,
        hitProbability_le_one hp.1 hp.2 H n x⟩)).trans
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add_left ih _

end TDCSG.Smoothing.CollarTransport
