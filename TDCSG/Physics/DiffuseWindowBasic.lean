/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.OrbitMeterBase
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-! # Area densities and single-site readings of fivefold windows -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Walls.OrbitMeter

namespace TDCSG.Physics.DiffuseWindow

/-- Indicator of the actual closed seed sublevel in physical coordinates. -/
def window (r : ℝ) : ℂ → ℝ := (closedSublevel r).indicator (fun _ ↦ 1)

/-- The site with physical coordinate `z` sees the offset `x` in sector `r`. -/
def value (r : ℝ) (x z : ℂ) : ℝ := window r (z - x)

theorem area_pos {r : ℝ} (hr : criticalRadius 5 < r) :
    0 < volume.real (closedSublevel r) := by
  have h : ball (0 : ℂ) (r - criticalRadius 5) ⊆ closedSublevel r :=
    ball_subset_closedBall.trans
      ((closedBall_subset_strictSublevelClosure hr (zero_mem_closedSublevel le_rfl)).trans
        (strictSublevelClosure_subset_closedSublevel r))
  exact ENNReal.toReal_pos
    ((measure_ball_pos volume _ (sub_pos.mpr hr)).trans_le (measure_mono h)).ne'
    (isCompact_closedSublevel r).measure_lt_top.ne

theorem integral_window (r : ℝ) : ∫ x, window r x = volume.real (closedSublevel r) :=
  integral_indicator_one (isClosed_closedSublevel r).measurableSet

theorem measurable_window (r : ℝ) : Measurable (window r) :=
  measurable_const.indicator (isClosed_closedSublevel r).measurableSet

theorem window_nonneg (r : ℝ) (x : ℂ) : 0 ≤ window r x :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem window_le_one (r : ℝ) (x : ℂ) : window r x ≤ 1 := by
  by_cases hx : x ∈ closedSublevel r <;> simp [window, hx]

/-- Conditions on one unnormalized sector density, before translation. -/
structure Density (g : ℂ → ℝ) : Prop where
  measurable : Measurable g
  compact : HasCompactSupport g
  nonneg : ∀ x, 0 ≤ g x
  integrable : Integrable g volume
  positive : 0 < ∫ x, g x

theorem density_window {r : ℝ} (hr : criticalRadius 5 < r) : Density (window r) where
  measurable := measurable_window r
  compact := HasCompactSupport.intro (isCompact_closedSublevel r)
    fun _ hx ↦ indicator_of_notMem hx _
  nonneg := window_nonneg r
  integrable := (integrable_indicator_iff (isClosed_closedSublevel r).measurableSet).mpr
    (integrableOn_const (isCompact_closedSublevel r).measure_lt_top.ne)
  positive := (integral_window r).symm ▸ area_pos hr

/-- Ordinary real convolution for area measure. -/
def conv (f g : ℂ → ℝ) : ℂ → ℝ := convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

theorem conv_comm (f g : ℂ → ℝ) : conv f g = conv g f :=
  convolution_symm (ContinuousLinearMap.mul ℝ ℝ) (by
    exact ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x)

/-- Adding a window to a translated density translates its entire reading. -/
theorem integral_slide (g : ℂ → ℝ) (r : ℝ) (t z : ℂ) :
    (∫ x, g (x - t) * value r x z) = conv (window r) g (z - t) := by
  rw [conv, convolution_mul, ← integral_sub_left_eq_self _ volume z]
  simp only [value, sub_sub_cancel, sub_right_comm z t, mul_comm]

variable {ι : Type} [Fintype ι]

/-- A finite register of real amplitudes on physical offsets. Every logical letter
uses every distinct radius with the same positive sector probabilities. -/
structure Code (r : ι → ℝ) where
  distinct : Function.Injective r
  above : ∀ i, criticalRadius 5 < r i
  amp : ι → ι → ℂ → ℝ
  measurable : ∀ k i, Measurable (amp k i)
  compact : ∀ k i, HasCompactSupport (amp k i)
  nonneg : ∀ k i x, 0 ≤ amp k i x
  integrable : ∀ k i, Integrable (fun x ↦ amp k i x ^ 2) volume
  prior : ι → ℝ
  mass : ∀ k i, ∫ x, amp k i x ^ 2 = prior i
  positive : ∀ i, 0 < prior i
  normalized : ∑ i, prior i = 1
  separated : ∀ k l, k ≠ l → ∀ i, Disjoint (tsupport (amp k i)) (tsupport (amp l i))
  profile : ℂ → ℝ
  reading : ∀ z k, ∑ i, (∫ x, amp k i x ^ 2 * value (r i) x z) = profile z

theorem Code.disjoint {r : ι → ℝ} (C : Code r) (k l : ι) (h : k ≠ l) (i : ι) (x : ℂ) :
    C.amp k i x * C.amp l i x = 0 := by
  rw [mul_eq_zero]
  by_contra! hx
  exact Set.disjoint_left.mp (C.separated k l h i) (subset_tsupport _ hx.1)
    (subset_tsupport _ hx.2)

theorem Code.norm_sq {r : ι → ℝ} (C : Code r) (k : ι) :
    ∑ i, (∫ x, C.amp k i x ^ 2) = 1 := by
  simp_rw [C.mass, C.normalized]

/-- Separate all translates, using one step size for the whole finite family. -/
theorem separate {α : Type} [Finite α] (g : α → ℂ → ℝ) (hg : ∀ i, Density (g i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ (u v : ℕ), u ≠ v → ∀ i (x : ℂ),
      x - (u * d : ℝ) ∉ tsupport (g i) ∨ x - (v * d : ℝ) ∉ tsupport (g i) := by
  obtain ⟨B, hB⟩ := (isCompact_iUnion fun i ↦ (hg i).compact.isCompact).isBounded.subset_ball 0
  let d := 2 * |B| + 1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d, hd, fun u v h i x ↦ ?_⟩
  have bound (y : ℂ) (hy : y ∈ tsupport (g i)) : ‖y‖ < B := by
    simpa using mem_ball.mp (hB (mem_iUnion.mpr ⟨i, hy⟩))
  have sep : 1 ≤ |(u : ℝ) - v| := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [abs_sub_comm]
      exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast h : (u : ℝ) + 1 ≤ v))
        (le_abs_self _)
    · exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast h : (v : ℝ) + 1 ≤ u))
        (le_abs_self _)
  by_contra! hx
  have hdist := (norm_sub_le (x - (v * d : ℝ)) (x - (u * d : ℝ))).trans_lt
    (add_lt_add (bound _ hx.2) (bound _ hx.1))
  rw [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, ← sub_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos hd] at hdist
  linarith [mul_le_mul_of_nonneg_right sep hd.le, show d = 2 * |B| + 1 from rfl, le_abs_self B]

/-- Assemble a code when the sector windows complete the densities to a
common convolution. Each row of the shift table permutes the shifts, and
each column separates the logical letters. -/
theorem assemble [Nonempty ι] {r : ι → ℝ} (hr : ∀ i, criticalRadius 5 < r i)
    (hd : Function.Injective r) (g : ι → ℂ → ℝ) (hg : ∀ i, Density (g i))
    (F : ℂ → ℝ) (hF : ∀ i, conv (window (r i)) (g i) = F)
    (shift : ι → ℂ) (slot : ι → ι → ι) (hslot : ∀ k, Function.Bijective (slot k))
    (hsep : ∀ k l, k ≠ l → ∀ i x,
      x - shift (slot k i) ∉ tsupport (g i) ∨ x - shift (slot l i) ∉ tsupport (g i)) :
    ∃ C : Code r, ∀ k i x,
      C.amp k i x ^ 2 = g i (x - shift (slot k i)) / ∑ j, (∫ y, g j y) := by
  let M := ∑ j, (∫ y, g j y)
  have hM : 0 < M := Finset.sum_pos (fun i _ ↦ (hg i).positive) Finset.univ_nonempty
  let a := fun k i (x : ℂ) ↦ √(g i (x - shift (slot k i)) / M)
  have ha (k i : ι) (x : ℂ) : a k i x ^ 2 = g i (x - shift (slot k i)) / M :=
    Real.sq_sqrt (div_nonneg ((hg i).nonneg _) hM.le)
  have hsub (k i : ι) : tsupport (a k i) ⊆
      (fun x ↦ x - shift (slot k i)) ⁻¹' tsupport (g i) := by
    apply closure_minimal _ (isClosed_tsupport _ |>.preimage (continuous_id.sub continuous_const))
    intro x hx
    apply subset_tsupport
    change g i (x - shift (slot k i)) ≠ 0
    intro h
    exact hx (by simp [a, h])
  refine ⟨{
    distinct := hd
    above := hr
    amp := a
    measurable := fun k i ↦
      (((hg i).measurable.comp (measurable_id.sub measurable_const)).div_const M).sqrt
    compact := fun k i ↦
      ((hg i).compact.comp_homeomorph (Homeomorph.subRight (shift (slot k i)))).comp_left
        (g := fun y ↦ √(y / M)) (by simp)
    nonneg := fun _ _ _ ↦ Real.sqrt_nonneg _
    integrable := fun k i ↦ ?_
    prior := fun i ↦ (∫ x, g i x) / M
    mass := fun k i ↦ ?_
    positive := fun i ↦ div_pos (hg i).positive hM
    normalized := ?_
    separated := fun k l h i ↦ Set.disjoint_left.mpr fun {x} hx hy ↦
      (hsep k l h i x).elim (fun hn ↦ hn (hsub k i hx)) (fun hn ↦ hn (hsub l i hy))
    profile := fun z ↦ ∑ i, F (z - shift i) / M
    reading := fun z k ↦ ?_
  }, ha⟩
  · simp_rw [ha]
    exact ((hg i).integrable.comp_sub_right _).div_const _
  · simp_rw [ha, integral_div, integral_sub_right_eq_self]
  · rw [← Finset.sum_div]
    exact div_self hM.ne'
  · refine Fintype.sum_bijective _ (hslot k) _ _ fun i ↦ ?_
    simp_rw [ha, div_mul_eq_mul_div, integral_div, integral_slide, hF]

end TDCSG.Physics.DiffuseWindow
