/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.StarMeterCrop
public import TDCSG.Walls.GoldenCropCount
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counting in the two star-coordinate planes
-/

@[expose] public section

open Metric Set MeasureTheory
open TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.PatchFrequency

/-- Weight-zero labels visible through a physical window and an internal crop. -/
def labels (W V : Set ℂ) (x : ℂ) : Set Label :=
  {a | weight a = 0 ∧ x + 2 * proj a ∈ W ∧ internal a ∈ V}

/-- Number of occupied sites in the internal disk, for a translated window chart. -/
noncomputable def count (W : Set ℂ) (x z : ℂ) (H : ℝ) : ℝ :=
  (labels W (closedBall z H) x).ncard

variable {W V : Set ℂ} {x z : ℂ} {H : ℝ}

theorem labels_finite (hW : Bornology.IsBounded W) (hV : Bornology.IsBounded V) :
    (labels W V x).Finite := by
  obtain ⟨B, hB⟩ := hW.exists_norm_le
  obtain ⟨D, hD⟩ := hV.exists_norm_le
  apply (finite_window 0 (B + ‖x‖) D).subset
  rintro a ⟨ha, hp, hi⟩
  refine ⟨ha, ?_, hD _ hi⟩
  have he := norm_sub_le (x + 2 * proj a) x
  rw [add_sub_cancel_left, norm_mul, Complex.norm_two] at he
  linarith [norm_nonneg (proj a), hB _ hp]

theorem volumeReal_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball z r) = r ^ 2 * Real.pi := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr]

theorem volumeReal_closedBall (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall z r) = r ^ 2 * Real.pi := by
  simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hr]

/-- A fixed volume per label fits in arbitrarily thin physical thickenings by
taking wider internal thickenings. -/
theorem labels_packing (hW : Bornology.IsBounded W) (hV : Bornology.IsBounded V)
    {δ : ℝ} (hδ : 0 < δ) :
    ((labels W V x).ncard : ℝ) * (Real.pi ^ 2 / 16) ≤
      volume.real (cthickening δ W) * volume.real (cthickening (1 / (4 * δ)) V) := by
  let β := 1 / (4 * δ)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hprod : 4 * δ * β = 1 := by dsimp [β]; field_simp
  let f (a : Label) := ball (x + 2 * proj a) δ ×ˢ ball (internal a) β
  let s := (labels_finite (x := x) hW hV).toFinset
  have hs {a : Label} : a ∈ s ↔ a ∈ labels W V x := (labels_finite hW hV).mem_toFinset
  have hdis : (↑s : Set Label).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    rintro ⟨p, q⟩ ⟨hap, haq⟩ ⟨hbp, hbq⟩
    have hp : proj (a - b) ≠ 0 := by
      rw [map_sub, sub_ne_zero]
      intro he
      exact hab (eq_of_weight_proj ((hs.mp ha).1.trans (hs.mp hb).1.symm) he)
    have hphys : ‖proj (a - b)‖ < δ := by
      have he := dist_triangle_left (x + 2 * proj a) (x + 2 * proj b) p
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, norm_mul,
        Complex.norm_two] at he
      linarith [mem_ball.mp hap, mem_ball.mp hbp]
    have hint : ‖internal (a - b)‖ < 2 * β := by
      have he := dist_triangle_left (internal a) (internal b) q
      rw [dist_eq_norm, ← internal_sub] at he
      linarith [mem_ball.mp haq, mem_ball.mp hbq]
    have he := TDCSG.Five.GoldenPair.norm_product hp
    have h := (mul_le_mul_of_nonneg_left hint.le (norm_nonneg (proj (a - b)))).trans_lt
      (mul_lt_mul_of_pos_right hphys (show 0 < 2 * β by positivity))
    linarith
  have hsub : (⋃ a ∈ s, f a) ⊆ cthickening δ W ×ˢ cthickening β V := by
    intro p hp
    obtain ⟨a, ha, hpa, hqa⟩ := mem_iUnion₂.mp hp
    exact ⟨thickening_subset_cthickening _ _ (ball_subset_thickening (hs.mp ha).2.1 δ hpa),
      thickening_subset_cthickening _ _ (ball_subset_thickening (hs.mp ha).2.2 β hqa)⟩
  let μ := (volume : Measure ℂ).prod (volume : Measure ℂ)
  have hμ : μ (cthickening δ W ×ˢ cthickening β V) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hW.cthickening.measure_lt_top.ne hV.cthickening.measure_lt_top.ne
  have he := measureReal_mono (μ := μ) hsub hμ
  have hf (a : Label) : μ (f a) ≠ ⊤ := by
    rw [show μ (f a) = volume (ball (x + 2 * proj a) δ) * volume (ball (internal a) β) from
      Measure.prod_prod ..]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdis (fun _ _ ↦ measurableSet_ball.prod measurableSet_ball)
    (fun a _ ↦ hf a), measureReal_prod_prod] at he
  have harea (a : Label) : μ.real (f a) = Real.pi ^ 2 / 16 := by
    dsimp [μ, f]
    rw [measureReal_prod_prod, volumeReal_ball _ hδ.le, volumeReal_ball _ hβ.le]
    have ht : δ * β = 1 / 4 := by linarith
    linear_combination (Real.pi ^ 2 * (δ * β + 1 / 4)) * ht
  simp_rw [harea, Finset.sum_const, nsmul_eq_mul] at he
  rw [Set.ncard_eq_toFinset_card _ (labels_finite hW hV)]
  exact he

end TDCSG.Walls.PatchFrequency
