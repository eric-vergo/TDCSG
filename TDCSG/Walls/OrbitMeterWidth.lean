/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.OrbitMeterBase
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Growth of fivefold widths and diameters

Width means the diameter of the image under a fixed real linear functional of
operator norm one. Width and diameter both grow by at least twice the radius
increment, for arbitrary infinite orbit seeds at the two radii.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Walls.OrbitMeter

local notation "R" => criticalRadius 5
local notation "O" => orbit 5 5

/-- Width measured by a real linear functional. -/
noncomputable def width (L : ℂ →L[ℝ] ℝ) (A : Set ℂ) : ℝ := diam (L '' A)

theorem width_closure (L : ℂ →L[ℝ] ℝ) (A : Set ℂ) : width L (closure A) = width L A := by
  unfold width
  calc
    diam (L '' closure A) = diam (closure (L '' closure A)) := (diam_closure _).symm
    _ = diam (L '' A) := by rw [closure_image_closure L.continuous, diam_closure]

theorem width_mono (L : ℂ →L[ℝ] ℝ) {A B : Set ℂ} (h : A ⊆ B)
    (hb : Bornology.IsBounded B) :
    width L A ≤ width L B :=
  diam_mono (image_mono h) (L.lipschitzWith.isBounded_image hb)

private theorem dist_apply_le {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) (x y : ℂ) :
    dist (L x) (L y) ≤ dist x y := by
  simpa only [dist_eq_norm, ← map_sub, hL, one_mul] using L.le_opNorm (x - y)

theorem width_le_diam {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) {A : Set ℂ}
    (hA : Bornology.IsBounded A) : width L A ≤ diam A := by
  apply diam_le_of_forall_dist_le diam_nonneg
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (dist_apply_le hL x y).trans (dist_le_diam_of_mem hA hx hy)

private theorem exists_norm_le_one_apply_eq_one {L : ℂ →L[ℝ] ℝ}
    (hL : ‖L‖ = 1) : ∃ v : ℂ, ‖v‖ ≤ 1 ∧ L v = 1 := by
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (f := fun v ↦ ‖L v‖) (by fun_prop)
  have hv' := mem_closedBall_zero_iff.mp hv
  have he : ‖L v‖ = 1 := by
    refine le_antisymm ((L.le_opNorm v).trans (by rwa [hL, one_mul])) (le_of_not_gt fun h ↦ ?_)
    obtain ⟨w, hw, hw'⟩ := L.exists_lt_apply_of_lt_opNorm (h.trans_eq hL.symm)
    exact hw'.not_ge (hmax (mem_closedBall_zero_iff.mpr hw.le))
  rcases le_total 0 (L v) with h | h
  · exact ⟨v, hv', by simpa [Real.norm_eq_abs, abs_of_nonneg h] using he⟩
  · exact ⟨-v, by simpa using hv', by simpa [Real.norm_eq_abs, abs_of_nonpos h] using he⟩

/-- A closed thickening increases every unit directional width by twice its radius. -/
theorem width_add_le_of_closedBall_subset {A B : Set ℂ} (hA : A.Nonempty)
    (hB : Bornology.IsBounded B) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ z ∈ A, closedBall z d ⊆ B) {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    width L A + 2 * d ≤ width L B := by
  obtain ⟨v, hv, hLv⟩ := exists_norm_le_one_apply_eq_one hL
  let w : ℂ := d • v
  have hw : ‖w‖ ≤ d := by
    simpa [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd] using
      mul_le_mul_of_nonneg_left hv hd
  have hLw : L w = d := by
    change L (d • v) = d
    rw [map_smul, hLv, smul_eq_mul, mul_one]
  have hpair (x y : ℂ) (hx : x ∈ A) (hy : y ∈ A) :
      L x - L y + 2 * d ≤ width L B := by
    have hx' : x + w ∈ B := h x hx (by simpa [mem_closedBall, dist_eq_norm] using hw)
    have hy' : y - w ∈ B := h y hy (by simpa [mem_closedBall, dist_eq_norm] using hw)
    have hdist := dist_le_diam_of_mem (L.lipschitzWith.isBounded_image hB)
      (mem_image_of_mem L hx') (mem_image_of_mem L hy')
    rw [Real.dist_eq, map_add, map_sub, hLw] at hdist
    have hle := (le_abs_self _).trans hdist
    change _ ≤ diam (L '' B)
    linarith
  rw [← le_sub_iff_add_le]
  refine diam_le_of_forall_dist_le_of_nonempty (hA.image L) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [hpair x y hx hy], by linarith [hpair y x hy hx]⟩

/-- A closed thickening increases diameter by twice its radius. -/
theorem diam_add_le_of_closedBall_subset {A B : Set ℂ} (hA : A.Nonempty)
    (hB : Bornology.IsBounded B) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ z ∈ A, closedBall z d ⊆ B) :
    diam A + 2 * d ≤ diam B := by
  rw [← le_sub_iff_add_le]
  apply diam_le_of_forall_dist_le_of_nonempty hA
  intro x hx y hy
  obtain ⟨L, hL, he⟩ := exists_dual_vector' ℝ (x - y)
  change L (x - y) = ‖x - y‖ at he
  have hdist : dist (L x) (L y) = dist x y := by
    rw [Real.dist_eq, ← map_sub, he, abs_of_nonneg (norm_nonneg _), dist_eq_norm]
  have hAB : A ⊆ B := fun z hz ↦ h z hz (mem_closedBall_self hd)
  have hw := (dist_le_diam_of_mem (L.lipschitzWith.isBounded_image (hB.subset hAB))
    (mem_image_of_mem L hx) (mem_image_of_mem L hy))
  rw [hdist] at hw
  change dist x y ≤ width L A at hw
  linarith [width_add_le_of_closedBall_subset hA hB hd h hL, width_le_diam hL hB]

theorem diam_orbit_add_le {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) (hrs : r < s) :
    diam (O r r x) + 2 * (s - r) ≤ diam (O s s y) := by
  rw [← diam_closure (O r r x), ← diam_closure (O s s y)]
  exact diam_add_le_of_closedBall_subset hx.nonempty.closure (isCompact_closure_orbit hy).isBounded
    (sub_nonneg.mpr hrs.le) fun _ hz ↦
      (closure_orbit_thickening hx hy hrs hz).trans (derivedSet_subset_closure _)

theorem width_orbit_add_le {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) (hrs : r < s) {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    width L (O r r x) + 2 * (s - r) ≤ width L (O s s y) := by
  rw [← width_closure L (O r r x), ← width_closure L (O s s y)]
  exact width_add_le_of_closedBall_subset hx.nonempty.closure
    (isCompact_closure_orbit hy).isBounded (sub_nonneg.mpr hrs.le) (fun _ hz ↦
      (closure_orbit_thickening hx hy hrs hz).trans (derivedSet_subset_closure _)) hL

theorem diam_closedSublevel_add_le {r s : ℝ} (hr : R ≤ r) (hrs : r < s) :
    diam (closedSublevel r) + 2 * (s - r) ≤ diam (closedSublevel s) :=
  diam_add_le_of_closedBall_subset ⟨0, zero_mem_closedSublevel hr⟩ (isBounded_closedSublevel s)
    (sub_nonneg.mpr hrs.le) fun _ hz ↦ (closedBall_subset_strictSublevelClosure hrs hz).trans
      (strictSublevelClosure_subset_closedSublevel s)

theorem width_closedSublevel_add_le {r s : ℝ} (hr : R ≤ r) (hrs : r < s)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    width L (closedSublevel r) + 2 * (s - r) ≤ width L (closedSublevel s) :=
  width_add_le_of_closedBall_subset ⟨0, zero_mem_closedSublevel hr⟩ (isBounded_closedSublevel s)
    (sub_nonneg.mpr hrs.le) (fun _ hz ↦ (closedBall_subset_strictSublevelClosure hrs hz).trans
      (strictSublevelClosure_subset_closedSublevel s)) hL

theorem diam_strictSublevelClosure_add_le {r s : ℝ} (hr : R < r) (hrs : r < s) :
    diam (strictSublevelClosure r) + 2 * (s - r) ≤ diam (strictSublevelClosure s) :=
  diam_add_le_of_closedBall_subset ⟨0, zero_mem_strictSublevelClosure hr⟩
    (isBounded_strictSublevelClosure s) (sub_nonneg.mpr hrs.le)
    fun _ hz ↦ strictSublevelClosure_thickening hrs hz

theorem width_strictSublevelClosure_add_le {r s : ℝ} (hr : R < r) (hrs : r < s)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    width L (strictSublevelClosure r) + 2 * (s - r) ≤ width L (strictSublevelClosure s) :=
  width_add_le_of_closedBall_subset ⟨0, zero_mem_strictSublevelClosure hr⟩
    (isBounded_strictSublevelClosure s) (sub_nonneg.mpr hrs.le)
    (fun _ hz ↦ strictSublevelClosure_thickening hrs hz) hL

end TDCSG.Walls.OrbitMeter
