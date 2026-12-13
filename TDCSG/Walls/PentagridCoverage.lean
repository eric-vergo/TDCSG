/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridPotential
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# Coverage by dual cells at pentagrid crossings

Subtract a linear function from the grid potential, and take a minimizer
of largest norm on a sufficiently large closed disk. This forces the point
to lie at a grid crossing whose dual cell contains the prescribed slope.
-/

@[expose] public section

open Complex Filter Topology Metric
open scoped ComplexConjugate

namespace TDCSG.Five.Label

private noncomputable def tilted (u y x : ℂ) : ℝ :=
  gridPotential u x - (x * conj y).re

private theorem eventually_tilted (u y x v : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ a : Label, GridClosed u x a ∧
      tilted u y (x + t • v) - tilted u y x = t * (v * conj (proj a - y)).re := by
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show ContinuousAt (fun t : ℝ ↦ x + t • v) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (eventually_gridPotential_sub u x)] with t h
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a, ha, ?_⟩
  rw [add_sub_cancel_left, smul_mul_assoc, smul_re, smul_eq_mul] at he
  unfold tilted
  rw [add_mul, add_re, smul_mul_assoc, smul_re, smul_eq_mul, map_sub, mul_sub, sub_re]
  linarith

private theorem inward {u y x : ℂ} (hx : ‖x‖ = 5 + ‖y‖) {a : Label} (ha : GridClosed u x a) :
    ((-x) * conj (proj a - y)).re < 0 := by
  have hh : ‖5 / 2 * x - (proj a - y)‖ ≤ 5 + ‖y‖ := by
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_sub_rev]; exact ha.norm_proj_sub_le)
      le_rfl)
  have he : (x * conj (5 / 2 * x - (proj a - y))).re ≤ ‖x‖ * (5 + ‖y‖) :=
    (re_le_norm (x * conj (5 / 2 * x - (proj a - y)))).trans (by
      rw [norm_mul, norm_conj]
      exact mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [map_sub, map_mul, map_div₀, map_ofNat, map_ofNat, mul_sub, mul_left_comm,
    mul_conj, sub_re, div_mul_eq_mul_div] at he
  rw [div_ofNat_re, show (5 : ℂ) * ↑(normSq x) = ((5 * normSq x : ℝ) : ℂ) by push_cast; rfl,
    ofReal_re, ← Complex.sq_norm, ← hx] at he
  rw [neg_mul, neg_re]
  have hp : 0 < ‖x‖ := by rw [hx]; positivity
  nlinarith [sq_pos_of_pos hp]

private theorem min_interior {u y x : ℂ} (hx : x ∈ closedBall (0 : ℂ) (5 + ‖y‖))
    (hm : IsMinOn (tilted u y) (closedBall 0 (5 + ‖y‖)) x) : ‖x‖ < 5 + ‖y‖ := by
  rw [mem_closedBall, dist_zero_right] at hx
  refine hx.lt_of_ne fun he ↦ ?_
  obtain ⟨t, ⟨a, ha, h⟩, ht, ht'⟩ := ((eventually_tilted u y x (-x)).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
  have hz : x + t • (-x) ∈ closedBall (0 : ℂ) (5 + ‖y‖) := by
    rw [mem_closedBall, dist_zero_right, smul_neg, ← sub_eq_add_neg,
      show x - t • x = (1 - t) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht')]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hx
  exact (sub_nonneg.mpr (hm hz)).not_gt (h.trans_lt (mul_neg_of_pos_of_neg ht (inward he ha)))

private theorem dualCell_closed (u x : ℂ) : IsClosed (dualCell u x) := by
  have hf : {z | ∃ a : Label, GridClosed u x a ∧ proj a = z}.Finite :=
    (gridClosed_finite u x).image proj
  exact (hf.isCompact_convexHull (𝕜 := ℝ)).isClosed

private theorem dualCell_of_min {u y x : ℂ} (hm : ∀ᶠ z in 𝓝 x, tilted u y x ≤ tilted u y z) :
    y ∈ dualCell u x := by
  by_contra hy
  obtain ⟨f, r, hf, hr⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (dualCell_closed u x) hy
  let v : ℂ := (f 1 : ℂ) + (f I : ℂ) * I
  have hv (w : ℂ) : (v * conj w).re = f w := by
    have he := congrArg f (re_add_im w)
    rw [map_add, show (w.re : ℂ) = w.re • (1 : ℂ) by rw [real_smul, mul_one],
      ← real_smul, map_smul, map_smul] at he
    simp only [smul_eq_mul] at he
    simp [v]
    linarith
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show ContinuousAt (fun t : ℝ ↦ x + t • v) 0 by fun_prop).tendsto
  obtain ⟨t, ⟨a, ha, h⟩, hmin, ht'⟩ := ((eventually_tilted u y x v).and
    ((ht.eventually hm).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
  have hh : f (proj a) < r := hf _ (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)
  rw [hv, map_sub] at h
  exact (sub_nonneg.mpr hmin).not_gt
    (h.trans_lt (mul_neg_of_pos_of_neg ht' (sub_neg.mpr (hh.trans hr))))

private theorem grid_integer {u x : ℂ} {a b : Label} (ha : GridClosed u x a)
    (hb : GridClosed u x b) {i : Fin 5} (h : a i < b i) :
    ∃ m : ℤ, gridHeight u x i = m := by
  have hs : (a i : ℝ) + 1 ≤ b i := by exact_mod_cast (show a i + 1 ≤ b i by omega)
  exact ⟨a i, le_antisymm (ha i).2 (by linarith [(hb i).1])⟩

private theorem common_direction {u x : ℂ} (hx : ¬GridCrossing u x) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ a b : Label, GridClosed u x a → GridClosed u x b →
      (v * conj (proj a)).re = (v * conj (proj b)).re := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, ∀ j, (∃ m : ℤ, gridHeight u x j = m) → j = i := by
    by_cases h : ∃ j, ∃ m : ℤ, gridHeight u x j = m
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj ↦ by_contra fun hn ↦ hx ⟨j, i, hn, hj, hi⟩⟩
    · exact ⟨0, fun j hj ↦ (h ⟨j, hj⟩).elim⟩
  refine ⟨I * dir i, mul_ne_zero I_ne_zero (dir_ne_zero _), ?_⟩
  intro a b ha hb
  have hproj : proj a - proj b = ((a i : ℂ) - b i) * dir i := by
    rw [proj_apply, proj_apply, ← Finset.sum_sub_distrib, Finset.sum_eq_single i, sub_mul]
    · intro j _ hne
      have he : a j = b j := by
        rcases lt_trichotomy (a j) (b j) with h | h | h
        · exact (hne (hi _ (grid_integer ha hb h))).elim
        · exact h
        · exact (hne (hi _ (grid_integer hb ha h))).elim
      rw [he, sub_self]
    · simp
  rw [← sub_eq_zero, ← sub_re, ← mul_sub, ← map_sub, hproj, map_mul, map_sub,
    map_intCast, map_intCast, mul_mul_mul_comm, mul_conj', norm_dir]
  simp

private theorem crossing_of_extreme {u y x : ℂ}
    (hm : ∀ᶠ z in 𝓝 x, tilted u y x ≤ tilted u y z ∧
      (tilted u y z = tilted u y x → ‖z‖ ≤ ‖x‖)) : GridCrossing u x := by
  by_contra hx
  obtain ⟨v, hv, hdir⟩ := common_direction hx
  have ht (w : ℂ) : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show ContinuousAt (fun t : ℝ ↦ x + t • w) 0 by fun_prop).tendsto
  obtain ⟨t, ⟨a, ha, he⟩, ⟨b, hb, hf⟩, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, ht'⟩ :=
    ((eventually_tilted u y x v).and ((eventually_tilted u y x (-v)).and
      (((ht v).eventually hm).and (((ht (-v)).eventually hm).and
        (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))))).exists
  rw [map_sub, mul_sub, sub_re, hdir a b ha hb] at he
  rw [neg_mul, neg_re, map_sub, mul_sub, sub_re] at hf
  have hl := h₂ (by linarith)
  have hr := h₄ (by linarith)
  rw [smul_neg, ← sub_eq_add_neg] at hr
  have hl' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl
  have hr' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hr
  rw [Complex.sq_norm, Complex.sq_norm, normSq_add] at hl'
  rw [Complex.sq_norm, Complex.sq_norm, normSq_sub] at hr'
  have hpos := normSq_pos.mpr (smul_ne_zero ht'.ne' hv)
  linarith

/-- The dual cells at crossings cover the plane, including for singular grids. -/
theorem exists_gridCrossing_dualCell (u y : ℂ) :
    ∃ x, GridCrossing u x ∧ y ∈ dualCell u x := by
  let S := closedBall (0 : ℂ) (5 + ‖y‖)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hc : Continuous (tilted u y) := (continuous_gridPotential u).sub (by fun_prop)
  obtain ⟨p, hp, hm⟩ := hs.exists_isMinOn ⟨0, mem_closedBall_self (by positivity)⟩ hc.continuousOn
  have hK := hs.inter_right (isClosed_eq hc (continuous_const (y := tilted u y p)))
  obtain ⟨x, ⟨hx, hxp⟩, hmax⟩ := hK.exists_isMaxOn ⟨p, hp, rfl⟩ continuous_norm.continuousOn
  change tilted u y x = tilted u y p at hxp
  have hmin : IsMinOn (tilted u y) S x := fun z hz ↦ hxp.trans_le (hm hz)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ S :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_zero_right]; exact min_interior hx hmin)
  refine ⟨x, crossing_of_extreme (y := y) ?_,
    dualCell_of_min (y := y) (hnear.mono fun z hz ↦ hmin hz)⟩
  filter_upwards [hnear] with z hz
  exact ⟨hmin hz, fun he ↦ hmax ⟨hz, he.trans hxp⟩⟩

end TDCSG.Five.Label

end
