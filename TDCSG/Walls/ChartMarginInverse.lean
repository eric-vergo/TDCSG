/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ChartMarginUniform
public import TDCSG.Walls.OrbitRow
public import TDCSG.Walls.StarMeterCrop

/-!
# Registered observations in an arbitrary internal ball

One-sided inclusion of the larger window in the smaller one on a crop
controls both the radius and the physical offset. For shifted charts it
also identifies the internal translation label exactly.
-/

public section

open Metric Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.StarMeter

namespace TDCSG.Walls.ChartMargin

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

private theorem translated_error (p q x : ℂ) :
    |T (p - x) - T (q - x)| ≤ ‖p - q‖ := by
  have h := (lipschitzWith_seedThreshold five_radii).dist_le_mul (p - x) (q - x)
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at h

/-- A strict separating label in every sufficiently large internal ball
whenever the joint parameter error exceeds the reciprocal bound. -/
theorem exists_label (a b : ℝ) (ha : R < a) :
    ∃ C ≥ (1 : ℝ), ∀ N : ℝ, C ≤ N → ∀ r s : ℝ, s ∈ Icc a b → r ∈ Icc s b →
      ∀ x y u : ℂ, C / N < r - s + dist x y →
        ∃ l : Label, weight l = 0 ∧ internal l ∈ closedBall u N ∧
          T (2 * proj l - x) < r ∧ s < T (2 * proj l - y) := by
  obtain ⟨κ, hκ, hm⟩ := exists_margin a b ha
  obtain ⟨A, hA, hround⟩ := rounding
  let C := max 1 (A / κ + 1)
  have hC : 1 ≤ C := le_max_left ..
  have hA' : A / κ < C := (lt_add_one _).trans_le (le_max_right ..)
  refine ⟨C, hC, fun N hN r s hs hr x y u hsep ↦ ?_⟩
  have hN' := zero_lt_one.trans_le (hC.trans hN)
  have hne : (r, x) ≠ (s, y) := by
    rintro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp only [sub_self, dist_self, add_zero] at hsep
    exact (div_pos (zero_lt_one.trans_le hC) hN').not_ge hsep.le
  obtain ⟨p, hp, hp'⟩ := hm r s hs hr x y hne
  have herr : A / N < κ * min 1 (r - s + dist x y) := by
    rw [mul_comm, ← div_lt_iff₀ hκ, div_right_comm]
    exact lt_min ((div_lt_one hN').mpr (hA'.trans_le hN))
      ((div_lt_div_of_pos_right hA' hN').trans hsep)
  obtain ⟨l, hl, h₁, h₂⟩ := hround N (hC.trans hN) p u
  have hd (z : ℂ) := abs_sub_le_iff.mp ((translated_error p (2 * proj l) z).trans h₁)
  refine ⟨l, hl, by rwa [mem_closedBall, dist_comm, dist_eq_norm], ?_, ?_⟩
  · linarith [(hd x).2]
  · linarith [(hd y).1]

/-- Uniform joint radius and offset bound from registered row inclusion. -/
theorem row_bound (a b : ℝ) (ha : R < a) :
    ∃ C ≥ (1 : ℝ), ∀ N : ℝ, C ≤ N → ∀ r s : ℝ, s ∈ Icc a b → r ∈ Icc s b →
      ∀ x y u : ℂ, row r x ∩ closedBall u N ⊆ row s y → r - s + dist x y ≤ C / N := by
  obtain ⟨C, hC, h⟩ := exists_label a b ha
  refine ⟨C, hC, fun N hN r s hs hr x y u hsub ↦ le_of_not_gt fun hgt ↦ ?_⟩
  obtain ⟨l, hl, hu, hx, hy⟩ := h N hN r s hs hr x y u hgt
  exact hy.not_ge ((internal_mem_row_iff hl).mp
    (hsub ⟨(internal_mem_row_iff hl).mpr hx.le, hu⟩))

/-- Every offset gives at least one occupied site on each sufficiently
large crop, uniformly above the cutoff. -/
theorem occupied (a : ℝ) (ha : R < a) :
    ∃ C ≥ (1 : ℝ), ∀ N : ℝ, C ≤ N → ∀ r ≥ a, ∀ x u : ℂ,
      (row r x ∩ closedBall u N).Nonempty := by
  obtain ⟨A, hA, hround⟩ := rounding
  refine ⟨max 1 (A / (a - R)), le_max_left .., fun N hN r hr x u ↦ ?_⟩
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.mp hN
  obtain ⟨l, hl, hx, hu⟩ := hround N hN₁ x u
  have he := (div_le_iff₀ (zero_lt_one.trans_le hN₁)).mpr
    (show A ≤ (a - R) * N by rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr ha)).mp hN₂)
  have hd := (abs_sub_le_iff.mp ((translated_error x (2 * proj l) x).trans hx)).2
  rw [sub_self] at hd
  have h₀ : T 0 ≤ R := zero_mem_closedSublevel le_rfl
  have ht : T (2 * proj l - x) ≤ r := by linarith
  exact ⟨_, ⟨l, hl, rfl, ht⟩, by rwa [mem_closedBall, dist_comm, dist_eq_norm]⟩

/-- The proposed shift has an exact label. Its endpoint approximates the
target, jointly with the radius, with error bounded by `C / N`. -/
theorem chart_bound (a b : ℝ) (ha : R < a) :
    ∃ C ≥ (1 : ℝ), ∀ N : ℝ, C ≤ N → ∀ r s : ℝ, s ∈ Icc a b → r ∈ Icc s b →
      ∀ x y : ℂ, T x ≤ r → T y ≤ s → ∀ (i : Fin 5) (u z : ℂ),
      sample x i r ∩ closedBall z N ⊆ (fun t ↦ t + u) '' sample y 0 s →
      ∃ l : Label, weight l = 0 ∧ internal l = u ∧ r - s + dist (endpoint x i l) y ≤ C / N := by
  obtain ⟨B, hB, ho⟩ := occupied a ha
  obtain ⟨C, hC, hb⟩ := row_bound a b ha
  refine ⟨max B C, hB.trans (le_max_left ..), fun N hN r s hs hr x y hx hy i u z hsub ↦ ?_⟩
  obtain ⟨hNB, hNC⟩ := max_le_iff.mp hN
  rw [sample_eq_row (ha.trans_le (hs.1.trans hr.1)) hx,
    sample_eq_row (ha.trans_le hs.1) hy] at hsub
  obtain ⟨w, ⟨d, hd, rfl, hdT⟩, hw⟩ := ho N hNB r (hs.1.trans hr.1) (-endpoint x i 0) z
  obtain ⟨_, ⟨e, he, rfl, -⟩, hu⟩ := hsub ⟨⟨d, hd, rfl, hdT⟩, hw⟩
  let l := d - e
  have hl : weight l = 0 := by rw [map_sub, hd, he, sub_zero]
  have hu' : internal l = u := by rw [internal_sub, ← hu, add_sub_cancel_left]
  refine ⟨l, hl, hu', ?_⟩
  rw [← hu', translate_row _ _ hl] at hsub
  have hdist : dist (-endpoint x i 0) (-endpoint y 0 0 + 2 * proj l) =
      dist (endpoint x i l) y := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg (-endpoint x i 0 - _)]
    congr 1
    simp only [endpoint, dir_zero, map_zero]
    ring
  rw [← hdist]
  exact (hb N hNC r s hs hr _ _ z hsub).trans
    (div_le_div_of_nonneg_right (le_max_right ..) (zero_le_one.trans (hB.trans hNB)))

/-- With the shift fixed, one-sided inclusion on arbitrarily large balls
with unrelated centres determines both radii and the exact endpoint. -/
theorem alignment_iff {r s : ℝ} {x y : ℂ} (hs : R < s) (hr : s ≤ r)
    (hx : T x ≤ r) (hy : T y ≤ s) (i : Fin 5) (u : ℂ) :
    (∀ M : ℝ, ∃ N ≥ M, ∃ z : ℂ, sample x i r ∩ closedBall z N ⊆
      (fun t ↦ t + u) '' sample y 0 s) ↔
      r = s ∧ ∃ l : Label, weight l = 0 ∧ endpoint x i l = y ∧ internal l = u := by
  constructor
  · intro h
    obtain ⟨C, hC, hb⟩ := chart_bound s r hs
    have ht (N : ℝ) (hN : C ≤ N) := hb N hN r s ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ x y hx hy i u
    obtain ⟨N, hN, z, hz⟩ := h C
    obtain ⟨l, hl, hu, -⟩ := ht N hN z hz
    suffices hle : r - s + dist (endpoint x i l) y ≤ 0 by
      refine ⟨le_antisymm (by linarith [dist_nonneg (x := endpoint x i l) (y := y)]) hr,
        l, hl, dist_le_zero.mp (by linarith), hu⟩
    by_contra! hp
    obtain ⟨L, hL, v, hv⟩ := h (max C (C / (r - s + dist (endpoint x i l) y) + 1))
    obtain ⟨hLC, hL'⟩ := max_le_iff.mp hL
    obtain ⟨k, hk, hv', hbound⟩ := ht L hLC v hv
    have he := eq_of_weight_internal (hk.trans hl.symm) (hv'.trans hu.symm)
    subst k
    have hL₀ := zero_lt_one.trans_le (hC.trans hLC)
    have hlt := (div_lt_iff₀ hp).mp ((lt_add_one _).trans_le hL')
    rw [mul_comm] at hlt
    exact hlt.not_ge ((le_div_iff₀ hL₀).mp hbound)
  · rintro ⟨rfl, l, hl, he, rfl⟩ M
    refine ⟨M, le_rfl, 0, ?_⟩
    rw [sample_recenter hs hx i hl, he, sample_eq_row hs hy]
    simp

end TDCSG.Walls.ChartMargin
