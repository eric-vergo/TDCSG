/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ChartMarginInverse

/-!
# Pointwise errors in a registered chart

No correspondence of sites is prescribed. Below the norm gap, all
admissible pairs between two rows have exactly the same displacement.
-/

public section

open Metric Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.StarMeter

namespace TDCSG.Walls.ChartMargin

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r s ε : ℝ} {x y p q u : ℂ} {l k : Label}

private theorem product_gap (hl : weight l = 0) (hne : proj l ≠ 0) :
    Real.sqrt 5 ≤ ‖proj l‖ * ‖internal l‖ := by
  have hn : ‖proj l‖ ≠ ‖proj 0‖ := by simpa using hne
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  have h := zero_weight_gap l 0 hl (map_zero _) hn
  rw [map_zero, h₀, norm_zero, zero_pow (by decide), sub_zero, sub_zero,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), ← mul_pow] at h
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h⟩

private theorem pair_label (hp : p ∈ row r x) (hq : q ∈ row s y) (he : dist p (q + u) ≤ ε) :
    ∃ l : Label, weight l = 0 ∧ internal l = p - q ∧ dist (internal l) u ≤ ε ∧
      ‖2 * proj l - (x - y)‖ ≤ r + s + 2 := by
  obtain ⟨a, ha, rfl, ht⟩ := hp
  obtain ⟨b, hb, rfl, ht'⟩ := hq
  refine ⟨a - b, by rw [map_sub, ha, hb, sub_zero], internal_sub .., ?_, ?_⟩
  · rw [internal_sub, dist_eq_norm]
    rwa [dist_eq_norm, sub_add_eq_sub_sub] at he
  · rw [map_sub, mul_sub, sub_sub_sub_comm]
    exact (norm_sub_le ..).trans (by linarith [norm_le_add_one ht, norm_le_add_one ht'])

private theorem unique_label (hε : 2 * (r + s + 2) * ε < Real.sqrt 5)
    (hl : weight l = 0) (hk : weight k = 0)
    (hl₁ : dist (internal l) u ≤ ε) (hk₁ : dist (internal k) u ≤ ε)
    (hl₂ : ‖2 * proj l - x‖ ≤ r + s + 2) (hk₂ : ‖2 * proj k - x‖ ≤ r + s + 2) :
    l = k := by
  apply eq_of_weight_proj (hl.trans hk.symm)
  by_contra hn
  have hgap := product_gap (l := l - k) (by rw [map_sub, hl, hk, sub_zero])
    (by rw [map_sub]; exact sub_ne_zero.mpr hn)
  have hp : ‖proj (l - k)‖ ≤ r + s + 2 := by
    have h := norm_sub_le (2 * proj l - x) (2 * proj k - x)
    rw [sub_sub_sub_cancel_right, ← mul_sub, ← map_sub, norm_mul, Complex.norm_two] at h
    linarith
  have hi : ‖internal (l - k)‖ ≤ 2 * ε := by
    rw [internal_sub, ← dist_eq_norm, two_mul]
    exact (dist_triangle_right _ _ u).trans (add_le_add hl₁ hk₁)
  have hb := mul_le_mul hp hi (norm_nonneg _) ((norm_nonneg _).trans hp)
  exact hε.not_ge (by linarith)

/-- Even for an arbitrary nonempty subset of a row, independent pointwise
matches force one unique exact translation near the proposed shift. -/
theorem unique_shift (hε : 2 * (r + s + 2) * ε < Real.sqrt 5) {A : Set ℂ}
    (hA : A ⊆ row r x) (hn : A.Nonempty)
    (h : ∀ p ∈ A, ∃ q ∈ row s y, dist p (q + u) ≤ ε) :
    ∃! l : Label, weight l = 0 ∧ dist (internal l) u ≤ ε ∧
      A ⊆ (fun t ↦ t + internal l) '' row s y := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨q, hq, he⟩ := h p hp
  obtain ⟨l, hl, -, hl₁, hl₂⟩ := pair_label (hA hp) hq he
  have same (w z : ℂ) (hw : w ∈ A) (hz : z ∈ row s y) (he : dist w (z + u) ≤ ε) :
      internal l = w - z := by
    obtain ⟨k, hk, hk', hk₁, hk₂⟩ := pair_label (hA hw) hz he
    rwa [unique_label hε hl hk hl₁ hk₁ hl₂ hk₂]
  refine ⟨l, ⟨hl, hl₁, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨z, hz, he'⟩ := h w hw
    exact ⟨z, hz, by simp only [same w z hw hz he', add_sub_cancel]⟩
  · rintro k ⟨hk, hk', hsub⟩
    obtain ⟨z, hz, he'⟩ := hsub hp
    change z + internal k = p at he'
    have hd : dist p (z + u) ≤ ε := by rw [← he', dist_add_left]; exact hk'
    apply eq_of_weight_internal (hk.trans hl.symm)
    rw [same p z hp hz hd, ← he', add_sub_cancel_left]

/-- Noise below the product gap changes the registration by at most `ε`.
The bound on radius and physical endpoint is unchanged. -/
theorem noisy_chart_bound (a b : ℝ) (ha : R < a) :
    ∃ C ≥ (1 : ℝ), ∀ N : ℝ, C ≤ N → ∀ r s : ℝ, s ∈ Icc a b → r ∈ Icc s b →
      ∀ x y : ℂ, T x ≤ r → T y ≤ s → ∀ (i : Fin 5) (u z : ℂ) (ε : ℝ),
      2 * (r + s + 2) * ε < Real.sqrt 5 →
      (∀ p ∈ sample x i r ∩ closedBall z N, ∃ q ∈ sample y 0 s, dist p (q + u) ≤ ε) →
      ∃ l : Label, weight l = 0 ∧ dist (internal l) u ≤ ε ∧
        sample x i r ∩ closedBall z N ⊆ (fun t ↦ t + internal l) '' sample y 0 s ∧
        r - s + dist (endpoint x i l) y ≤ C / N := by
  obtain ⟨B, hB, ho⟩ := occupied a ha
  obtain ⟨C, hC, hb⟩ := chart_bound a b ha
  refine ⟨max B C, hB.trans (le_max_left ..), fun N hN r s hs hr x y hx hy i u z ε hε h ↦ ?_⟩
  obtain ⟨hNB, hNC⟩ := max_le_iff.mp hN
  have hx' := sample_eq_row (ha.trans_le (hs.1.trans hr.1)) hx i
  have hy' := sample_eq_row (ha.trans_le hs.1) hy 0
  rw [hx', hy'] at h
  obtain ⟨l, ⟨hl, hd, hsub⟩, -⟩ := unique_shift hε inter_subset_left
    (ho N hNB r (hs.1.trans hr.1) (-endpoint x i 0) z) h
  rw [← hx', ← hy'] at hsub
  obtain ⟨k, hk, he, hbound⟩ := hb N hNC r s hs hr x y hx hy i (internal l) z hsub
  rw [eq_of_weight_internal (hk.trans hl.symm) he] at hbound
  exact ⟨l, hl, hd, hsub, hbound.trans (div_le_div_of_nonneg_right
    (le_max_right ..) (zero_le_one.trans (hB.trans hNB)))⟩

end TDCSG.Walls.ChartMargin
