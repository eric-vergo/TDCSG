/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ChartMarginNoise
public import TDCSG.Walls.StarModelControls

/-!
# Simultaneous ambiguity of five finite charts

At radius four the arithmetic gap between squared lengths bounds the
possible entrance of a new label. Both seed and radius may move on the
inverse-square scale while all five registered observations stay fixed.
-/

public section

open Metric Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel TDCSG.Walls.StarMeter

namespace TDCSG.Walls.ChartMargin

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {N δ : ℝ} {a : Label}

private theorem length_gap (hN : 1 ≤ N) (hδ : δ * N ^ 2 = 1 / 1000)
    (hδ₀ : 0 < δ) (ha : ‖internal a‖ ≤ 5 * N) (hp : ‖proj a‖ ≤ 4 + 3 * δ) :
    ‖proj a‖ ≤ 4 := by
  by_contra! h
  let b := (4 : ℕ) • basis 0
  have hb : ‖proj b‖ = 4 := by
    rw [map_nsmul, nsmul_eq_mul, proj_basis, dir_zero]
    norm_num
  have hi : ‖internal b‖ = 4 := by
    rw [internal_nsmul, internal_basis, dir_zero]
    norm_num
  have hgap := one_gap a b (by rw [hb]; exact h.ne')
  rw [hb, hi] at hgap
  have hN' : 1 ≤ N ^ 2 := by nlinarith
  have hsmall : δ ≤ 1 / 1000 := by nlinarith
  have h₁ : |‖proj a‖ ^ 2 - 4 ^ 2| ≤ 27 * δ := by
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg (proj a)),
        mul_le_mul_of_nonneg_right hp hδ₀.le]
  have h₂ : |‖internal a‖ ^ 2 - 4 ^ 2| ≤ 25 * N ^ 2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg ‖internal a‖]
    · nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2]
  have hle := hgap.trans (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
  linarith

private theorem endpoint_gap (hN : 1 ≤ N) (hδ : δ * N ^ 2 = 1 / 1000)
    (hδ₀ : 0 < δ) (ha : ‖internal a‖ ≤ N) (i : Fin 5)
    (ht : T (endpoint 0 i a) ≤ 4 + 3 * δ) : T (endpoint 0 i a) ≤ 4 := by
  let b := basis i + (2 : ℕ) • a
  let c := (2 : ℕ) • basis 0
  have hb : ‖internal b‖ ≤ 1 + 2 * N := by
    rw [internal_add, internal_nsmul, internal_basis]
    apply (norm_add_le ..).trans
    rw [norm_pow, norm_dir, norm_mul, Complex.norm_natCast]
    norm_num
    linarith
  have hc : ‖internal c‖ = 2 := by
    rw [internal_nsmul, internal_basis, dir_zero]
    norm_num
  have hp : proj b = endpoint 0 i a + 1 := by
    rw [map_add, proj_basis, map_nsmul, nsmul_eq_mul, endpoint]
    norm_num
    ring
  have hq : proj (b - c) = endpoint 0 i a - 1 := by
    rw [map_sub, hp, map_nsmul, proj_basis, dir_zero, nsmul_eq_mul]
    norm_num
    ring
  have hs : necklaceRadius 5 ≤ 4 := by
    rw [necklaceRadius_five]
    have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.sqrt_nonneg 5]⟩
    linarith
  change endpoint 0 i a ∈ closedSublevel 4
  rw [(closedSublevel_eq_closedUnion_iff critical_lt_four.le).mpr hs]
  rcases closedSublevel_subset_closedUnion _ ht with hl | hr
  · left
    rw [leftDisk, mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add, ← hp] at hl ⊢
    exact length_gap hN hδ hδ₀ (by linarith) hl
  · right
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter, ← hq] at hr ⊢
    apply length_gap hN hδ hδ₀ _ hr
    rw [internal_sub]
    exact (norm_sub_le ..).trans (by linarith)

/-- An entire ball of seeds and interval of radii produce the same five
crops as the origin at four. Both uncertainties have inverse-square size. -/
theorem five_crops (hN : 1 ≤ N) :
    let δ := 1 / (1000 * N ^ 2)
    ∀ x : ℂ, ‖x‖ ≤ δ → ∀ r ∈ Icc (4 + δ) (4 + 2 * δ),
      T x ≤ r ∧ ∀ i : Fin 5, sample x i r ∩ closedBall 0 N = sample 0 i 4 ∩ closedBall 0 N := by
  let δ := 1 / (1000 * N ^ 2)
  dsimp only
  have hn := zero_lt_one.trans_le hN
  have hδ : δ * N ^ 2 = 1 / 1000 := by unfold δ; field_simp
  have hδ₀ : 0 < δ := by unfold δ; positivity
  intro x hx r hr
  change ‖x‖ ≤ δ at hx
  change r ∈ Icc (4 + δ) (4 + 2 * δ) at hr
  have h₀ : T 0 ≤ 4 := zero_mem_closedSublevel critical_lt_four.le
  have hr' : R < r := critical_lt_four.trans_le (by linarith [hr.1])
  have hdist (y z : ℂ) (h : dist y z = ‖x‖) : |T y - T z| ≤ δ := by
    have ht := (lipschitzWith_seedThreshold five_radii).dist_le_mul y z
    rw [NNReal.coe_one, one_mul, Real.dist_eq, h] at ht
    exact ht.trans hx
  have hxr : T x ≤ r := by linarith [(abs_sub_le_iff.mp (hdist x 0 (dist_zero_right _))).1, hr.1]
  refine ⟨hxr, fun i ↦ ?_⟩
  have he (a : Label) := abs_sub_le_iff.mp (hdist (endpoint x i a) (endpoint 0 i a) (by
    rw [dist_eq_norm, show endpoint x i a - endpoint 0 i a = dir i * x by unfold endpoint; ring,
      norm_mul, norm_dir, one_mul]))
  apply Subset.antisymm
  · rintro _ ⟨⟨a, ha, rfl, hm⟩, hz⟩
    refine ⟨(internal_mem_sample_iff critical_lt_four h₀ i ha).mpr ?_, hz⟩
    have ht := (endpoint_mem_orbit_iff hr' hxr i ha).mp hm
    exact endpoint_gap hN hδ hδ₀ (by simpa using hz) i (by linarith [(he a).2, hr.2])
  · rintro _ ⟨⟨a, ha, rfl, hm⟩, hz⟩
    refine ⟨(internal_mem_sample_iff hr' hxr i ha).mpr ?_, hz⟩
    have ht := (endpoint_mem_orbit_iff critical_lt_four h₀ i ha).mp hm
    linarith [(he a).1, hr.1]

end TDCSG.Walls.ChartMargin
