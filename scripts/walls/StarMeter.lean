/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.StarMeter
import TDCSG.Walls.StarModelControls
import TDCSG.Walls.StarTriangle

open Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarMeter TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter

namespace TDCSG.StarMeterReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r s N d l : ℝ} {x y : ℂ} {i j : Fin 5}

-- The error allowance isolates the actual squared distances, even across charts.
theorem distinct_gap (hx : T x ≤ r) (hy : T y ≤ s)
    (hd : d ∈ lengths (sample x i r)) (hl : l ∈ lengths (sample y j s)) (hne : d ≠ l) :
    5 ≤ (1 + max r s) ^ 2 * |d - l| := by
  obtain ⟨a, ha, rfl, p, hp, hq⟩ := placement hx hd
  obtain ⟨b, hb, rfl, u, hu, hv⟩ := placement hy hl
  obtain ⟨c, hc, hc', hc''⟩ := exchange a
  obtain ⟨e, he, he', he''⟩ := exchange b
  have hg := zero_weight_gap c e (hc.trans ha) (he.trans hb) (by
    rw [hc', he']; exact fun h ↦ hne (congrArg (· ^ 2) h))
  rw [hc', he', hc'', he'', Complex.norm_conj, Complex.norm_conj, mul_comm] at hg
  have h₁ : ‖proj a‖ ≤ 1 + max r s := (chord_bound hp hq).trans (by gcongr; exact le_max_left ..)
  have h₂ : ‖proj b‖ ≤ 1 + max r s := (chord_bound hu hv).trans (by gcongr; exact le_max_right ..)
  apply hg.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor
  · linarith [pow_le_pow_left₀ (norm_nonneg _) h₂ 2, sq_nonneg ‖proj a‖]
  · linarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, sq_nonneg ‖proj b‖]

theorem offset : internal cosetOffset = 5 := by
  have h : internal (cosetOffset - (5 : ℕ) • basis 0) = 0 := by
    rw [internal_eq_zero_iff_proj_eq_zero, map_sub, proj_cosetOffset, map_nsmul, proj_basis]
    norm_num [nsmul_eq_mul]
  rw [internal_sub, internal_nsmul, internal_basis, dir_zero] at h
  norm_num at h
  exact sub_eq_zero.mp h

-- The radius-four exception survives loss of both direction and orientation.
theorem tip_length : 25 ∈ lengths (sample 5 0 4) ∧ 25 ∉ persistent (sample 5 0 4) := by
  have he := offset
  obtain ⟨hu, hv⟩ := (unique_pair_four 0).mpr rfl
  refine ⟨⟨_, hu, _, hv, by rw [he]; norm_num⟩, fun hd ↦ ?_⟩
  obtain ⟨a, ha, h₂, p, hp, hq⟩ :=
    (mem_persistent_iff critical_lt_four threshold_five.le 0).mp hd
  have h₁ : ‖proj a‖ < 5 := by
    have h := chord_bound (le_max_left (T p) (T (p + 2 * proj a)))
      (le_max_right _ _)
    linarith [max_lt hp hq]
  have h := zero_weight_gap a cosetOffset ha weight_cosetOffset (by
    rw [proj_cosetOffset]; norm_num; exact h₁.ne)
  rw [he, ← h₂] at h
  norm_num at h

theorem repetitive_lengths {S : Set ℂ} (hs : IsRepetitive S) : lengths S = persistent S := by
  refine Subset.antisymm ?_ persistent_subset
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨H, hH, ht⟩ := hs u ‖v - u‖ (norm_nonneg _)
  refine ⟨H, hH, fun z ↦ ?_⟩
  obtain ⟨t, hm, hle⟩ := ht (z - u)
  refine ⟨u + t, ⟨(hm u (by simp)).mp hu, v + t,
    (hm v le_rfl).mp hv, by rw [add_sub_add_right_eq_sub]⟩, ?_⟩
  rwa [← sub_sub]

-- Proper inclusion of the unfiltered records does not imply strict radius order.
theorem same_radius :
    ∃ x : ℂ, T x < 4 ∧ ∀ i : Fin 5, lengths (sample x i 4) ⊂ lengths (sample 5 0 4) := by
  obtain ⟨x, hx, h⟩ := exists_repetitive critical_lt_four
  refine ⟨x, hx, fun i ↦ ?_⟩
  rw [repetitive_lengths (h i),
    (persistent_eq_iff critical_lt_four critical_lt_four hx.le threshold_five.le i 0).mpr rfl]
  exact (ssubset_iff_of_subset persistent_subset).mpr ⟨25, tip_length⟩

-- An arbitrarily large photograph containing the exceptional pair still admits a larger radius.
theorem unchanged_tip (hN : 1 ≤ N) :
    ∃ s > 4, 25 ∈ lengths (sample 5 0 4 ∩ closedBall 0 (N + 5)) ∧
      sample 5 0 s ∩ closedBall 0 (N + 5) = sample 5 0 4 ∩ closedBall 0 (N + 5) ∧
      persistent (sample 5 0 4) ⊂ persistent (sample 5 0 s) := by
  obtain ⟨s, hs, h⟩ := crop_constant_right critical_lt_four threshold_five.le 0 0 (N + 5)
  refine ⟨s, hs, ?_, h s ⟨hs.le, le_rfl⟩, (persistent_ssubset_iff critical_lt_four
    (critical_lt_four.trans hs) threshold_five.le (threshold_five.le.trans hs.le) 0 0).mpr hs⟩
  obtain ⟨hu, hv⟩ := (unique_pair_four 0).mpr rfl
  have he : ‖internal cosetOffset‖ = 5 := by rw [offset]; norm_num
  refine ⟨_, ⟨hu, mem_closedBall_self (by linarith)⟩, _, ⟨hv, ?_⟩, ?_⟩
  · simp only [zero_sub, mem_closedBall, dist_zero_right, norm_neg, he]
    linarith
  · rw [sub_sub_cancel, he]
    norm_num

-- The estimate is applicable even at the first radius.
theorem critical_fit (hN : 1 ≤ N) :
    Fits N 0 (lengths (sample 0 0 R ∩ closedBall 0 N)) R := by
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  refine ⟨by norm_num, 0, 0, 0, zero_mem_closedSublevel le_rfl,
    ⟨0, ⟨0, map_zero _, h₀.symm, ?_⟩, mem_closedBall_self (by linarith)⟩,
    hausdorffDist_self_zero.le⟩
  simpa using mem_orbit_self 5 5 R R 0

-- Matching point locations with error η gives an error growing with crop radius.
theorem point_noise {η : ℝ} {z : ℂ} {A B : Set ℂ} (hA : A ⊆ closedBall z N)
    (hN : 0 ≤ N) (hη : 0 ≤ η) (hab : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ η)
    (hba : ∀ b ∈ B, ∃ a ∈ A, dist a b ≤ η) :
    hausdorffDist (lengths B) (lengths A) ≤ 8 * N * η + 4 * η ^ 2 := by
  have bound {a b c e : ℂ} (ha : a ∈ A) (hc : c ∈ A) (h₁ : dist a b ≤ η)
      (h₂ : dist c e ≤ η) : dist (‖a - c‖ ^ 2) (‖b - e‖ ^ 2) ≤ 8 * N * η + 4 * η ^ 2 := by
    have hle : dist a c ≤ 2 * N := by
      linarith [dist_triangle a z c, dist_comm c z, mem_closedBall.mp (hA ha),
        mem_closedBall.mp (hA hc)]
    have hd : |dist a c - dist b e| ≤ 2 * η := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [dist_triangle4 a b e c, dist_triangle4 b a c e,
        dist_comm c e, dist_comm a b]
    have hs : |dist a c + dist b e| ≤ 4 * N + 2 * η := by
      rw [abs_of_nonneg (by positivity)]
      linarith [(abs_sub_le_iff.mp hd).2]
    rw [Real.dist_eq, ← dist_eq_norm, ← dist_eq_norm, sq_sub_sq, abs_mul]
    convert mul_le_mul hs hd (abs_nonneg _) (by positivity) using 1
    ring
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨b, hb, e, he, rfl⟩
    obtain ⟨a, ha, h₁⟩ := hba b hb
    obtain ⟨c, hc, h₂⟩ := hba e he
    exact ⟨_, ⟨a, ha, c, hc, rfl⟩, by rw [dist_comm]; exact bound ha hc h₁ h₂⟩
  · rintro _ ⟨a, ha, c, hc, rfl⟩
    obtain ⟨b, hb, h₁⟩ := hab a ha
    obtain ⟨e, he, h₂⟩ := hab c hc
    exact ⟨_, ⟨b, hb, e, he, rfl⟩, bound ha hc h₁ h₂⟩

open TDCSG.Walls.StarModel.StarTriangle

-- At the three-site obstruction all squared lengths agree across all charts.
theorem triangle_lengths (hx : T x ≤ radius) (i : Fin 5) :
    lengths (sample x i radius) = persistent (sample seed 0 radius) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨H, hH, ht⟩ := pair_recurrence necklace_lt_radius not_integral_sq hx
      threshold_seed.le 0 hu hv
    refine ⟨H, hH, fun z ↦ ?_⟩
    obtain ⟨t, ⟨h₁, h₂⟩, hle⟩ := ht (z - u)
    refine ⟨u + t, ⟨h₁, v + t, h₂, by rw [add_sub_add_right_eq_sub]⟩, ?_⟩
    rwa [← sub_sub]
  · rw [(persistent_eq_iff critical_lt_radius critical_lt_radius threshold_seed.le hx 0 i).mpr rfl]
    exact persistent_subset

theorem hidden_triangle :
    ¬ IsRepetitive (sample seed 0 radius) ∧ ∃ x : ℂ, T x < radius ∧
      ∀ i : Fin 5, IsRepetitive (sample x i radius) ∧
        lengths (sample x i radius) = lengths (sample seed 0 radius) := by
  obtain ⟨x, hx, h⟩ := exists_repetitive critical_lt_radius
  exact ⟨pair_gap.1, x, hx, fun i ↦ ⟨h i,
    (triangle_lengths hx.le i).trans (triangle_lengths threshold_seed.le 0).symm⟩⟩

#print axioms TDCSG.Walls.StarMeter.radius_le_of_subset
#print axioms TDCSG.Walls.StarMeter.radius_eq_of_common_record
#print axioms TDCSG.Walls.StarMeter.radius_eq_of_lengths_eq
#print axioms TDCSG.Walls.StarMeter.persistent_subset_iff
#print axioms TDCSG.Walls.StarMeter.persistent_ssubset_iff
#print axioms TDCSG.Walls.StarMeter.persistent_eq_iff
#print axioms TDCSG.Walls.StarMeter.noisy_inverse
#print axioms TDCSG.Walls.StarMeter.estimate_bounds
#print axioms TDCSG.Walls.StarMeter.lengths_mono
#print axioms TDCSG.Walls.StarMeter.lengths_nonempty
#print axioms TDCSG.Walls.StarMeter.lengths_finite
#print axioms TDCSG.Walls.StarMeter.crop_finite
#print axioms TDCSG.Walls.StarMeter.crop_constant_right
#print axioms TDCSG.Walls.StarMeter.rounding
#print axioms TDCSG.Walls.StarMeter.exchange
#print axioms TDCSG.Walls.StarMeter.one_gap
#print axioms TDCSG.Walls.StarMeter.factor
#print axioms TDCSG.Walls.StarMeter.zero_weight_gap
#print axioms TDCSG.Walls.StarMeter.attained
#print axioms TDCSG.Walls.StarMeter.distinguish
#print axioms TDCSG.Walls.StarMeter.persistent_subset
#print axioms TDCSG.Walls.StarMeter.endpoint_diff
#print axioms TDCSG.Walls.StarMeter.placement
#print axioms TDCSG.Walls.StarMeter.mem_persistent_iff
#print axioms TDCSG.Walls.StarMeter.lengths_subset_persistent
#print axioms TDCSG.Walls.StarMeter.chord_bound
#print axioms TDCSG.Walls.StarMeter.separation
#print axioms distinct_gap
#print axioms offset
#print axioms tip_length
#print axioms repetitive_lengths
#print axioms same_radius
#print axioms unchanged_tip
#print axioms critical_fit
#print axioms point_noise
#print axioms triangle_lengths
#print axioms hidden_triangle

end TDCSG.StarMeterReview
