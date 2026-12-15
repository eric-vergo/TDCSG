/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarMeterPersistence

/-!
# Separating two radii by a recurrent squared distance

Round a long chord from the intermediate sublevel into the prescribed
internal crop. Both rounded endpoints have strict tests at the larger
radius. Their physical distance exceeds the diameter at the smaller
radius, even if the smaller radius is critical.
-/

public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter

namespace TDCSG.Walls.StarMeter

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r s N : ℝ} {x y : ℂ} {i j : Fin 5}

theorem chord_bound {a : Label} {p : ℂ} (hp : T p ≤ s) (hq : T (p + 2 * proj a) ≤ s) :
    ‖proj a‖ ≤ 1 + s := by
  have h := (norm_sub_le (p + 2 * proj a) p).trans
    (add_le_add (norm_le_add_one hq) (norm_le_add_one hp))
  rw [add_sub_cancel_left, norm_mul, Complex.norm_two] at h
  linarith

private theorem gap_of_long_chord (hx : T x ≤ r) {a : Label} (ha : weight a = 0)
    (hab : ‖proj a‖ ≤ 1 + s) (hl : diam (closedSublevel r) < 2 * ‖proj a‖) :
    ∀ d ∈ lengths (sample x i r), 5 ≤ (1 + s) ^ 2 * |‖internal a‖ ^ 2 - d| := by
  intro d hd
  obtain ⟨b, hb, rfl, p, hp, hq⟩ := placement hx hd
  have hle := dist_le_diam_of_mem (isBounded_closedSublevel r) hq hp
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_two] at hle
  have hlt : ‖proj b‖ < ‖proj a‖ := by linarith
  apply (zero_weight_gap a b ha hb hlt.ne').trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hlt.le _))]
  exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) hab 2)

private theorem round_chord :
    ∃ C > (0 : ℝ), ∀ (r s : ℝ) (y : ℂ) (j : Fin 5) (N : ℝ) (z : ℂ),
      R ≤ r → 1 ≤ N → C / N < s - r →
      ∃ a b : Label, weight a = 0 ∧ weight b = 0 ∧
        internal a ∈ closedBall z N ∧ internal b ∈ closedBall z N ∧
        T (endpoint y j a) < s ∧ T (endpoint y j b) < s ∧
        diam (closedSublevel r) < dist (endpoint y j a) (endpoint y j b) := by
  obtain ⟨A, hA, hround⟩ := rounding
  refine ⟨2 * A, by positivity, fun r s y j N z hr hN hgap ↦ ?_⟩
  rw [mul_div_assoc] at hgap
  have hN' : 0 < N := by linarith
  let t := (r + s) / 2
  have hrt : r < t := by dsimp [t]; linarith [div_pos hA hN']
  have hts : A / N < s - t := by dsimp [t]; linarith
  have approx (p : ℂ) (hp : p ∈ closedSublevel t) :
      ∃ a : Label, weight a = 0 ∧ internal a ∈ closedBall z N ∧
        T (endpoint y j a) < s ∧ dist p (endpoint y j a) ≤ A / N := by
    obtain ⟨a, ha, hp', hz⟩ := hround N hN (p - (dir j * (y + 1) - 1)) z
    have he : dist p (endpoint y j a) ≤ A / N := by
      rwa [dist_eq_norm, endpoint, ← sub_sub]
    refine ⟨a, ha, by rwa [mem_closedBall, dist_comm, dist_eq_norm], ?_, he⟩
    have h := (lipschitzWith_seedThreshold five_radii).dist_le_mul (endpoint y j a) p
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff, dist_comm] at h
    linarith [h.1, (show T p ≤ t from hp)]
  let D := diam (closedSublevel r) + 2 * (A / N)
  have hd : D < diam (closedSublevel t) := by
    apply lt_of_lt_of_le _ (diam_closedSublevel_add_le hr hrt)
    dsimp [D, t]
    linarith
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ closedSublevel t, ∃ q ∈ closedSublevel t, D < dist p q := by
    by_contra! h
    exact hd.not_ge (diam_le_of_forall_dist_le (by unfold D; positivity) h)
  obtain ⟨a, ha, hz, ha', hpa⟩ := approx p hp
  obtain ⟨b, hb, hw, hb', hqb⟩ := approx q hq
  refine ⟨a, b, ha, hb, hz, hw, ha', hb', ?_⟩
  rw [dist_comm] at hqb
  dsimp [D] at hpq
  linarith [dist_triangle4 p (endpoint y j a) (endpoint y j b) q]

/-- Every sufficiently large crop at the higher radius exhibits a recurrent
squared distance separated from the entire lower chart. -/
theorem separation :
    ∃ C > (0 : ℝ), ∀ (r s : ℝ) (x y : ℂ) (i j : Fin 5) (N : ℝ) (z : ℂ),
      1 ≤ N → C / N < s - r → T x ≤ r → T y ≤ s →
      ∃ d ∈ lengths (sample y j s ∩ closedBall z N), d ∈ persistent (sample y j s) ∧
        ∀ l ∈ lengths (sample x i r), 5 ≤ (1 + s) ^ 2 * |d - l| := by
  obtain ⟨C, hC, hround⟩ := round_chord
  refine ⟨C, hC, fun r s x y i j N z hN hgap hx hy ↦ ?_⟩
  have hr : R ≤ r := ((isLeast_seedThreshold five_radii).2 (mem_range_self x)).trans hx
  have hrs : r < s := sub_pos.mp ((div_pos hC (by linarith : 0 < N)).trans hgap)
  have hs := hr.trans_lt hrs
  obtain ⟨a, b, ha, hb, hz, hw, ha', hb', hl⟩ := hround r s y j N z hr hN hgap
  have hw₀ : weight (a - b) = 0 := by rw [map_sub, ha, hb, sub_zero]
  have hp : T (endpoint y j b + 2 * proj (a - b)) < s := by rwa [endpoint_diff]
  refine ⟨‖internal (a - b)‖ ^ 2,
    ⟨_, ⟨(internal_mem_sample_iff hs hy j ha).mpr ha'.le, hz⟩,
      _, ⟨(internal_mem_sample_iff hs hy j hb).mpr hb'.le, hw⟩, by rw [internal_sub]⟩,
    (mem_persistent_iff hs hy j).mpr ⟨a - b, hw₀, rfl, _, hb', hp⟩,
    gap_of_long_chord hx hw₀ (chord_bound hb'.le hp.le) ?_⟩
  rwa [dist_eq_norm, ← endpoint_diff y j a b, add_sub_cancel_left, norm_mul, Complex.norm_two] at hl

end TDCSG.Walls.StarMeter
