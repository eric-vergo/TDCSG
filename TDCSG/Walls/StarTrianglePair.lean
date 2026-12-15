/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarException

/-!
# Arithmetic of two-site placement

Above the fivefold necklace radius, each minimizing pair is supported by
two opposite disk radii. Their common squared length is integral over ℤ.
-/

public section

open TDCSG.Supercritical TDCSG.Walls.OrbitMeter
open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.StarModel

local notation "T" => seedThreshold 5
local notation "S" => necklaceRadius 5

variable {a : Label} {r : ℝ} {z : ℂ}

private theorem near_center (hz : T z ≤ r) :
    ∃ c ∈ ({-1, 1} : Set ℂ), ‖z - c‖ ≤ r := by
  rcases closedSublevel_subset_closedUnion r hz with h | h
  · exact ⟨-1, mem_insert .., by rw [← dist_eq_norm]; exact mem_closedBall.mp h⟩
  · exact ⟨1, by simp, by rw [← dist_eq_norm]; exact mem_closedBall.mp h⟩

private theorem threshold_of_center (hr : S ≤ r) {c : ℂ} (hc : c ∈ ({-1, 1} : Set ℂ))
    (hz : ‖z - c‖ ≤ r) : T z ≤ r := by
  change z ∈ closedSublevel r
  rw [(closedSublevel_eq_closedUnion_iff
    (criticalRadius_five_lt_necklaceRadius.le.trans hr)).mpr hr]
  rw [← dist_eq_norm] at hz
  rcases hc with rfl | rfl
  · exact Or.inl (mem_closedBall.mpr hz)
  · exact Or.inr (mem_closedBall.mpr hz)

/-- Each of the two assigned disk centres contributes a half-difference
to the label projection. -/
theorem PairPrice.norm_eq (h : PairPrice a r) (hr : S < r) :
    ∃ c ∈ ({-1, 1} : Set ℂ), ∃ d ∈ ({-1, 1} : Set ℂ), r = ‖proj a + (c - d) / 2‖ := by
  obtain ⟨p, hp⟩ := h.1
  obtain ⟨hx, hy⟩ := max_le_iff.mp hp.le
  obtain ⟨c, hc, hx'⟩ := near_center hx
  obtain ⟨d, hd, hy'⟩ := near_center hy
  let w := proj a + (c - d) / 2
  refine ⟨c, hc, d, hd, le_antisymm ?_ ?_⟩
  · let t := max S ‖w‖
    have h₁ : T (c - w) ≤ t := by
      apply threshold_of_center (le_max_left ..) hc
      rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      exact le_max_right ..
    have h₂ : T (c - w + 2 * proj a) ≤ t := by
      apply threshold_of_center (le_max_left ..) hd
      rw [show c - w + 2 * proj a - d = w by dsimp [w]; ring]
      exact le_max_right ..
    have hle : r ≤ t := (h.2 (mem_range_self (c - w))).trans (max_le h₁ h₂)
    exact (le_max_iff.mp hle).resolve_left hr.not_ge
  · have hle := (norm_sub_le (p + 2 * proj a - d) (p - c)).trans (add_le_add hy' hx')
    rw [show p + 2 * proj a - d - (p - c) = 2 * (proj a + (c - d) / 2) by ring,
      norm_mul, Complex.norm_two] at hle
    linarith

private theorem integral_projection (a : Label) : IsIntegral ℤ (proj a) := by
  have hz : IsIntegral ℤ zeta :=
    IsIntegral.of_pow (n := 5) (by decide) (by rw [zeta_pow_five]; exact isIntegral_one)
  change proj a ∈ integralClosure ℤ ℂ
  rw [proj_apply]
  exact sum_mem fun j _ ↦ (isIntegral_intCast (a j)).mul (hz.pow j.val)

/-- Above the necklace threshold a pair has algebraic-integer squared price. -/
theorem PairPrice.integral_sq (h : PairPrice a r) (hr : S < r) :
    IsIntegral ℤ ((r : ℂ) ^ 2) := by
  obtain ⟨c, hc, d, hd, he⟩ := h.norm_eq hr
  have hi : IsIntegral ℤ ((c - d) / 2) := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
    all_goals first | exact isIntegral_zero | exact isIntegral_one
  have hw := (integral_projection a).add hi
  rw [he, ← Complex.mul_conj']
  exact hw.mul (hw.map (Complex.conjAe.restrictScalars ℤ))

/-- Translating the reference label to zero preserves all placement radii. -/
theorem two_site_placement (a b : Label) :
    placementRadii {a, b} = placementRadii {0, b - a} := by
  ext s
  simp only [placementRadii, mem_ofPred_eq, forall_mem_insert, forall_mem_singleton,
    map_zero, mul_zero, add_zero, map_sub]
  constructor
  · rintro ⟨p, h₁, h₂⟩
    refine ⟨p + 2 * proj a, h₁, ?_⟩
    rwa [show p + 2 * proj a + 2 * (proj b - proj a) = p + 2 * proj b by ring]
  · rintro ⟨p, h₁, h₂⟩
    refine ⟨p - 2 * proj a, by rwa [sub_add_cancel], ?_⟩
    rwa [show p - 2 * proj a + 2 * proj b = p + 2 * (proj b - proj a) by ring]

/-- A nonintegral square rules out every one-site or two-site minimum
above the necklace threshold, with no weight restriction. -/
theorem three_le_ncard_of_not_integral (hr : S < r) (hi : ¬ IsIntegral ℤ ((r : ℂ) ^ 2))
    {A : Set Label} (hf : A.Finite) (hm : IsLeast (placementRadii A) r) : 3 ≤ A.ncard := by
  have hpair (a b : Label) (h : A = {a, b}) : False := by
    rw [h, two_site_placement, ← pairPrice_iff] at hm
    exact hi (hm.integral_sq hr)
  by_contra! hn
  rcases (show A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2 by omega) with h | h | h
  · rw [(ncard_eq_zero hf).mp h] at hm
    exact (sub_lt_self r zero_lt_one).not_ge (hm.2 ⟨0, by simp⟩)
  · obtain ⟨a, ha⟩ := ncard_eq_one.mp h
    exact hpair a a (by simpa using ha)
  · obtain ⟨a, b, -, he⟩ := ncard_eq_two.mp h
    exact hpair a b he

/-- If the squared radius is nonintegral above the necklace threshold,
every occupied pair recurs with bounded gaps in every eligible chart. -/
theorem pair_recurrence (hr : S < r) (hi : ¬ IsIntegral ℤ ((r : ℂ) ^ 2))
    {x y : ℂ} (hx : T x ≤ r) (hy : T y ≤ r) {i : Fin 5} (j : Fin 5) {u v : ℂ}
    (hu : u ∈ sample x i r) (hv : v ∈ sample x i r) :
    RelativelyDense {t | u + t ∈ sample y j r ∧ v + t ∈ sample y j r} := by
  obtain ⟨a, ha, rfl, hm⟩ := hu
  obtain ⟨b, hb, rfl, hn⟩ := hv
  have hR := criticalRadius_five_lt_necklaceRadius.trans hr
  have hp : r ∈ placementRadii {a, b} := by
    refine ⟨dir i * (x + 1) - 1, ?_⟩
    rintro c (rfl | rfl)
    · exact (endpoint_mem_orbit_iff hR hx i ha).mp hm
    · exact (endpoint_mem_orbit_iff hR hx i hb).mp hn
  have hs : ∃ s ∈ placementRadii {a, b}, s < r := by
    by_contra! h
    have hm : IsLeast (placementRadii {a, b}) r := ⟨hp, fun s hs ↦ h s hs⟩
    rw [two_site_placement, ← pairPrice_iff] at hm
    exact hi (hm.integral_sq hr)
  obtain ⟨s, hs, hsr⟩ := hs
  simpa only [labelOccurrences, forall_mem_insert, forall_mem_singleton] using
    relativelyDense_labelOccurrences hR hy j ((finite_singleton b).insert a)
      (by simp [ha, hb]) hs hsr

end TDCSG.Walls.StarModel
