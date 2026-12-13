/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StadiumWidth
import TDCSG.Continuation.Attainment

/-!
# Supremal sample weight for dense orbits

The two disks and their convex hull have the same directional widths.
-/

@[expose] public section

open Real MeasureTheory TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.Continuation
open TDCSG.Letter

namespace TDCSG.Tensor

private theorem stadium_integral (r : ℝ) :
    (∫ t in (0 : ℝ)..π, 2 * (r + |cos t|)) = 2 * (2 + π * r) := by
  have hc : (∫ t in (0 : ℝ)..π, |cos t|) = 2 := by simpa [proj] using integral_abs_proj 1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    intervalIntegrable_const (continuous_cos.abs.intervalIntegrable _ _),
    intervalIntegral.integral_const, hc, smul_eq_mul]
  ring

/-- For a dense orbit in the two closed disks, the supremum of finite
sample weights is half the perimeter of their stadium. -/
theorem orbitWeight_stadium {O : Set ℂ} {r : ℝ} (hr : 0 ≤ r) (ho : closure O = closedUnion r) :
    orbitWeight O = 2 + π * r := by
  have hi : IntervalIntegrable (fun t ↦ 2 * (r + |cos t|)) volume (0 : ℝ) π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hu : 2 + π * r ∈ upperBounds {w | ∃ s : Finset ℂ, (↑s : Set ℂ) ⊆ O ∧ delta s = w} := by
    rintro _ ⟨s, hs, rfl⟩
    have h := intervalIntegral.integral_mono pi_pos.le ((continuous_width s).intervalIntegrable _ _)
      hi (width_le_stadium hr (hs.trans (subset_closure.trans ho.subset)))
    rw [stadium_integral] at h
    unfold delta
    linarith
  refine le_antisymm (csSup_le ⟨_, ∅, by simp, rfl⟩ hu) ?_
  by_contra! hlt
  let ε := (2 + π * r - orbitWeight O) / (2 * π)
  have he : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨s, hs, hw⟩ := stadium_sample hr ho.ge he
  have h := intervalIntegral.integral_mono pi_pos.le (hi.sub intervalIntegrable_const)
    ((continuous_width s).intervalIntegrable _ _) hw
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, stadium_integral,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  have hε : π * (2 * ε) = 2 + π * r - orbitWeight O := by
    unfold ε
    field_simp
  rw [hε] at h
  have hd : delta s ≤ orbitWeight O := le_csSup ⟨_, hu⟩ ⟨s, hs, rfl⟩
  unfold delta at hd
  linarith

local notation "S" => necklaceRadius 5
local notation "Q" => necklacePoint 5

private theorem corner_open : Q ∈ openUnion S :=
  fiveNecklace_subset_openUnion (.inl (Set.mem_range.mpr ⟨0, rfl⟩))

theorem orbitWeight_closed_five : orbitWeight (orbit 5 5 S S Q) = 2 + π * S := by
  have h := openUnion_subset_closedUnion S corner_open
  exact orbitWeight_stadium (by linarith [two_lt_necklaceRadius_five])
    (Set.Subset.antisymm (closure_orbit_subset_closedUnion h)
      (allDense_necklaceRadius_five.2 _ h))

/-- The hull contains the two-step exit followed by its whole strict orbit. -/
theorem closure_hull_five :
    closure {y | ∃ g, Hull 5 S g Q ∧ g Q = y} = closedUnion S := by
  have ho : IsClosed (closedUnion S) := Metric.isClosed_closedBall.union Metric.isClosed_closedBall
  apply Set.Subset.antisymm
  · apply closure_minimal _ ho
    rintro _ ⟨g, hg, rfl⟩
    apply openUnion_subset_closedUnion
    by_cases he : g = id
    · rw [he]
      exact corner_open
    exact (hg.endpoints he).2
  have hp : (cos (π / (5 : ℕ)))⁻¹ < S := by
    rw [necklace_inner_five]
    nlinarith [two_lt_necklaceRadius_five, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hc := fiveNecklace_subset_openUnion fiveContact_mem
  have hb : Hull 5 S (b.glob 5) Q :=
    hull_of_endpoints (.inl rfl) hp ⟨[b], rfl⟩ corner_open hc
  have ha : Hull 5 S (a.glob 5) fiveContact :=
    hull_of_endpoints (.inl rfl) hp ⟨[a], rfl⟩ hc five_exit_mem_openUnion
  rw [← five_exit_dense]
  apply closure_mono
  intro z hz
  have hr : 0 < S := by linarith [two_lt_necklaceRadius_five]
  obtain ⟨g, hg, rfl⟩ := (mem_strictOrbit_iff_radius_lt (by decide) hr).mp hz
  exact ⟨_, (hb.trans ha).trans (.strict ((radius_lt_iff hr).mp hg)), rfl⟩

theorem orbitWeight_hull_five :
    orbitWeight {y | ∃ g, Hull 5 S g Q ∧ g Q = y} = 2 + π * S :=
  orbitWeight_stadium (by linarith [two_lt_necklaceRadius_five]) closure_hull_five

end TDCSG.Tensor
