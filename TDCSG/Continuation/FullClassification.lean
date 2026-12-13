/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticDensity
public import TDCSG.Continuation.AttainmentContraction
public import TDCSG.Continuation.AttainmentExact
public import TDCSG.Continuation.RadiusLow

/-!
# Classification of full and complete continuation

Below and at the secant bound, the two-block description proves fullness. Above the
supercritical threshold, strict realization is determined by the endpoints. In between,
fullness would force both dense strict orbits and a strictly earlier infinite orbit,
which together put the supercritical threshold strictly below the given radius.
-/

public section

open Metric Set TDCSG.Supercritical TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ}

/-- Strict density transports an earlier infinite orbit to the compact core. The largest
seed threshold there is still below the given radius, and descent handles all other seeds. -/
theorem superRadius_lt_of_infinite_below_of_strict_dense (h : Admissible n n) (hr : 2 < r)
    (hi : ∃ t < r, (orbit n n t t 0).Infinite)
    (hd : ∀ x ∈ openUnion r, closure (strictOrbit n r x) = closedUnion r) :
    superRadius n n < r := by
  obtain ⟨t, ht, ht'⟩ := hi
  have hn : (infiniteRadii n).Nonempty := ⟨t, infinite_GG_of_infinite_orbit ht'⟩
  have hK : IsCompact (closedUnion 2) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hsub : closedUnion 2 ⊆ openUnion r :=
    union_subset_union (closedBall_subset_ball hr) (closedBall_subset_ball hr)
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn
    ⟨leftCenter, Or.inl (mem_closedBall_self (by norm_num))⟩
    (lipschitzWith_seedThreshold hn).continuous.continuousOn
  have hp₀ : (0 : ℂ) ∈ closure (strictOrbit n r p) := by
    rw [hd p (hsub hp)]
    left
    rw [leftDisk, mem_closedBall, dist_zero_left, leftCenter, norm_neg, norm_one]
    linarith
  obtain ⟨y, ⟨s, hs, hy⟩, hy'⟩ := mem_closure_iff.mp hp₀ (r - t) (sub_pos.mpr ht)
  have hsmall : seedThreshold n p < r := by
    have hle := (infinite_orbit_iff_seedThreshold_le hn).mp (infinite_orbit_add_dist ht' y)
    let u := max s (t + dist 0 y)
    have hm : y ∈ orbit n n u u p := orbit_mono n n (le_max_left _ _) (le_max_left _ _) p hy
    have hu : seedThreshold n p ≤ u := by
      rw [← infinite_orbit_iff_seedThreshold_le hn, ← orbit_eq_of_mem hm,
        infinite_orbit_iff_seedThreshold_le hn]
      exact hle.trans (le_max_right _ _)
    exact hu.trans_lt (max_lt hs (by linarith))
  let a := max 2 (seedThreshold n p)
  have ha : 2 ≤ a := le_max_left _ _
  refine lt_of_le_of_lt (csInf_le bddBelow_positiveRadii ?_) (max_lt hr hsmall)
  refine ⟨by linarith, ⟨leftCenter, Or.inl (mem_closedBall_self (by linarith))⟩, ?_⟩
  intro z hz
  obtain ⟨q, hq, hq'⟩ := orbit_meets_closedUnion h.left_le h.right_le h.orders le_rfl ha hz
  rw [← orbit_eq_of_mem hq, infinite_orbit_iff_seedThreshold_le hn]
  exact (hmax hq').trans (le_max_right _ _)

/-- Equality belongs to the lower range and is excluded from the upper range. -/
theorem full_iff (h : Admissible n n) :
    Full n r ↔ r ≤ (Real.cos (π / n))⁻¹ ∨ superRadius n n < r := by
  have hn : n = 5 ∨ 7 ≤ n := by simpa using h.lcm
  constructor
  · intro hf
    rcases le_or_gt r (Real.cos (π / n))⁻¹ with hr | hr
    · exact Or.inl hr
    have h₂ := hf.two_lt hn hr
    obtain ⟨v, hv, hb, hs⟩ := hf.small_translations hn h₂
    exact Or.inr (superRadius_lt_of_infinite_below_of_strict_dense h h₂
      (exists_lt_infinite_orbit_of_translations hn (by linarith) hv hb hs)
      (fun _ ↦ hf.strict_dense hn hr))
  · exact Or.rec (full_of_le_secant (by omega)) (full_of_superRadius_lt h)

theorem complete_iff (h : Admissible n n) (hr : 0 < r) :
    Complete n r ↔ r ≤ (Real.cos (π / n))⁻¹ ∨ superRadius n n < r :=
  (full_iff_complete hr).symm.trans (full_iff h)

theorem full_five_iff :
    Full 5 r ↔ r ≤ √5 - 1 ∨ 2 * √(4 - √5) < r := by
  rw [full_iff five_admissible, necklace_inner_five, superRadius_five]

theorem complete_five_iff (hr : 0 < r) :
    Complete 5 r ↔ r ≤ √5 - 1 ∨ 2 * √(4 - √5) < r :=
  (full_iff_complete hr).symm.trans full_five_iff

end TDCSG.Continuation

end
