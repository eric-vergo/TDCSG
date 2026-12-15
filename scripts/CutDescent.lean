/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.CutDescent

open Set TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Walls TDCSG.Walls.FiniteCut

#print axioms eq_or_adj_of_internal_le_one
#print axioms mem_orbit_of_centerReach
#print axioms walk_of_translation
#print axioms exists_strip_width
#print axioms crossing
#print axioms exists_internal_diameter
#print axioms exists_frame_list
#print axioms exists_uniform_avoidance
#print axioms zero_mem_closure_orbit_five
#print axioms exact_five
#print axioms exists_uniform_frames_five
#print axioms exists_uniform_bound_five
#print axioms exists_uniform_test_five
#print axioms infinite_strictOrbit_five_iff
#print axioms isAlgebraic_seedThreshold_five
#print axioms isAlgebraic_seedThreshold_five_of_isLocalMax
#print axioms active_of_infinite_orbits_five
#print axioms radius_le_max_seedThreshold_five
#print axioms active_iff_radius_le_five
#print axioms exists_wordCost_eq_five
#print axioms mem_orbit_iff_endpoint_le_five
#print axioms exists_uniform_certified_five
#print axioms exists_certified_five_iff
#print axioms seedThreshold_eq_iInf_five
#print axioms exists_price_eq_seedThreshold_five
#print axioms exists_finite_word_test_five
#print axioms exists_finite_minmax_five

namespace TDCSG.Checks.CutDescent

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- The obstruction cannot occur, even without restricting to a triangle. -/
theorem descent (x : ℂ) (hx : x ≠ 0) :
    ∃ y ∈ enlargedOrbitClosure (T x) x, ‖y‖ < ‖x‖ :=
  exact_five_iff_descent.mp exact_five x hx

/-- Above the minimum the infimum formula is realized by a word. Some seeds
on the critical chord have no such word. -/
theorem attainment_boundary :
    (∀ x : ℂ, R < T x → ∃ w, T x = max ((disks 5).price w x)
      (R + ‖globalWord 5 w x‖)) ∧
    (∃ x : ℂ, T x = R ∧ ∀ w, T x < max ((disks 5).price w x)
      (R + ‖globalWord 5 w x‖)) := by
  constructor
  · intro x hx
    obtain ⟨w, hw, h⟩ := exists_price_eq_seedThreshold_five hx (sub_pos.mpr hx)
    exact ⟨w, by rw [hw, max_eq_left (by linarith : R + ‖globalWord 5 w x‖ ≤ T x)]⟩
  obtain ⟨x, -, ht, -, -, h⟩ := exists_unattained_seedThreshold_iInf
  exact ⟨x, ht, by rwa [ht]⟩

/-- A single finite bound works from the pin radius onwards and must cover
at least the forty sites forced at the pin. -/
theorem pin_lower :
    ∃ N : ℕ, 40 ≤ N ∧ ∀ r : ℝ, PinGerm.R ≤ r → Certified 5 r N := by
  have hp := pin_budget (h := 0) (by norm_num)
  simp only [mul_zero, add_zero, PinGerm.norm_v, norm_zero] at hp
  obtain ⟨he, -, hr, hn, hc⟩ := hp
  obtain ⟨N, hN⟩ := exists_uniform_certified_five (show R < PinGerm.R by linarith)
  refine ⟨N, (hc N).mp (((hN _ le_rfl _ _ he).2).resolve_left ?_), hN⟩
  rintro ⟨K, hK, -⟩
  exact hn ⟨K, hK⟩

/-- No uniform bound works at criticality, including for the two orientations. -/
theorem critical_failure (N : ℕ) : ¬ Certified 5 R N := by
  have hr := zero_lt_one.trans_le (one_le_criticalRadius
    (show (infiniteRadii 5).Nonempty from
      ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩))
  exact fun h ↦ (exists_certified_five_iff hr).mp ⟨N, h⟩ rfl

#print axioms descent
#print axioms attainment_boundary
#print axioms pin_lower
#print axioms critical_failure

end TDCSG.Checks.CutDescent
