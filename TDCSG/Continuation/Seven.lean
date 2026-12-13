/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.SevenExact
public import TDCSG.Continuation.Five
import TDCSG.CriticalRadius.RadiusLens
import TDCSG.CriticalRadius.MinimalStrict

/-!
# The twelve strict exceptions at the order-seven endpoint

At polygon contact the full orbit of each vertex is dense in the closed union.
Requiring strictly interior turns traps these twelve vertices in a single class.
Every other seed in the open union has dense strict orbit.
-/

@[expose] public section

open Set Metric TDCSG.Supercritical TDCSG.Supercritical.Necklace TDCSG.CriticalRadius
open scoped Real Topology

namespace TDCSG.Continuation

local notation "S" => necklaceRadius 7
local notation "q₇" => necklacePoint 7

/-- The two heptagons through the common lens corners. -/
noncomputable def sevenNecklace : Set ℂ := necklaceLeft 7 ∪ Neg.neg '' necklaceLeft 7

/-- At the first additional polygon contact, the strict orbit is still the two
polygons through the initial lens corners, at every order at least five. -/
theorem strictOrbit_necklacePoint {n : ℕ} (hn : 5 ≤ n) :
    strictOrbit n (necklaceRadius n) (necklacePoint n) =
      necklaceLeft n ∪ Neg.neg '' necklaceLeft n ∧
      (strictOrbit n (necklaceRadius n) (necklacePoint n)).ncard = 2 * n - 2 ∧
      (strictOrbit n (necklaceRadius n) (necklacePoint n)).Finite ∧
      strictOrbit n (necklaceRadius n) (necklacePoint n) ⊆ openUnion (necklaceRadius n) := by
  let t := (Real.cos (π / n))⁻¹
  have ht : t < necklaceRadius n := by
    have hcos : 0 < Real.cos (π / n) := by linarith [three_quarters_le_cos_pi_div hn]
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hsin : 0 < Real.sin (π / n) := Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos (by linarith))
      ((div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr (by nlinarith [Real.pi_pos]))
    rw [necklaceRadius, Real.lt_sqrt (show 0 ≤ t by unfold t; positivity)]
    exact lt_add_of_pos_right _ (by positivity)
  have h := necklace_orbit hn (r := t) le_rfl ht
  have he : strictOrbit n (necklaceRadius n) (necklacePoint n) =
      orbit n n t t (necklacePoint n) := by
    refine Subset.antisymm ?_ (fun _ hx ↦ ⟨t, ht, hx⟩)
    rintro x ⟨r, hr, hx⟩
    rw [h.1, ← (necklace_orbit hn (le_max_right r t) (max_lt hr ht)).1]
    exact orbit_mono n n (le_max_left _ _) (le_max_left _ _) _ hx
  rw [he]
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  rw [h.1]
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact .inl (mem_ball.mpr ((necklaceLeft_dist hn hx).trans_lt ht))
  · right
    rw [mem_ball, rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]
    exact (necklaceLeft_dist hn hy).trans_lt ht

/-- The upper corner has precisely the twelve necklace vertices as strict orbit. -/
theorem seven_strictOrbit_corner : strictOrbit 7 S q₇ = sevenNecklace :=
  (strictOrbit_necklacePoint (n := 7) (by decide)).1

theorem sevenNecklace_ncard : sevenNecklace.ncard = 12 := by
  rw [← seven_strictOrbit_corner]
  exact (strictOrbit_necklacePoint (by decide)).2.1

theorem sevenNecklace_finite : sevenNecklace.Finite := by
  rw [← seven_strictOrbit_corner]
  exact (strictOrbit_necklacePoint (by decide)).2.2.1

theorem sevenNecklace_subset_openUnion : sevenNecklace ⊆ openUnion S := by
  rw [← seven_strictOrbit_corner]
  exact (strictOrbit_necklacePoint (by decide)).2.2.2

theorem seven_strictOrbit_necklace {p : ℂ} (hp : p ∈ sevenNecklace) :
    strictOrbit 7 S p = sevenNecklace := by
  rw [← seven_strictOrbit_corner] at hp ⊢
  exact strictOrbit_eq_of_mem hp

/-- A generic point in the central ball has equal full and strict orbits.
Its dense orbit stays in the original strict orbit closure. -/
theorem seven_strict_core {p : ℂ} (hp : ‖p‖ ≤ 43 / 100) :
    closedUnion S ⊆ closure (strictOrbit 7 S p) := by
  obtain ⟨x, hx, he⟩ := (dense_strict_eq 7 (by decide) S).inter_open_nonempty
    (ball (0 : ℂ) (43 / 100)) isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩
  have hmem := seven_core_strict_density hp (ball_subset_closedBall hx)
  have hx' : x ∈ closedUnion S := by
    left
    rw [leftDisk, mem_closedBall, leftCenter, dist_eq_norm, sub_neg_eq_add]
    rw [mem_ball, dist_zero_right] at hx
    linarith [norm_add_le x 1, norm_one (α := ℂ), two_lt_necklaceRadius_seven]
  apply (allDense_necklaceRadius_seven.2 x hx').trans
  change strictOrbit 7 S x = orbit 7 7 S S x at he
  rw [← he]
  exact closure_minimal (strictOrbit_subset_of_mem_closure (by decide)
    (fun _ h ↦ (strictOrbit_eq_of_mem h).subset) hmem) isClosed_closure

private theorem finite_not_dense {p : ℂ} (hf : (strictOrbit 7 S p).Finite) :
    closure (strictOrbit 7 S p) ≠ closedUnion S := by
  intro h
  apply not_closedUnion_subset_orbit (by linarith [two_lt_necklaceRadius_seven] : 0 < S) 7 7 p
  exact h.ge.trans (hf.isClosed.closure_subset.trans (strictOrbit_subset_orbit _ _ _))

/-- Exactly the twelve necklace vertices fail strict density among open seeds. -/
theorem seven_exceptional_set :
    {p ∈ openUnion S | closure (strictOrbit 7 S p) ≠ closedUnion S} = sevenNecklace := by
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    by_contra he
    rw [← seven_strictOrbit_corner, mem_strictOrbit_comm] at he
    obtain ⟨z, hz, h⟩ := seven_strict_reach hp he
    apply hn
    apply Subset.antisymm ((closure_mono (strictOrbit_subset_orbit _ _ _)).trans
      (closure_orbit_subset_closedUnion (openUnion_subset_closedUnion S hp)))
    rw [← strictOrbit_eq_of_mem hz]
    exact seven_strict_core h
  · intro hp
    refine ⟨sevenNecklace_subset_openUnion hp, finite_not_dense ?_⟩
    rw [seven_strictOrbit_necklace hp]
    exact sevenNecklace_finite

/-- Outside the open union strict orbits are singletons. Inside it only the
heptagon vertices distinguish full and strict density. -/
theorem seven_closed_comparison {p : ℂ} (hp : p ∈ closedUnion S) :
    closure (orbit 7 7 S S p) = closedUnion S ∧
      (closure (strictOrbit 7 S p) ≠ closedUnion S ↔ p ∉ openUnion S ∨ p ∈ sevenNecklace) := by
  refine ⟨(denseOrbit_iff_closure_eq hp).mp (allDense_necklaceRadius_seven.2 p hp), ?_⟩
  by_cases h : p ∈ openUnion S
  · rw [← seven_exceptional_set]
    simp [h]
  · have hf : (strictOrbit 7 S p).Finite := by
      rw [strictOrbit_outside_openUnion (by decide) h]
      exact finite_singleton _
    exact iff_of_true (finite_not_dense hf) (.inl h)

/-- Every sufficiently close distinct seed at a necklace vertex has dense strict orbit. -/
theorem seven_nearby_dense {p : ℂ} (hp : p ∈ sevenNecklace) :
    ∀ᶠ x in 𝓝[≠] p, closure (strictOrbit 7 S x) = closedUnion S := by
  have ho : IsOpen (openUnion S) := isOpen_ball.union isOpen_ball
  have hc : IsClosed (sevenNecklace \ {p}) := sevenNecklace_finite.sdiff.isClosed
  have hn : p ∈ (sevenNecklace \ {p})ᶜ := by simp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (sevenNecklace_subset_openUnion hp)),
    mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hn), self_mem_nhdsWithin]
    with x hx hx' hxne
  by_contra h
  exact hx' ⟨seven_exceptional_set.subset ⟨hx, h⟩, hxne⟩

end TDCSG.Continuation
