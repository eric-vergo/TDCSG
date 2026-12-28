/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Domains
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Normed.Module.Convex
import TDCSG.BoundaryContact
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Attainment of the first infinite orbit

If all orbits are finite, the local bounds from stability admit a finite subcover on
a slightly larger disk union. The least of these positive margins excludes infinite
orbits for all sufficiently close radii. The first infinite radius is thus attained.
Until universal infinitude begins, an open ball of finite-orbit seeds coexists with
an infinite orbit.
-/

public section

open Metric Set

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ}

/-- The radii with an infinite orbit form a closed set for any two orders. -/
theorem isClosed_hasInfinite_closedUnion (m n : ℕ) :
    IsClosed {r : ℝ | HasInfinite m n r (closedUnion r)} := by
  classical
  apply isOpen_compl_iff.mp
  refine Metric.isOpen_iff.mpr fun r hr ↦ ?_
  have hf (p : ℂ) : (orbit m n r r p).Finite := by
    by_contra hi
    exact hr (hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit hi))
  choose ε hε N hN using fun p ↦ exists_pos_encard_orbit_le_of_finite (hf p)
  have hK : IsCompact (closedUnion (r + 1)) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p ↦ ball p (ε p)) (fun _ ↦ isOpen_ball)
    fun p _ ↦ mem_iUnion.mpr ⟨p, mem_ball_self (hε p)⟩
  obtain ⟨x, _, hx⟩ := (insert (0 : ℂ) t).exists_min_image ε (Finset.insert_nonempty _ _)
  refine ⟨min 1 (ε x), lt_min zero_lt_one (hε x), ?_⟩
  intro s hs
  obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp (mem_ball.mp hs)
  rw [Real.dist_eq] at hs₁ hs₂
  have hsr : s ≤ r + 1 := by linarith [abs_lt.mp hs₁]
  rintro ⟨q, hq, hi⟩
  have hq' : q ∈ closedUnion (r + 1) :=
    union_subset_union (closedBall_subset_closedBall hsr) (closedBall_subset_closedBall hsr) hq
  obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.mp (ht hq')
  apply hi
  exact finite_of_encard_le_coe (hN p q hpq s (by
    linarith [abs_lt.mp hs₂, hx p (Finset.mem_insert_of_mem hp)]))

private theorem first_nonempty (h : Admissible m n) :
    (positiveRadii (HasInfinite m n) closedUnion).Nonempty :=
  ⟨upperBound m n, by linarith [two_le_upperBound h],
    (all_properties_of_upperBound_le h le_rfl _ (.inl rfl)).1⟩

/-- At the first radius there is already an infinite orbit. -/
theorem hasInfinite_firstRadius (h : Admissible m n) :
    HasInfinite m n (firstRadius m n) (closedUnion (firstRadius m n)) := by
  have hcl := closure_mono (show positiveRadii (HasInfinite m n) closedUnion ⊆
    {s | HasInfinite m n s (closedUnion s)} from fun _ hs ↦ hs.2)
    (csInf_mem_closure (first_nonempty h) bddBelow_positiveRadii)
  rwa [(isClosed_hasInfinite_closedUnion m n).closure_eq] at hcl

theorem one_lt_firstRadius (h : Admissible m n) : 1 < firstRadius m n := by
  obtain ⟨_, _, hp⟩ := hasInfinite_firstRadius h
  exact one_lt_of_infinite hp

/-- The mixed-order first threshold also gives a closed upper ray. -/
theorem hasInfinite_iff_firstRadius_le (h : Admissible m n) :
    HasInfinite m n r (closedUnion r) ↔ firstRadius m n ≤ r := by
  constructor
  · rintro ⟨p, hp, hi⟩
    exact csInf_le bddBelow_positiveRadii ⟨pos_of_infinite hi, p, hp, hi⟩
  · intro hr
    obtain ⟨p, hp, hi⟩ := hasInfinite_firstRadius h
    exact ⟨p, union_subset_union (closedBall_subset_closedBall hr)
      (closedBall_subset_closedBall hr) hp, hi.mono (orbit_mono m n hr hr p)⟩

/-- The group at a common closed radius is infinite exactly from the first orbit radius. -/
theorem infinite_GG_iff_firstRadius_le (h : Admissible m n) :
    Infinite (GG m n r r) ↔ firstRadius m n ≤ r :=
  hasInfinite_closedUnion_iff.symm.trans (hasInfinite_iff_firstRadius_le h)

/-- The first threshold works simultaneously for the open union and for the overlap. -/
theorem hasInfinite_domains_iff (h : Admissible m n) (D : Set ℂ)
    (hD : D = closedUnion r ∨ D = openUnion r ∨ D = overlap r) :
    HasInfinite m n r D ↔ firstRadius m n ≤ r := by
  rw [← hasInfinite_iff_firstRadius_le h]
  rcases hD with rfl | rfl | rfl
  · rfl
  · exact hasInfinite_openUnion_iff_closedUnion
  · exact hasInfinite_overlap_iff_closedUnion

/-- Throughout the gap, including the first threshold itself, an infinite orbit
coexists with uncountably many seeds of finite orbits in an open ball. -/
theorem coexistence_of_firstRadius_le_lt_superRadius (h : Admissible m n)
    (hl : firstRadius m n ≤ r) (hu : r < superRadius m n) :
    HasInfinite m n r (overlap r ∩ openUnion r) ∧ ∃ p : ℂ, ∃ ε > 0,
      ball p ε ⊆ {z ∈ openUnion r | (orbit m n r r z).Finite} ∧
      ¬ (ball p ε).Countable := by
  obtain ⟨p, _, hp⟩ := (hasInfinite_iff_firstRadius_le h).mpr hl
  obtain ⟨q, hq, hq'⟩ := exists_mem_overlap_openUnion hp
  refine ⟨⟨q, hq', by rwa [CriticalRadius.orbit_eq_of_mem hq]⟩, ?_⟩
  have hf : ∃ z ∈ openUnion r, (orbit m n r r z).Finite := by
    by_contra! hi
    exact hu.not_ge ((allInfinite_openUnion_iff h).mp ⟨⟨_, hq'.2⟩, hi⟩)
  obtain ⟨z, hz, hz'⟩ := hf
  have hopen : IsOpen {z ∈ openUnion r | (orbit m n r r z).Finite} := by
    have hi := (isClosed_setOf_infinite_orbit m n r).isOpen_compl
    simp only [Set.compl_ofPred, Set.not_infinite] at hi
    change IsOpen (openUnion r ∩ {z | (orbit m n r r z).Finite})
    exact (isOpen_ball.union isOpen_ball).inter hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z ⟨hz, hz'⟩
  refine ⟨z, ε, hε, hball, fun hc ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := (hc.dense_compl ℝ).inter_open_nonempty _ isOpen_ball
    (nonempty_ball.mpr hε)
  exact hx' hx

end TDCSG.Supercritical
