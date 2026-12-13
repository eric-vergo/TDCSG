/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameQuotient
public import TDCSG.CriticalRadius.OrbitChain
public import TDCSG.CriticalRadius.OrbitQuotient
import Mathlib.Topology.Connected.Clopen
import TDCSG.CriticalRadius.MinimalStrict

/-!
# Orbit closure and chain equivalence at the critical radius

At the critical radius, relatively clopen orbit-invariant sets separate any two seeds
for which reachability in the orbit closure fails at a larger radius. Together with
the chain criterion, this identifies the limit of the orbit closures as the radius
decreases.
-/

@[expose] public section

open Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {x y : ℂ}

/-- Every larger-radius orbit closure contains the second seed precisely when
every relatively clopen orbit-invariant set containing the first seed contains it. -/
theorem forall_gt_mem_closure_orbit_iff_forall_isCompact_invariant
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hy : (orbit n n (criticalRadius n) (criticalRadius n) y).Infinite) :
    (∀ s > criticalRadius n, y ∈ closure (orbit n n s s x)) ↔
      ∀ U : Set ℂ, IsCompact U →
        IsCompact ({z : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite} \ U) →
        (∀ z ∈ U, orbit n n (criticalRadius n) (criticalRadius n) z ⊆ U) →
        x ∈ U → y ∈ U := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := exists_factor_frameChain_of_forall_gt_mem_closure_orbit hx h
    exact (forall_pos_exists_frameChain_iff_forall_isCompact_invariant hx).1
      (fun ε hε ↦ ⟨α, hα ε hε⟩)
  · intro h s hs
    by_contra hyc
    obtain ⟨U, hU, hV, hxU, hyU, hinv⟩ :=
      exists_clopen_separator_of_not_mem_closure_orbit hs hx hy hyc
    exact hyU (h U hU hV hinv hxU)

/-- Orbit closure membership at every larger radius is equivalent to reachability by
arbitrarily fine chains at the critical radius. -/
theorem forall_gt_mem_closure_orbit_iff_forall_pos_exists_frameChain
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hy : (orbit n n (criticalRadius n) (criticalRadius n) y).Infinite) :
    (∀ s > criticalRadius n, y ∈ closure (orbit n n s s x)) ↔
      ∀ ε > 0, ∃ α, FrameChain n (criticalRadius n) ε x y α := by
  exact (forall_gt_mem_closure_orbit_iff_forall_isCompact_invariant hx hy).trans
    (forall_pos_exists_frameChain_iff_forall_isCompact_invariant hx).symm

/-- At the critical radius, the equivalence of larger-radius orbit limits and
arbitrarily fine chains also holds with a prescribed linear factor. -/
theorem forall_gt_mem_closure_frameEndpoints_iff_forall_pos_frameChain {α : ℂ}
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hy : (orbit n n (criticalRadius n) (criticalRadius n) y).Infinite) :
    (∀ t > criticalRadius n, y ∈ closure (frameEndpoints n t x α)) ↔
      ∀ ε > 0, FrameChain n (criticalRadius n) ε x y α :=
  ⟨fun h _ ↦ frameChain_of_forall_gt_mem_closure_frameEndpoints hx hy h,
    fun h _ ↦ mem_closure_frameEndpoints_of_forall_pos_frameChain h⟩

/-- The limit of the orbit closures as the radius decreases to the critical radius
is the intersection of all positive-jump-bound chain classes. -/
theorem iInter_closure_orbit_eq_iInter_exists_frameChain
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite) :
    (⋂ s > criticalRadius n, closure (orbit n n s s x)) =
      ⋂ ε > (0 : ℝ), {y : ℂ | ∃ α, FrameChain n (criticalRadius n) ε x y α} := by
  ext y
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h ε hε
    obtain ⟨α, hα⟩ := exists_factor_frameChain_of_forall_gt_mem_closure_orbit hx h
    exact ⟨α, hα ε hε⟩
  · intro h
    obtain ⟨α, hα⟩ := h 1 zero_lt_one
    exact (forall_gt_mem_closure_orbit_iff_forall_pos_exists_frameChain
      hx hα.infinite_right).2 h

/-- The limit of the orbit closures as the radius decreases to the critical radius
is the intersection of all relatively clopen orbit-invariant sets containing the seed. -/
theorem iInter_closure_orbit_eq_sInter_isCompact_invariant
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite) :
    (⋂ s > criticalRadius n, closure (orbit n n s s x)) =
      ⋂₀ {U : Set ℂ |
        U ⊆ {z | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite} ∧
        IsCompact U ∧
        IsCompact ({z | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite} \ U) ∧
        (∀ z ∈ U, orbit n n (criticalRadius n) (criticalRadius n) z ⊆ U) ∧ x ∈ U} := by
  let X := {z : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite}
  ext y
  simp only [mem_iInter, mem_sInter, mem_ofPred_eq]
  constructor
  · intro h U hU
    exact (forall_gt_mem_closure_orbit_iff_forall_isCompact_invariant hx
      (infinite_orbit_of_forall_gt_mem_closure_orbit hx h)).1 h U hU.2.1
      hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2
  · intro h
    have hX : IsCompact X := isCompact_setOf_infinite_orbit n _
    have hinv : ∀ z ∈ X, orbit n n (criticalRadius n) (criticalRadius n) z ⊆ X :=
      fun z hz w hw ↦ by simpa only [X, mem_ofPred_eq, orbit_eq_of_mem hw] using hz
    have hy : y ∈ X := h X ⟨Subset.rfl, hX, (by
      change IsCompact (X \ X)
      rw [sdiff_self]
      exact isCompact_empty), hinv, hx⟩
    apply (forall_gt_mem_closure_orbit_iff_forall_isCompact_invariant hx hy).2
    intro U hU hV hUinv hxU
    refine (h (U ∩ X) ⟨inter_subset_right, hU.inter_right hX.isClosed, ?_, ?_, hxU, hx⟩).1
    · change IsCompact (X \ (U ∩ X))
      rwa [sdiff_inter_self_eq_sdiff]
    · exact fun z hz w hw ↦ ⟨hUinv z hz.1 hw, hinv z hz.2 hw⟩

/-- Every point of a preconnected set of infinite-orbit critical seeds is in the closure
of the orbit of every other point at every larger radius. -/
theorem _root_.IsPreconnected.mem_closure_orbit_of_infinite_at_criticalRadius
    {S : Set ℂ} (hS : IsPreconnected S)
    (hSinf : ∀ z ∈ S, (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite)
    (hx : x ∈ S) (hy : y ∈ S) {s : ℝ} (hs : criticalRadius n < s) :
    y ∈ closure (orbit n n s s x) := by
  let X := {z : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite}
  refine (forall_gt_mem_closure_orbit_iff_forall_isCompact_invariant
    (hSinf x hx) (hSinf y hy)).2 ?_ s hs
  intro U hU hV _ hxU
  have hcover : S ⊆ U ∪ (X \ U) := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · exact Or.inr ⟨hSinf z hz, hzU⟩
  have hdis : S ∩ (U ∩ (X \ U)) = ∅ := by
    rw [(disjoint_sdiff_right : Disjoint U (X \ U)).inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS U (X \ U)
      hU.isClosed hV.isClosed hcover hdis with hsub | hsub
  · exact hsub hy
  · exact False.elim ((hsub hx).2 hxU)

end TDCSG.CriticalRadius

end
