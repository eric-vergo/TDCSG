/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundaryFreeOrbit
public import TDCSG.CriticalRadius.CosetWalk
public import TDCSG.CriticalRadius.HomotheticContacts
import TDCSG.CriticalRadius.LineField
import TDCSG.CriticalRadius.SwitchWalk

/-!
# Critical-radius algebraicity from finite homothetic covers

A finite homothetic cover of the offsets of an infinite switch walk at the critical
radius forces the translated center and the squared critical radius to lie in the
rotation field. Uncountably many physical seeds force all infinite switch walks starting
in that field to fail the cover condition.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius

/-- If an infinite switch walk at the critical radius has a finite homothetic cover of
its offsets, its phase relative to the initial center and its squared radius lie in the
rotation field. The radius is the norm of a field element and is algebraic over the rationals. -/
theorem criticalRadius_properties_of_homothetic_cover {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hcover : HasHomotheticCover (range fun i ↦ a i - a 0)) :
    p - a 0 ∈ cyclotomicField n ∧
      (∃ z ∈ cyclotomicField n, ‖z‖ = criticalRadius n) ∧
      (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n ∧
      IsAlgebraic ℚ (criticalRadius n) := by
  let S := range fun i ↦ a i - a 0
  have ha (i : ℕ) : a i - a 0 ∈ twiceRotationRing n := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      have hdiff :=
        CosetWalk.sub_mem_twiceRotationRing_of_switch hn (hcenter i) (hcenter (i + 1)) hk
      simpa only [sub_add_sub_cancel] using add_mem hdiff ih
  have hS : S ⊆ cyclotomicField n := by
    rintro _ ⟨i, rfl⟩
    exact mem_cyclotomicField_of_mem_twiceRotationRing (ha i)
  have hinfinite (q : ℂ) {s : ℝ} (hq : ∀ i, dist q (a i) ≤ s) : Infinite (GG n n s s) :=
    (infinite_GG_iff_exists_infinite_switch_walk hn).2 ⟨q, a, c, hinf, hcenter, hq, hstep⟩
  have hr : 0 < criticalRadius n := zero_lt_one.trans_le
    (one_le_of_mem_infiniteRadii (mem_infiniteRadii.2 (hinfinite p hactive)))
  have hsub : closure S ⊆ closedBall (p - a 0) (criticalRadius n) := by
    apply closure_minimal _ isClosed_closedBall
    rintro _ ⟨i, rfl⟩
    rw [mem_closedBall, dist_comm, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hactive i
  have hleast : IsLeast {s : ℝ | ∃ q : ℂ, closure S ⊆ closedBall q s} (criticalRadius n) := by
    refine ⟨⟨p - a 0, hsub⟩, ?_⟩
    rintro s ⟨q, hq⟩
    apply criticalRadius_le (hinfinite (q + a 0) ?_)
    intro i
    have hi : a i - a 0 ∈ S := mem_range_self i
    rw [dist_eq_norm, show q + a 0 - a i = q - (a i - a 0) by ring, ← dist_eq_norm, dist_comm]
    exact mem_closedBall.1 (hq (subset_closure hi))
  have hconj : ∀ ⦃z⦄, z ∈ cyclotomicField n → conj z ∈ cyclotomicField n :=
    fun _ hz ↦ conj_mem_cyclotomicField hz
  obtain ⟨hp, z, hz, hzNorm⟩ :=
    hcover.center_mem_and_exists_norm_eq_of_isLeast_enclosing_radius hS hconj hr hsub hleast
  refine ⟨hp, ⟨z, hz, hzNorm⟩, ?_, ?_⟩
  · rw [← hzNorm]
    exact ofReal_norm_sq_mem hconj hz
  · rw [← hzNorm, ← dist_zero_right]
    exact isAlgebraic_dist (isAlgebraic_of_mem_cyclotomicField hz) isAlgebraic_zero

/-- At the critical radius, a seed outside the rotation field and an initial centre in the
field preclude a finite homothetic cover of the offsets of an infinite switch walk. -/
theorem not_hasHomotheticCover_of_notMem_cyclotomicField {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} (hp : p ∉ cyclotomicField n) {a c : ℕ → ℂ} (ha : a 0 ∈ cyclotomicField n)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ¬ HasHomotheticCover (range fun i ↦ a i - a 0) := by
  intro hcover
  apply hp
  simpa only [sub_add_cancel] using
    (cyclotomicField n).add_mem
      (criticalRadius_properties_of_homothetic_cover hn hinf hcenter hactive hstep hcover).1 ha

/-- Uncountably many seeds at the critical radius have an infinite boundary-free orbit and
admit an infinite normalized switch walk starting at a physical centre in the rotation field.
Every infinite switch walk at such a seed whose initial centre lies in the field fails the finite
homothetic cover condition. -/
theorem uncountable_infinite_switch_walk_criticalRadius_not_hasHomotheticCover {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) :
    ¬ {p : ℂ |
      (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
      Disjoint (orbit n n (criticalRadius n) (criticalRadius n) p)
        (diskBoundary (criticalRadius n)) ∧
      (∃ a c : ℕ → ℂ, a 0 = c 0 ∧ a 0 ∈ cyclotomicField n ∧ (range a).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
        (∀ i, dist p (a i) ≤ criticalRadius n) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        ∀ i, c (i + 1) ≠ c i) ∧
      ∀ a c : ℕ → ℂ, a 0 ∈ cyclotomicField n → (range a).Infinite →
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) →
        (∀ i, dist p (a i) ≤ criticalRadius n) →
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) →
        ¬ HasHomotheticCover (range fun i ↦ a i - a 0)}.Countable := by
  intro hS
  have hK : (cyclotomicField n : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono fun _ hp ↦ isAlgebraic_of_mem_cyclotomicField hp
  have hGG := mem_infiniteRadii.1 (criticalRadius_mem_infiniteRadii hn)
  have hn₀ := order_ne_zero_of_nonempty hn
  refine uncountable_infinite_orbit_disjoint_diskBoundary hGG
    ((hS.union hK).mono fun p hp ↦ ?_)
  by_cases hpK : p ∈ cyclotomicField n
  · exact Or.inr hpK
  · refine Or.inl ⟨hp.1, hp.2, ?_, fun _ _ ha hinf hc hactive hstep ↦
      not_hasHomotheticCover_of_notMem_cyclotomicField hn₀ hpK ha hinf hc hactive hstep⟩
    obtain ⟨a, c, ha₀, hinf, hc, hactive, hstep, hswitch⟩ :=
      exists_infinite_switch_walk_of_infinite_orbit hn₀ hp.1
    refine ⟨a, c, ha₀, ?_, hinf, hc, hactive, hstep, hswitch⟩
    rw [ha₀]
    rcases mem_insert_iff.1 (hc 0) with h | h
    · rw [h, leftCenter]
      exact neg_mem (one_mem _)
    · rw [mem_singleton_iff.1 h, rightCenter]
      exact one_mem _

end TDCSG.CriticalRadius

end
