/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundedCosets
import Mathlib.Data.Fintype.EquivFin
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.SevenUpper
import TDCSG.CriticalRadius.SupercriticalCosets

/-!
# The threshold for bounded coset prefixes

A fixed coset bound suffices for prefixes of every length above the critical radius.
At the critical radius such a bound implies algebraicity. At the order-seven candidate,
a fixed coset bound works by the strict upper bound in `SevenClosePair`. The
specialization appears in `SevenConsequences`.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- The radii admitting injective switch prefixes of all lengths with a uniform coset bound
at the enlarged radii `r + 1 / (m + 1)`. -/
def boundedCosetRadii (n : ℕ) : Set ℝ :=
  {r | ∃ M : ℕ, ∀ m : ℕ, HasBoundedCosetSwitchPrefix n M m (r + 1 / ((m : ℝ) + 1))}

/-- An injective switch walk covered by finitely many cosets of a subgroup with a proper
integer height gives bounded coset prefixes at its radius. -/
theorem mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover {n : ℕ}
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} (hinj : Function.Injective (fun i ↦ (a i, c i)))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hcover : ∀ i, ∃ b ∈ A, a i - b ∈ H) : r ∈ boundedCosetRadii n := by
  classical
  choose b hb hbH using hcover
  let e := Fintype.equivFin ↥A
  refine ⟨Fintype.card ↥A, fun m ↦
    ⟨p, a, c, fun i ↦ e ⟨b i, hb i⟩, H, h, fun i ↦ (e.symm i : ↥A),
      hproper, hinj.injOn, fun i _ ↦ hcenter i, fun i _ ↦ ?_, fun i _ ↦ hstep i,
      fun i _ ↦ ?_⟩⟩
  · exact (hactive i).trans (le_add_of_nonneg_right (by positivity))
  · simpa only [Equiv.symm_apply_apply] using hbH i

/-- Above the critical radius a single finite coset bound works for every prefix length. -/
theorem Ioi_criticalRadius_subset_boundedCosetRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    Ioi (criticalRadius n) ⊆ boundedCosetRadii n := by
  intro r hr
  obtain ⟨p, a, c, A, H, h, hproper, _, hinj, _, hcenter, hactive, hstep, _, hcover⟩ :=
    exists_infinite_switch_walk_with_finite_coset_cover_of_criticalRadius_lt hn (mem_Ioi.1 hr)
  exact mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover
    A H h hproper hinj hcenter hactive hstep hcover

/-- A uniform coset bound for arbitrarily long prefixes forces the radius to be at least
the critical radius. -/
theorem boundedCosetRadii_subset_Ici_criticalRadius {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    boundedCosetRadii n ⊆ Ici (criticalRadius n) := by
  rintro r ⟨M, hprefix⟩
  have hn₀ := order_ne_zero_of_nonempty hn
  obtain ⟨p, a, c, _, _, _, _, _, hinf, hcenter, hactive, hstep, _⟩ :=
    exists_infinite_switch_walk_of_bounded_coset_prefixes hn₀ hprefix
  exact criticalRadius_le ((infinite_GG_iff_exists_infinite_switch_walk hn₀).2
    ⟨p, a, c, hinf, hcenter, hactive, hstep⟩)

/-- The infimum of the radii with bounded coset prefixes is the critical radius. -/
theorem criticalRadius_eq_sInf_boundedCosetRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n = sInf (boundedCosetRadii n) := by
  have hne : (Ioi (criticalRadius n)).Nonempty := nonempty_Ioi
  have hsub := Ioi_criticalRadius_subset_boundedCosetRadii hn
  have hlower := boundedCosetRadii_subset_Ici_criticalRadius hn
  apply le_antisymm
  · exact le_csInf (hne.mono hsub) fun _ hr ↦ hlower hr
  · calc
      sInf (boundedCosetRadii n) ≤ sInf (Ioi (criticalRadius n)) :=
        csInf_le_csInf ⟨criticalRadius n, fun _ hr ↦ hlower hr⟩ hne hsub
      _ = criticalRadius n := csInf_Ioi

/-- If the bounded coset threshold is attained, it is algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_of_mem_boundedCosetRadii {n : ℕ}
    (h : criticalRadius n ∈ boundedCosetRadii n) : IsAlgebraic ℚ (criticalRadius n) := by
  by_cases hn : (infiniteRadii n).Nonempty
  · obtain ⟨M, hprefix⟩ := h
    exact isAlgebraic_criticalRadius_of_bounded_coset_prefixes
      (order_ne_zero_of_nonempty hn) hprefix
  · exact isAlgebraic_criticalRadius_of_not_nonempty hn

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open CriticalRadius

/-- The candidate is the order-seven critical radius exactly when each coset bound fails
at some finite prefix length at the corresponding enlarged radius. -/
theorem criticalRadius_eq_candidate_iff_forall_exists_not_bounded_coset_switch_prefix :
    criticalRadius 7 = candidate ↔
      ∀ M : ℕ, ∃ m : ℕ, ¬ HasBoundedCosetSwitchPrefix 7 M m (candidate + 1 / ((m : ℝ) + 1)) := by
  refine ⟨exists_not_bounded_coset_switch_prefix_of_criticalRadius_eq_candidate, fun h ↦ ?_⟩
  apply le_antisymm criticalRadius_le_candidate
  by_contra! hlt
  have hn : (infiniteRadii 7).Nonempty := ⟨candidate, infinite_GG_candidate⟩
  obtain ⟨M, hprefix⟩ : candidate ∈ boundedCosetRadii 7 :=
    Ioi_criticalRadius_subset_boundedCosetRadii hn (mem_Ioi.2 hlt)
  obtain ⟨m, hm⟩ := h M
  exact hm (hprefix m)

end TDCSG.Seven

end
