/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudgetAttainment
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.FixedCosetWalk
import TDCSG.CriticalRadius.FrameThreshold
import TDCSG.CriticalRadius.SplitTriangle

/-!
# Convergence as the number of cosets grows

For a nonempty family of infinite-group radii, convergence of the budget infima to the
critical radius is equivalent to the existence of finite covers at all larger radii.
One subgroup with a proper height suffices for all those covers. The representatives
can vary and their number can grow. The infimum of an empty budget is zero.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n M : ℕ} {P : AddSubgroup ℂ → Prop}

/-- If no group at this order is infinite, every coset budget is empty. -/
theorem cosetBudgetRadii_eq_empty_of_not_nonempty (hn : ¬(infiniteRadii n).Nonempty)
    (M : ℕ) (P : AddSubgroup ℂ → Prop) : cosetBudgetRadii n M P = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro hne
  by_cases hn₀ : n = 0
  · obtain ⟨r, A, H, _, -, -, -, hr⟩ := hne
    rw [hn₀, cosetWalkRadii_zero_order] at hr
    exact hr
  exact hn (hne.mono (cosetBudgetRadii_subset_infiniteRadii hn₀))

/-- A nonempty budget guarantees an infinite group at some radius. -/
theorem infiniteRadii_nonempty_of_cosetBudgetRadii_nonempty
    (hne : (cosetBudgetRadii n M P).Nonempty) : (infiniteRadii n).Nonempty := by
  by_contra he
  rw [cosetBudgetRadii_eq_empty_of_not_nonempty he] at hne
  exact not_nonempty_empty hne

/-- Every nonempty budget has infimum at least the critical radius. -/
theorem criticalRadius_le_sInf_cosetBudgetRadii (hne : (cosetBudgetRadii n M P).Nonempty) :
    criticalRadius n ≤ sInf (cosetBudgetRadii n M P) := by
  have hn := infiniteRadii_nonempty_of_cosetBudgetRadii_nonempty hne
  exact csInf_le_csInf (bddBelow_infiniteRadii n) hne
    (cosetBudgetRadii_subset_infiniteRadii (order_ne_zero_of_nonempty hn))

/-- If a finite budget suffices at each larger radius, all sufficiently large budgets
are nonempty. -/
theorem eventually_nonempty_cosetBudgetRadii_of_forall_gt
    (h : ∀ r > criticalRadius n, ∃ M, r ∈ cosetBudgetRadii n M P) :
    ∀ᶠ M in atTop, (cosetBudgetRadii n M P).Nonempty := by
  obtain ⟨r, hr⟩ := exists_gt (criticalRadius n)
  obtain ⟨M, hM⟩ := h r hr
  filter_upwards [eventually_ge_atTop M] with N hN
  exact ⟨r, monotone_cosetBudgetRadii n P hN hM⟩

/-- Covers at every larger radius force convergence, with no assumption on the
budgets that precede the first nonempty one. -/
theorem tendsto_sInf_cosetBudgetRadii_of_forall_gt
    (h : ∀ r > criticalRadius n, ∃ M, r ∈ cosetBudgetRadii n M P) :
    Tendsto (fun M ↦ sInf (cosetBudgetRadii n M P)) atTop (𝓝 (criticalRadius n)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [eventually_nonempty_cosetBudgetRadii_of_forall_gt h] with M hM
    exact hr.trans_le (criticalRadius_le_sInf_cosetBudgetRadii hM)
  · intro r hr
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    obtain ⟨M, hM⟩ := h s hs
    filter_upwards [eventually_ge_atTop M] with N hN
    exact (csInf_le (bddBelow_cosetBudgetRadii ..) (monotone_cosetBudgetRadii n P hN hM)).trans_lt
      hsr

/-- For a group that is infinite at some radius, a subgroup restriction gives the correct
limit exactly when it admits finite covers at all larger radii. -/
theorem tendsto_sInf_cosetBudgetRadii_iff (hn : (infiniteRadii n).Nonempty)
    (P : AddSubgroup ℂ → Prop) :
    Tendsto (fun M ↦ sInf (cosetBudgetRadii n M P)) atTop (𝓝 (criticalRadius n)) ↔
      ∀ r > criticalRadius n, ∃ M, r ∈ cosetBudgetRadii n M P := by
  refine ⟨?_, tendsto_sInf_cosetBudgetRadii_of_forall_gt⟩
  intro h r hr
  have hpos : 0 < criticalRadius n := zero_lt_one.trans_le (one_le_criticalRadius hn)
  obtain ⟨M, hM, hlt⟩ :=
    ((h.eventually_const_lt hpos).and (h.eventually_lt_const hr)).exists
  have hne : (cosetBudgetRadii n M P).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty] at hM
    exact lt_irrefl _ hM
  exact ⟨M, mem_cosetBudgetRadii_of_le hlt.le
    (isLeast_sInf_cosetBudgetRadii (order_ne_zero_of_nonempty hn) hne).1⟩

/-- A single subgroup with proper height admits finite budgets at every radius above
the attained critical radius. -/
theorem exists_fixed_subgroup_forall_gt_mem_cosetBudgetRadii (hn : (infiniteRadii n).Nonempty) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      ∀ r > criticalRadius n, ∃ M, r ∈ cosetBudgetRadii n M (· = H) := by
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius hn
  obtain ⟨H, h, hproper, ⟨c, hc⟩, hall⟩ :=
    (infinite_orbit_iff_exists_fixed_coset_switch_ray (order_ne_zero_of_nonempty hn)).mp hp
  refine ⟨H, h, hproper, fun r hr ↦ ?_⟩
  obtain ⟨a, b, A, -, -, hray, hcover⟩ := hall r hr c (hc.trans hr.le)
  refine ⟨A.card, A, H, h, le_rfl, rfl, hproper, p, a, b, hray.infinite_range_pulledBack,
    fun i ↦ ?_, hray.center, hray.active, hray.step⟩
  obtain ⟨x, hx, hz⟩ := hcover i
  exact ⟨x, hx, ⟨_, hz⟩, (add_sub_cancel ..).symm⟩

/-- One subgroup with a proper height suffices for a sequence of eventually nonempty
budgets with infima tending to the critical radius. -/
theorem exists_tendsto_sInf_cosetBudgetRadii_fixed (hn : (infiniteRadii n).Nonempty) :
    ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      (∀ᶠ M in atTop, (cosetBudgetRadii n M (· = H)).Nonempty) ∧
      Tendsto (fun M ↦ sInf (cosetBudgetRadii n M (· = H))) atTop (𝓝 (criticalRadius n)) := by
  obtain ⟨H, h, hproper, hall⟩ := exists_fixed_subgroup_forall_gt_mem_cosetBudgetRadii hn
  exact ⟨H, h, hproper, eventually_nonempty_cosetBudgetRadii_of_forall_gt hall,
    tendsto_sInf_cosetBudgetRadii_of_forall_gt hall⟩

/-- Each larger radius admits a finite budget without a restriction on the subgroup. -/
theorem exists_mem_cosetBudgetRadii_of_criticalRadius_lt (hn : (infiniteRadii n).Nonempty)
    {r : ℝ} (hr : criticalRadius n < r) :
    ∃ M, r ∈ cosetBudgetRadii n M (fun _ ↦ True) := by
  obtain ⟨_, _, -, hall⟩ := exists_fixed_subgroup_forall_gt_mem_cosetBudgetRadii hn
  obtain ⟨M, hM⟩ := hall r hr
  exact ⟨M, cosetBudgetRadii_mono_predicate (fun _ _ ↦ trivial) hM⟩

/-- With unrestricted subgroups, all sufficiently large budgets admit walks whenever
some group at this order is infinite. -/
theorem eventually_nonempty_cosetBudgetRadii (hn : (infiniteRadii n).Nonempty) :
    ∀ᶠ M in atTop, (cosetBudgetRadii n M (fun _ ↦ True)).Nonempty :=
  eventually_nonempty_cosetBudgetRadii_of_forall_gt fun _ ↦
    exists_mem_cosetBudgetRadii_of_criticalRadius_lt hn

/-- At every order, increasing the number of allowed cosets recovers the critical radius
in the limit. When every group is finite all the infima are zero. -/
theorem tendsto_sInf_cosetBudgetRadii (n : ℕ) :
    Tendsto (fun M ↦ sInf (cosetBudgetRadii n M fun _ ↦ True)) atTop (𝓝 (criticalRadius n)) := by
  by_cases hn : (infiniteRadii n).Nonempty
  · exact tendsto_sInf_cosetBudgetRadii_of_forall_gt fun _ ↦
      exists_mem_cosetBudgetRadii_of_criticalRadius_lt hn
  · simp only [cosetBudgetRadii_eq_empty_of_not_nonempty hn,
      criticalRadius_eq_zero_of_not_nonempty hn, Real.sInf_empty]
    exact tendsto_const_nhds

end TDCSG.CriticalRadius

end
