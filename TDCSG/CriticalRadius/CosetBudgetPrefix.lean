/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudgetLimit
public import TDCSG.CriticalRadius.CosetThreshold
import TDCSG.CriticalRadius.PrefixThresholdEquivalence
import TDCSG.CriticalRadius.FrameThreshold
import Mathlib.Data.Fintype.EquivFin

/-!
# Preserving the coset budget between prefixes and walks

With unrestricted subgroups admitting proper heights, arbitrarily long prefixes
at the enlarged radii and a walk at the limiting radius require the same budget.
The bounded coset threshold is attained exactly when a finite budget reaches the
critical radius.
-/

public section

namespace TDCSG.CriticalRadius

variable {n M : ℕ} {r : ℝ}

/-- At a fixed budget, finite prefixes at enlarged radii characterize the existence
of an infinite-range walk at the limiting radius. -/
theorem mem_cosetBudgetRadii_iff_forall_hasBoundedCosetSwitchPrefix (hn : n ≠ 0) :
    r ∈ cosetBudgetRadii n M (fun _ ↦ True) ↔
      ∀ m : ℕ, HasBoundedCosetSwitchPrefix n M m (r + 1 / ((m : ℝ) + 1)) := by
  classical
  constructor
  · rintro ⟨A, H, h, hA, -, hproper, hr⟩ m
    obtain ⟨p, a, c, l, hinj, hcenter, hactive, hstep, hcover⟩ :=
      exists_injective_walk_of_mem_cosetWalkRadii hn hr
    obtain ⟨e⟩ : Nonempty (↥A ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_coe, Fintype.card_fin] using hA)
    refine ⟨p, a, c, fun i ↦ e (l i), H, h, Function.extend e Subtype.val (fun _ ↦ 0),
      hproper, hinj.injOn, fun i _ ↦ hcenter i, fun i _ ↦ ?_, fun i _ ↦ hstep i, fun i _ ↦ ?_⟩
    · exact (hactive i).trans (le_add_of_nonneg_right (by positivity))
    · rw [e.injective.extend_apply]
      exact hcover i
  · intro hprefix
    obtain ⟨p, a, c, l, H, h, b, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
      exists_infinite_switch_walk_of_bounded_coset_prefixes hn hprefix
    refine ⟨Finset.univ.image b, H, h, ?_, trivial, hproper, p, a, c, hinf,
      fun i ↦ ?_, hcenter, hactive, hstep⟩
    · exact Finset.card_image_le.trans (by simp)
    · exact ⟨b (l i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ⟨_, hcover i⟩,
        (add_sub_cancel ..).symm⟩

/-- The union of all unrestricted budgets is exactly the bounded prefix threshold set. -/
theorem exists_mem_cosetBudgetRadii_iff_mem_boundedCosetRadii :
    (∃ M, r ∈ cosetBudgetRadii n M (fun _ ↦ True)) ↔ r ∈ boundedCosetRadii n := by
  constructor
  · rintro ⟨M, hr⟩
    have hn := infiniteRadii_nonempty_of_cosetBudgetRadii_nonempty ⟨r, hr⟩
    exact ⟨M, (mem_cosetBudgetRadii_iff_forall_hasBoundedCosetSwitchPrefix
      (order_ne_zero_of_nonempty hn)).mp hr⟩
  · intro hr
    obtain ⟨p, a, c, A, H, h, hproper, -, hinf, hcenter, hactive, hstep, hcover⟩ :=
      mem_boundedCosetRadii_iff_exists_injective_switch_walk_with_finite_coset_cover.mp hr
    refine ⟨A.card, A, H, h, le_rfl, trivial, hproper, p, a, c, hinf,
      fun i ↦ ?_, hcenter, hactive, hstep⟩
    obtain ⟨b, hb, hz⟩ := hcover i
    exact ⟨b, hb, ⟨_, hz⟩, (add_sub_cancel ..).symm⟩

/-- A finite budget reaches the critical radius precisely when the bounded prefix
threshold set contains it. -/
theorem exists_isLeast_cosetBudgetRadii_iff_mem_boundedCosetRadii :
    (∃ M, IsLeast (cosetBudgetRadii n M (fun _ ↦ True)) (criticalRadius n)) ↔
      criticalRadius n ∈ boundedCosetRadii n := by
  rw [← exists_mem_cosetBudgetRadii_iff_mem_boundedCosetRadii]
  refine ⟨fun ⟨M, h⟩ ↦ ⟨M, h.1⟩, ?_⟩
  rintro ⟨M, hr⟩
  have hne : (cosetBudgetRadii n M (fun _ ↦ True)).Nonempty := ⟨_, hr⟩
  exact ⟨M, hr, fun _ hs ↦ (criticalRadius_le_sInf_cosetBudgetRadii hne).trans
    (csInf_le (bddBelow_cosetBudgetRadii ..) hs)⟩

end TDCSG.CriticalRadius

end
