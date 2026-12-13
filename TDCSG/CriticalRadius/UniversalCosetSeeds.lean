/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.UniformCosetWalk
import Mathlib.Algebra.Module.Submodule.Union
import TDCSG.CriticalRadius.UniversalCosetWalk

/-!
# One seed realizing all admissible covering subgroups

Suppose each subgroup supporting a coset ray somewhere supports rays at every radius
above a threshold. The finite seed list and the impossibility of covering a rational vector
space by finitely many proper subspaces give one seed at the threshold whose stable spaces
at all larger radii are the full rotation field.
-/

@[expose] public section

open Complex Set Submodule

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)

variable {n : ℕ} {r : ℝ}

/-- To obtain the entire field at a single seed for all enlarged radii, it suffices that
each nonzero field element occurs in the stable space of some infinite seed at each
enlarged radius. Both the seed and its orbit may depend on the element and radius. -/
theorem exists_forall_gt_stableShiftSpace_eq_cyclotomicField_iff (hn : n ≠ 0) :
    (∃ p : ℂ, (orbit n n r r p).Infinite ∧
      ∀ s > r, stableShiftSpace n s p = (cyclotomicField n).toSubalgebra.toSubmodule) ↔
    ∀ x ∈ cyclotomicField n, x ≠ (0 : ℂ) → ∀ s > r,
      ∃ q : ℂ, (orbit n n s s q).Infinite ∧ x ∈ stableShiftSpace n s q := by
  constructor
  · rintro ⟨p, hp, heq⟩ x hx - s hs
    exact ⟨p, hp.mono (orbit_mono n n hs.le hs.le p), (heq s hs).symm ▸ hx⟩
  intro h
  obtain ⟨t, ht, S, hS, hle⟩ := exists_gt_finset_forall_stableShiftSpace_le n r
  let K := (cyclotomicField n).toSubalgebra.toSubmodule
  let V (p : S) := ⨅ s : Ioi r, stableShiftSpace n s p
  have hfull : ∃ p : S, K ≤ V p := by
    by_contra! hproper
    obtain ⟨x, hx⟩ := exists_forall_notMem_of_forall_ne_top
      (fun p : S ↦ (V p).comap K.subtype) fun p ↦
        mt comap_subtype_eq_top.mp (hproper p)
    have hx₀ : (x : ℂ) ≠ 0 := by
      intro hzero
      obtain ⟨q, hq, -⟩ := h 1 (one_mem _) one_ne_zero t ht
      obtain ⟨p, hp, -⟩ := hle q hq
      apply hx ⟨p, hp⟩
      rw [show x = 0 from Subtype.ext hzero]
      exact zero_mem _
    obtain ⟨q, hq, hxq⟩ := h x x.2 hx₀ t ht
    obtain ⟨p, hp, hsub⟩ := hle q hq
    exact hx ⟨p, hp⟩ ((mem_iInf _).mpr fun s ↦ hsub s s.2 hxq)
  obtain ⟨p, hp⟩ := hfull
  exact ⟨p, hS p p.2, fun s hs ↦ le_antisymm (stableShiftSpace_le_cyclotomicField hn)
    (hp.trans (iInf_le _ (⟨s, hs⟩ : Ioi r)))⟩

/-- If every subgroup admitting some ray at this order admits a ray at every larger radius,
one infinite seed realizes the full stable space throughout that interval. The converse
holds even with this seed fixed. -/
theorem forall_hasCosetSwitchRay_iff_exists_forall_gt_stableShiftSpace_eq_cyclotomicField
    (hn : (infiniteRadii n).Nonempty) :
    (∀ H : AddSubgroup ℂ, (∃ (t : ℝ) (q b : ℂ), HasCosetSwitchRay n t q b H) →
      ∀ s > r, ∃ q b : ℂ, HasCosetSwitchRay n s q b H) ↔
    ∃ p : ℂ, (orbit n n r r p).Infinite ∧
      ∀ s > r, stableShiftSpace n s p = (cyclotomicField n).toSubalgebra.toSubmodule := by
  have hn₀ := order_ne_zero_of_nonempty hn
  constructor
  · intro h
    apply (exists_forall_gt_stableShiftSpace_eq_cyclotomicField_iff hn₀).mpr
    intro x hx hx₀ s hs
    obtain ⟨y, t, p, c, hray⟩ :=
      exists_hasCosetSwitchRay_pair_of_mem_cyclotomicField hn hx hx₀
    obtain ⟨q, b, hq⟩ := h _ ⟨t, p, c, hray⟩ s hs
    exact ⟨q, hq.infinite_orbit, mem_stableShiftSpace_of_hasCosetSwitchRay_pair hn₀ hq⟩
  · rintro ⟨p, -, hfull⟩ H hH s hs
    obtain ⟨c, hc⟩ :=
      (forall_gt_stableShiftSpace_eq_cyclotomicField_iff hn).mp hfull H hH s hs
    exact ⟨p, c, hc⟩

/-- If all subgroups that ever support rays do so above `r`, they all work with the same
seed and initial centre at every radius above `r`. -/
theorem exists_forall_hasCosetSwitchRay (hn : (infiniteRadii n).Nonempty)
    (h : ∀ H : AddSubgroup ℂ, (∃ (t : ℝ) (q b : ℂ), HasCosetSwitchRay n t q b H) →
      ∀ s > r, ∃ q b : ℂ, HasCosetSwitchRay n s q b H) :
    ∃ (p : ℂ) (c : DiskCenter), (orbit n n r r p).Infinite ∧ dist p (c : ℂ) ≤ r ∧
      ∀ H : AddSubgroup ℂ, (∃ (t : ℝ) (q b : ℂ), HasCosetSwitchRay n t q b H) →
        ∀ s > r, HasCosetSwitchRay n s p c H := by
  obtain ⟨p, hp, heq⟩ :=
    (forall_hasCosetSwitchRay_iff_exists_forall_gt_stableShiftSpace_eq_cyclotomicField hn).mp h
  obtain ⟨c, hc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit hp
  refine ⟨p, c, hp, hc, ?_⟩
  rintro H ⟨t, q, b, hray⟩ s hs
  obtain ⟨u, hru, hus⟩ := exists_between hs
  exact hray.of_stableShiftSpace_eq_cyclotomicField (order_ne_zero_of_nonempty hn)
    hus (heq u hru) (hc.trans hs.le)

end TDCSG.CriticalRadius

end
