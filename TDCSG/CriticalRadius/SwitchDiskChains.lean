/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionLength
public import TDCSG.CriticalRadius.SwitchDiskReduction
import Mathlib.Tactic.TFAE

/-!
# Critical orbit-closure chains and disk-dense switch walks
-/

public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {p c : ℂ}

local notation "R" => criticalRadius n

/-- A finite chain of critical orbit limits transfers independent small shifts at its
endpoint to the start at every larger radius. -/
private theorem forall_gt_hasSmallFrameBasis_of_orbitClosure_chain (hn : n ≠ 0)
    {k : ℕ} {f : ℕ → ℂ} (hstep : ∀ i < k, f (i + 1) ∈ closure (orbit n n R R (f i)))
    (hbase : HasSmallFrameBasis n R (f k)) : ∀ s > R, HasSmallFrameBasis n s (f 0) := by
  induction k generalizing f with
  | zero => exact fun s hs ↦ hbase.mono hs.le
  | succ k ih =>
    have htail : ∀ s > R, HasSmallFrameBasis n s (f 1) :=
      ih (f := fun i ↦ f (i + 1)) (fun i hi ↦ hstep (i + 1) (Nat.succ_lt_succ hi)) hbase
    intro s hs
    obtain ⟨u, hu, hus⟩ := exists_between hs
    exact (htail u hu).of_mem_closure_orbit hn
      (closure_mono (orbit_mono n n hu.le hu.le (f 0)) (hstep 0 (Nat.zero_lt_succ k))) hus

/-- At an infinite seed of a transcendental critical radius, a chain of at most
nine critical orbit-closure steps to independent small shifts, independent small
shifts at every larger radius, disk-dense walks from a fixed active centre, and
walks with infinitely many transverse heights at every larger radius are equivalent. -/
theorem short_chain_hasSmallFrameBasis_tfae (htr : Transcendental ℚ R)
    (hp : (orbit n n R R p).Infinite) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hpc : dist p c ≤ R) :
    List.TFAE [
      ∃ k ≤ 9, ∃ f : ℕ → ℂ, f 0 = p ∧
        (∀ i < k, f (i + 1) ∈ closure (orbit n n R R (f i))) ∧ HasSmallFrameBasis n R (f k),
      ∀ s > R, HasSmallFrameBasis n s p,
      ∀ s > R, HasDiskDenseSwitchWalk n R s p c,
      ∀ s > R, HasInfiniteSwitchHeights n s p] := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
  tfae_have 1 → 2 := by
    rintro ⟨k, -, f, hf, hstep, hbase⟩
    rw [← hf]
    exact forall_gt_hasSmallFrameBasis_of_orbitClosure_chain hn hstep hbase
  tfae_have 2 → 1 := exists_short_chain_hasSmallFrameBasis htr hp
  tfae_have 2 → 3 :=
    (forall_gt_hasDiskDenseSwitchWalk_iff_forall_gt_hasSmallFrameBasis hn hc hpc).mpr
  tfae_have 3 → 4 := fun h s hs ↦ (h s hs).hasInfiniteSwitchHeights hs
  tfae_have 4 → 2 := fun h s hs ↦ (h s hs).hasSmallFrameBasis hn
  tfae_finish

end TDCSG.CriticalRadius

end
