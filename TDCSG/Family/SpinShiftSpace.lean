/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TDCSG.CriticalRadius.StableShifts
public import TDCSG.Family.ApproximateSpinReturn
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Stable shifts at primitive returns

A near-return with a primitive rotation factor transports a nonzero stable shift by every
power of that rotation at any larger radius. The resulting shifts span the entire rotation
field over the rationals.
-/

@[expose] public section

open Complex Set Submodule TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {r t : ℝ} {p α a : ℂ}

/-- If a primitive rotation factor returns arbitrarily close to a seed with infinite orbit,
the stable space at every larger radius is the whole rotation field. -/
theorem stableShiftSpace_eq_cyclotomicField_of_mem_closure_frameEndpoints (hn : n ≠ 0)
    (hp : (orbit n n r r p).Infinite) (hα : IsPrimitiveRoot α n)
    (hret : p ∈ closure (frameEndpoints n r p α)) (ht : r < t) :
    stableShiftSpace n t p = (cyclotomicField n).toSubalgebra.toSubmodule := by
  let _ : NeZero n := ⟨hn⟩
  obtain ⟨ε, hε, hsmall⟩ := exists_mem_stableShiftSpace_of_small hn r p
  obtain ⟨d, hd, hd₀, hdε⟩ := exists_nonzero_frameShift_norm_lt hn hp hε
  obtain ⟨s, hrs, hst⟩ := exists_between ht
  have hd' : d ∈ stableShiftSpace n s p := stableShiftSpace_mono hrs.le (hsmall hd hdε)
  have hpow {z : ℂ} (hz : z ^ n = 1) : z * d ∈ stableShiftSpace n t p := by
    obtain ⟨k, -, hk⟩ := hα.inv.eq_pow_of_pow_eq_one hz
    rw [← hk, inv_pow, mul_comm, ← div_eq_mul_inv]
    exact mem_stableShiftSpace_of_mem_closure_frameEndpoints hn
      (mem_closure_frameEndpoints_pow_of_lt hn hret hrs k) hst hd'
  -- The powers of the standard rotation factor span the field.
  have hle : (cyclotomicField n).toSubalgebra.toSubmodule ≤
      (stableShiftSpace n t p).comap (LinearMap.mulRight ℚ d) := by
    have hq := (isPrimitiveRoot_factor hn).pow_eq_one
    rw [cyclotomicField, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (isAlgebraic_of_pow_eq_one hn hq), Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure]
    apply span_le.2
    intro z hz
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hz
    exact hpow (by rw [pow_right_comm, hq, one_pow])
  refine le_antisymm (stableShiftSpace_le_cyclotomicField hn) fun x hx ↦ ?_
  have hm : x / d * d ∈ stableShiftSpace n t p :=
    hle ((cyclotomicField n).div_mem hx (hd.mem_cyclotomicField hn))
  rwa [div_mul_cancel₀ _ hd₀] at hm

/-- It suffices to have the primitive return at every strictly larger radius. -/
theorem stableShiftSpace_eq_cyclotomicField_of_forall_gt_mem_closure_frameEndpoints (hn : n ≠ 0)
    (hp : (orbit n n r r p).Infinite) (hα : IsPrimitiveRoot α n)
    (hret : ∀ s > r, p ∈ closure (frameEndpoints n s p α)) (ht : r < t) :
    stableShiftSpace n t p = (cyclotomicField n).toSubalgebra.toSubmodule := by
  obtain ⟨s, hrs, hst⟩ := exists_between ht
  exact stableShiftSpace_eq_cyclotomicField_of_mem_closure_frameEndpoints hn
    (hp.mono (orbit_mono n n hrs.le hrs.le p)) hα (hret s hrs) hst

/-- An approximate spin return with primitive squared phase gives the whole rotation field
as stable space at every larger radius. -/
theorem HasApproximateSpinReturn.stableShiftSpace_eq_cyclotomicField
    (h : HasApproximateSpinReturn n r p a) (hp : (orbit n n r r p).Infinite)
    (ha : IsPrimitiveRoot (a ^ 2) n) (ht : r < t) :
    stableShiftSpace n t p = (cyclotomicField n).toSubalgebra.toSubmodule := by
  have hI : r ∈ infiniteRadii n := infinite_GG_of_infinite_orbit hp
  have hn := order_ne_zero_of_nonempty ⟨r, hI⟩
  have hr := zero_lt_one.trans_le (one_le_of_mem_infiniteRadii hI)
  exact stableShiftSpace_eq_cyclotomicField_of_mem_closure_frameEndpoints hn hp ha
    (h.mem_closure_frameEndpoints hn hr) ht

/-- Approximate spin returns with primitive squared phase at every strictly larger radius
also give the whole rotation field at every such radius. -/
theorem stableShiftSpace_eq_cyclotomicField_of_forall_gt_hasApproximateSpinReturn
    (hp : (orbit n n r r p).Infinite) (ha : IsPrimitiveRoot (a ^ 2) n)
    (h : ∀ s > r, HasApproximateSpinReturn n s p a) (ht : r < t) :
    stableShiftSpace n t p = (cyclotomicField n).toSubalgebra.toSubmodule := by
  obtain ⟨s, hrs, hst⟩ := exists_between ht
  exact (h s hrs).stableShiftSpace_eq_cyclotomicField
    (hp.mono (orbit_mono n n hrs.le hrs.le p)) ha hst

end TDCSG.Family

end
