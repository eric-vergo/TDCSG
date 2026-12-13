/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionClass
public import TDCSG.Family.ApproximateSpinReturn
import TDCSG.Family.FrameReturnTube
import TDCSG.Family.SegmentLine

/-!
# Direction classes at frame overlaps and spin returns

Distinct limiting factors from a seed to a common endpoint force
algebraicity of the critical radius when both points lack independent
short shifts. In particular, a spin return whose phase is neither sign
suffices even at a seed with finite strict orbit.
-/

public section

open Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {x y α β a : ℂ}
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hb : ¬ HasSmallFrameBasis n (criticalRadius n) x)
include hx hb

/-- An infinite critical seed without independent short shifts lies in a
direction class with the identity label. -/
theorem exists_inDirectionClass_of_not_hasSmallFrameBasis :
    ∃ V : ℂ, InDirectionClass n V (x / V).im x 1 := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hx hb
  refine ⟨V, one_pow _, hx, ?_, ?_⟩
  · rw [one_mul]
    exact ⟨hV, δ, hδ, hdir⟩
  · rw [one_mul, sub_self]
    exact isAlgebraic_zero

/-- Distinct limiting factors at a common endpoint force algebraicity if
the seed and endpoint both lack independent short shifts. -/
theorem isAlgebraic_criticalRadius_of_frame_overlap_of_not_hasSmallFrameBasis
    (ha : y ∈ closure (frameEndpoints n (criticalRadius n) x α))
    (hb' : y ∈ closure (frameEndpoints n (criticalRadius n) x β)) (hne : α ≠ β)
    (hy : ¬ HasSmallFrameBasis n (criticalRadius n) y) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  obtain ⟨V, hV⟩ := exists_inDirectionClass_of_not_hasSmallFrameBasis hx hb
  have ha' := hV.transport_closure_of_not_hasSmallFrameBasis ha hy
  have he := ha'.unique htr (hV.transport_closure_of_not_hasSmallFrameBasis hb' hy)
  exact hne (by simpa only [mul_one] using he)

/-- A spin return whose phase is neither sign forces algebraicity at any
infinite critical seed without independent short shifts. -/
theorem isAlgebraic_criticalRadius_of_spinReturn_of_not_hasSmallFrameBasis
    (ha : HasApproximateSpinReturn n (criticalRadius n) x a) (hne : a ^ 2 ≠ 1) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  exact isAlgebraic_criticalRadius_of_frame_overlap_of_not_hasSmallFrameBasis hx hb
    (ha.mem_closure_frameEndpoints hn (zero_lt_one.trans (one_lt_of_infinite hx)))
    (subset_closure (mem_frameEndpoints_self _ _ _)) hne hb

/-- At a transcendental critical radius the only approximate spin return
phases at such a seed are the two signs. -/
theorem hasApproximateSpinReturn_iff_sign_of_not_hasSmallFrameBasis
    (htr : Transcendental ℚ (criticalRadius n)) (a : ℂ) :
    HasApproximateSpinReturn n (criticalRadius n) x a ↔ a = 1 ∨ a = -1 := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  rw [← sq_eq_one_iff]
  constructor
  · intro ha
    by_contra hne
    exact htr (isAlgebraic_criticalRadius_of_spinReturn_of_not_hasSmallFrameBasis hx hb ha hne)
  · exact hasApproximateSpinReturn_of_mem_closure_frameEndpoints hn
      (zero_lt_one.trans (one_lt_of_infinite hx)) (setOf_infinite_orbit_subset_diskUnion _ _ hx)
      (subset_closure (mem_frameEndpoints_self _ _ _))

end TDCSG.CriticalRadius

end
