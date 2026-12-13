/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Five.Chord
public import TDCSG.Family.ApproximateSpinReturn
import TDCSG.CriticalRadius.SplitExamples
import TDCSG.Family.FiveFrameReturn

/-!
# Exact and approximate returns at the fivefold critical chord

At the negative endpoint of the critical chord, the only exact return phases are the two
signs. Both square roots of the fifth root of unity occur in approximate returns at the
critical radius. At every larger radius all ten spin phases occur in approximate returns.
-/

@[expose] public section

open Equiv Metric Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Cyc

namespace TDCSG.Family

open scoped goldenRatio

private theorem criticalRadius_five_pos : 0 < criticalRadius 5 := by
  rw [criticalRadius_five]
  exact Real.sqrt_pos.2 (by linarith [Real.goldenRatio_pos])

private theorem five_neg_pointE_mem_diskUnion : -embed pointE ∈ diskUnion (criticalRadius 5)
    (criticalRadius 5) :=
  .inl five_neg_pointE_mem_left

/-- Precisely the phases `1` and `-1` occur in exact returns at the negative chord endpoint
at the fivefold critical radius. -/
theorem five_neg_pointE_exactSpinReturn_iff {s : ℂ} :
    (∃ G ∈ spinLiftGroup 5 (criticalRadius 5),
      G.1 (-embed pointE) = -embed pointE ∧ spinLiftPhase G (-embed pointE) = s) ↔
      s = 1 ∨ s = -1 := by
  constructor
  · rintro ⟨G, hG, hfix, rfl⟩
    apply sq_eq_one_iff.mp
    by_contra hphase
    have hcollision :=
      (hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one
        (by decide) criticalRadius_five_pos).2 ⟨G, hG, hfix, hphase⟩
    apply not_isIntegral_scaled_criticalRadius_five
    simpa only [Nat.cast_ofNat] using
      hcollision.isIntegral_radius (by decide) five_neg_pointE_mem_diskBoundary
  · rintro (rfl | rfl)
    · exact ⟨1, (spinLiftGroup 5 _).one_mem, rfl, spinLiftPhase_one _⟩
    · obtain ⟨G, hG, hfix, hphase⟩ := exists_fixed_spinLiftPhase_eq_neg_one (n := 5)
        (by decide) criticalRadius_five_pos five_neg_pointE_mem_diskUnion
      exact ⟨G, hG, by rw [hfix, Perm.one_apply], hphase⟩

/-- Both square roots of `Five.zeta` occur in approximate returns at the fivefold critical
radius. -/
theorem five_neg_pointE_hasApproximateSpinReturn_of_sq_eq_zeta {s : ℂ}
    (hs : s ^ 2 = Five.zeta) :
    HasApproximateSpinReturn 5 (criticalRadius 5) (-embed pointE) s := by
  exact hasApproximateSpinReturn_of_mem_closure_frameEndpoints
    (by decide) criticalRadius_five_pos five_neg_pointE_mem_diskUnion
    five_neg_pointE_mem_closure_frameEndpoints_zeta hs

/-- At each supercritical radius, the approximate return phases of the negative chord
endpoint are exactly the tenth roots of unity. -/
theorem five_neg_pointE_hasApproximateSpinReturn_iff_of_lt {r : ℝ} {s : ℂ}
    (hr : criticalRadius 5 < r) :
    HasApproximateSpinReturn 5 r (-embed pointE) s ↔ s ^ 10 = 1 := by
  constructor
  · intro h
    obtain ⟨G, hG, -, hphase⟩ := h 1 one_pos
    rw [← hphase]
    exact spinLiftPhase_pow (by decide) (criticalRadius_five_pos.trans hr) hG _
  · intro hs
    have hsq : (s ^ 2) ^ 5 = 1 := by rwa [← pow_mul]
    obtain ⟨k, -, hk⟩ := isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one hsq
    exact hasApproximateSpinReturn_pow_of_mem_closure_frameEndpoints
      (by decide) criticalRadius_five_pos five_neg_pointE_mem_diskUnion
      five_neg_pointE_mem_closure_frameEndpoints_zeta hr k hk.symm

end TDCSG.Family

end
