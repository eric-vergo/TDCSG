/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Invariant
public import TDCSG.Smoothing.SeparationProfiles

/-!
# Common invariant measures of logistic twists

Both the logistic and the cubic logistic profiles have only multiples of area as common
locally finite invariant measures, with independent coordinates, signs, orders, radii,
and widths for the two centers.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace TDCSG.Smoothing

variable {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] {φ ψ : ℝ → ℝ}
  {s t R T h k : ℝ} {m n : ℕ}

private theorem ne_zero_of_abs_one {x : ℝ} (hx : |x| = 1) : x ≠ 0 :=
  abs_pos.mp (hx.symm ▸ zero_lt_one)

/-- Common invariant measures for signed logistic twists are precisely the multiples of area. -/
theorem measurePreserving_logisticTurns_iff
    (hcφ : Continuous φ) (hcψ : Continuous ψ) (hiφ : InjOn φ (Ioi 0)) (hiψ : InjOn ψ (Ioi 0))
    (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k) :
    (MeasurePreserving (twist 0 (logisticTurns φ s m R h)) μ μ ∧
      MeasurePreserving (twist 1 (logisticTurns ψ t n T k)) μ μ) ↔ ∃ a : ℝ≥0, μ = a • volume :=
  measurePreserving_twists_iff
    (continuous_logisticTurns hcφ (by omega) s R h)
    (continuous_logisticTurns hcψ (by omega) t T k)
    (injOn_logisticTurns hiφ (ne_zero_of_abs_one hs) (by omega) hh.ne')
    (injOn_logisticTurns hiψ (ne_zero_of_abs_one ht) (by omega) hk.ne')
    (smallTurns_logisticTurns hs hm R h) (smallTurns_logisticTurns ht hn T k)

/-- Common invariant measures for signed cubic logistic twists are precisely the multiples
of area. -/
theorem measurePreserving_cubicLogisticTurns_iff
    (hcφ : Continuous φ) (hcψ : Continuous ψ) (hiφ : InjOn φ (Ioi 0)) (hiψ : InjOn ψ (Ioi 0))
    (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k) :
    (MeasurePreserving (twist 0 (cubicLogisticTurns φ s m R h)) μ μ ∧
      MeasurePreserving (twist 1 (cubicLogisticTurns ψ t n T k)) μ μ) ↔
        ∃ a : ℝ≥0, μ = a • volume :=
  measurePreserving_twists_iff
    (continuous_cubicLogisticTurns hcφ s m R h) (continuous_cubicLogisticTurns hcψ t n T k)
    (injOn_cubicLogisticTurns hiφ (ne_zero_of_abs_one hs) (by omega) hh.ne')
    (injOn_cubicLogisticTurns hiψ (ne_zero_of_abs_one ht) (by omega) hk.ne')
    (smallTurns_cubicLogisticTurns hs hm R h) (smallTurns_cubicLogisticTurns ht hn T k)

end TDCSG.Smoothing
