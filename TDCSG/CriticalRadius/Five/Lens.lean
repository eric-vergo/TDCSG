/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Astra, Claude, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Five.LensTip

/-!
# The lens estimate

This is Lemma 2 of `notes/proofs/sharp-lower-bound-n5-pentagrid.md`. Write `ρ = r / 2`,
`c = cos (2π / 5) = (φ - 1) / 2`, `d = cos (4π / 5) = -φ / 2`, `L = c - d = φ - 1 / 2` and
`a = (1 + L) / 2 = (2φ + 1) / 4`. Below the critical radius `√(3 + φ)`, a point `v` of the disk of
radius `ρ` about `0` whose real part is close to `a` lies farther than `ρ` from each of the four
other fifth roots of unity `u = ζ^{±1}, ζ^{±2}`: the lens of points within `ρ` of both `0` and `u`
does not reach real part `a - η`, where `η = (3 + φ - r²) / 16`.

## Main statements

* `TDCSG.Five.div_two_lt_norm_sub_of_le_re`: the lens estimate.
-/

@[expose] public section

open Complex
open scoped goldenRatio

namespace TDCSG.Five

/-- **The lens estimate.** Let `0 ≤ r < √(3 + φ)` and let `u` be a unit vector with real part
`(φ - 1) / 2` or `-φ / 2`. If `|v| ≤ r / 2` and `Re v ≥ (2φ + 1) / 4 - (3 + φ - r²) / 16`, then
`|v - u| > r / 2`. -/
theorem div_two_lt_norm_sub_of_le_re {r : ℝ} (hr : 0 ≤ r) (hc : r < √(3 + φ)) {u v : ℂ}
    (hu : ‖u‖ = 1) (hre : u.re = (φ - 1) / 2 ∨ u.re = -φ / 2) (hv : ‖v‖ ≤ r / 2)
    (hx : (2 * φ + 1) / 4 - (3 + φ - r ^ 2) / 16 ≤ v.re) : r / 2 < ‖v - u‖ := by
  by_contra! hnear
  have hφ := Real.goldenRatio_sq
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hr2 := (Real.lt_sqrt hr).1 hc
  rcases hre with h | h
  · have htip := re_le_of_mem_lens hu h hv hnear
    linarith only [htip, hx, hr2]
  · -- Points within `r / 2` of `u` have real part at most `r / 2 - φ / 2`.
    have hreal := (Complex.re_le_norm (v - u)).trans hnear
    rw [sub_re, h] at hreal
    nlinarith [sq_nonneg r]

end TDCSG.Five

end
