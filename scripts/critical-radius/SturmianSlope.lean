/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SturmianSlope

/-!
# Downstream checks for Sturmian slope rigidity

Run `lake env lean scripts/critical-radius/SturmianSlope.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Physics.Fibonacci TDCSG.Suspension Set

namespace SturmianSlopeChecks

example : (alpha : ℂ) ∈ cyclotomicField 5 := (alpha_mem_iff (by decide)).mpr (by decide)
example : (alpha : ℂ) ∈ cyclotomicField 35 := (alpha_mem_iff (by decide)).mpr (by decide)
example : (alpha : ℂ) ∉ cyclotomicField 7 := fun h ↦
  (by decide : ¬ 5 ∣ (7 : ℕ)) (five_dvd_of_alpha_mem (by decide) h)

-- At seven the two fixed words give only finitely many endpoints even for
-- the return-length record at the substitution intercept.
example (r : ℝ) (w : Bool → List Letter) (z : ℕ → ℂ)
    (valid : ∀ i, WordValid 7 r (w (record alpha i)) (z i) (z i))
    (step : ∀ i, z (i + 1) = applyWord 7 r (w (record alpha i)) (z i)) :
    (range z).Finite := by
  by_contra hinf
  exact (by decide : ¬ 5 ∣ (7 : ℕ)) (five_dvd_of_record (by decide)
    ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩ w valid step hinf)

-- Mixed affine data need only share a common exponent and field.
example (r x : ℝ) (z : ℕ → ℂ) (u v : Bool → ℂ)
    (hu : ∀ b, u b ^ Nat.lcm 7 14 = 1)
    (hv : ∀ b, v b ∈ cyclotomicField (Nat.lcm 7 14))
    (step : ∀ i, z (i + 1) = u (bit alpha x i) * z i + v (bit alpha x i))
    (bound : ∀ i, ‖z i‖ ≤ r) : (range z).Finite := by
  by_contra hinf
  have hm := slope_mem (by decide : Nat.lcm 7 14 ≠ 0) hu alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2 step bound hinf hv
  exact (by decide : ¬ 5 ∣ Nat.lcm 7 14) (five_dvd_of_alpha_mem (by decide) hm)

#print axioms rigidity
#print axioms slope_mem
#print axioms word_slope
#print axioms five_dvd_of_alpha_mem
#print axioms alpha_mem_iff
#print axioms five_dvd_of_record

end SturmianSlopeChecks
