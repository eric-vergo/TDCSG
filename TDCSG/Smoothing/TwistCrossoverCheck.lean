/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

import TDCSG.Smoothing.TwistCrossover
import TDCSG.Smoothing.TwistCrossoverKernel

/-! # Downstream checks for the two-radius formula -/

set_option linter.privateModule false

open TDCSG.Smoothing.TwistCrossover Real Filter
open scoped Topology

example (t s : ℝ) :
    let u := fun x y ↦ -log (exp (-x) + exp (-y)) / 2
    let h := fun x y ↦ exp (-y) / (exp (-x) + exp (-y))
    deriv (fun x ↦ u x s) t * deriv (h t) s -
      deriv (u t) s * deriv (fun x ↦ h x s) t =
        -(exp (-t) * exp (-s)) / (2 * (exp (-t) + exp (-s)) ^ 2) := by
  have hd (x : ℝ) : HasDerivAt (fun y ↦ exp (-y)) (-exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  exact level_jacobian (hd t) (hd s) (by positivity) (by norm_num)

example (h : ℝ) (hh : 0 < h) (hs : (5 - 1 : ℝ) ^ 2 ≤ 12 - log h / 2) :
    h ≤ exp (-8) := by
  have h₀ := fraction_le_exp_gap (by norm_num : (1 : ℝ) ≤ 5) le_rfl (by norm_num) hh hs
  norm_num at h₀
  exact h₀

example : Tendsto (fun d ↦ kernel 1 d / leading 1 d) atBot (𝓝 1) := by
  apply tendsto_kernel_div_leading (Eventually.of_forall fun _ ↦ zero_lt_one)
  simp only [one_mul]
  exact tendsto_id

example : 0 < kernel 2 0 := kernel_pos (by norm_num) _

#print axioms two_circles
#print axioms level_jacobian
#print axioms fraction_deriv
#print axioms diffusion_eq
#print axioms fraction_strictAntiOn_and_integral_pos
#print axioms height_factor
#print axioms fraction_le_exp_gap
#print axioms radius_error
#print axioms height_remainders
#print axioms mass_eq
#print axioms mass_bounds
#print axioms kernel_bounds
#print axioms kernel_pos
#print axioms tendsto_kernel_div_leading
