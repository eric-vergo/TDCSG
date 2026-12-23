/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open TDCSG.Walls Finset

namespace MaskVarianceTests

/-- A single atom requires constant at least one, even for fixed phases and positions. -/
theorem constant_lower {K : ℝ}
    (hk : ∀ c : ℂ → ℂ, Summable c → (∑' z, ‖c z‖) ≤ 1 →
      (∀ z, ‖c z + Complex.I * c (z - 1) - c (z - 3)‖ ≤ 1) → ‖c 0‖ ^ 2 ≤ K) :
    1 ≤ K := by
  let c (z : ℂ) := if z = 0 then (1 : ℂ) else 0
  have hc : Summable c := summable_of_ne_finset_zero (s := {0}) (by simp [c])
  have hm : (∑' z, ‖c z‖) ≤ 1 := by simp [c, apply_ite norm]
  have he (z : ℂ) : ‖c z + Complex.I * c (z - 1) - c (z - 3)‖ ≤ 1 := by
    by_cases h : z = 0
    · norm_num [c, h]
    by_cases h' : z = 1
    · norm_num [c, h']
    by_cases h'' : z = 3
    · norm_num [c, h'']
    simp [c, sub_eq_zero, h, h', h'']
  simpa [c] using hk c hc hm he

/-- In one particular two-site configuration the second and third taps cancel exactly. -/
theorem linear_pair {c : ℂ → ℂ} {ε : ℝ}
    (he : ∀ z, ‖c z + Complex.I * c (z - 1) - Complex.I * c (z - 1)‖ ≤ ε)
    (x : ℂ) : ‖c x‖ ≤ ε := by
  simpa using he x

/-- The middle tap yields a stationary step of phase minus one. -/
theorem midpoint {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖c z + Complex.I * c (z - 1) + c (z - 2)‖ ≤ ε)
    (x : ℂ) : ‖c x‖ ^ 2 ≤ 16 * ε * M := by
  have hb := MaskVariance.equal (a := 0) (b := 1) (d := 2) (u := 1) (v := Complex.I)
    (w := 1) (by norm_num) (by simp) rfl hc hm (fun z ↦ by simpa using he z) x
  simpa using hb

/-- Select the non-real tap of a finite mask with non-unit modulus. -/
theorem noncollinear {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖MaskPower.mask {0, 1, Complex.I} (fun _ ↦ 2) c z‖ ≤ ε)
    (x : ℂ) : 2 * ‖c x‖ ^ 2 ≤ 16 * ε * M := by
  have hb := MaskVariance.equal_bound (a := 0) (b := 1) (d := Complex.I)
    (by norm_num) (Ne.symm Complex.I_ne_zero)
    (fun h ↦ by have := congrArg Complex.im h; norm_num at this)
    hc hm rfl rfl he (t := Complex.I) (by simp) x
  simpa using hb

/-- Only the third tap coincides with the second, with a different phase. -/
theorem two_coincide {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖c z + c (z - 1) + Complex.I * c (z - 1)‖ ≤ ε)
    (x : ℂ) : ‖c x‖ ^ 2 ≤ 16 * ε * M := by
  have hb := MaskVariance.equal (a := 0) (b := 1) (d := 1)
    (u := 1) (v := 1) (w := Complex.I) (by norm_num) rfl (by simp)
    hc hm (fun z ↦ by simpa using he z) x
  simpa using hb

/-- Complete coincidence can hide even a single nonzero atom. -/
theorem three_coincide : ∃ (ω : ℂ) (c : ℂ → ℂ), ‖ω‖ = 1 ∧ ‖ω ^ 2‖ = 1 ∧
    Summable c ∧ c 0 ≠ 0 ∧ ∀ z, c z + ω * c z + ω ^ 2 * c z = 0 := by
  obtain ⟨ω, hω, h, _⟩ := MaskEqual.equal_lower
  let c (z : ℂ) := if z = 0 then (1 : ℂ) else 0
  exact ⟨ω, c, hω, by simp [norm_pow, hω],
    summable_of_ne_finset_zero (s := {0}) (by simp [c]), by simp [c],
    fun z ↦ by linear_combination c z * h⟩

/-- Zero residual forces a summable signal to vanish. -/
theorem exact_skipped {c : ℂ → ℂ} (hc : Summable c)
    (he : ∀ z, c z + Complex.I * c (z - 1) - c (z - 3) = 0) : c = 0 := by
  funext x
  have hb := MaskVariance.equal (a := 0) (b := 1) (d := 3)
    (u := 1) (v := Complex.I) (w := -1) (ε := 0) (by norm_num) (by simp) (by simp)
    hc le_rfl (fun z ↦ by simp [← sub_eq_add_neg, he]) x
  simpa [sq_nonpos_iff] using hb

/-- No information about the signal survives zero weights. -/
theorem zero_weights {c : ℂ → ℂ} (hc : Summable c) (x : ℂ) :
    ‖(0 : ℂ)‖ * ‖c x‖ ^ 2 ≤ 16 * 0 * (∑' z, ‖c z‖) :=
  MaskVariance.equal (a := 0) (b := 1) (d := 3) (u := 0) (v := 0) (w := 0)
    (by norm_num) rfl rfl hc le_rfl (by simp) x

/-- The quadratic estimate breaks for varying unequal strict triangles. -/
theorem unequal (K : ℝ) (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε η : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ 0 < η ∧ η < 1 ∧
      (∀ z, ‖2 * c z - (3 - (η : ℂ)) * c (z - 1) + c (z - 3)‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ 2 :=
  MaskThree.strict_triangle_skipped_lower (by decide) hK

#print axioms TDCSG.Walls.MaskVariance.rotate
#print axioms TDCSG.Walls.MaskVariance.smoothing
#print axioms TDCSG.Walls.MaskVariance.primitive
#print axioms TDCSG.Walls.MaskVariance.decay
#print axioms TDCSG.Walls.MaskVariance.telescope
#print axioms TDCSG.Walls.MaskVariance.criterion
#print axioms TDCSG.Walls.MaskVariance.equal
#print axioms TDCSG.Walls.MaskVariance.equal_bound
#print axioms TDCSG.Walls.MaskVariance.power_iff
#print axioms constant_lower
#print axioms linear_pair
#print axioms midpoint
#print axioms noncollinear
#print axioms two_coincide
#print axioms three_coincide
#print axioms exact_skipped
#print axioms zero_weights
#print axioms unequal

end MaskVarianceTests
