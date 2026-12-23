/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls

open TDCSG.Walls

namespace MaskRightTests

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

theorem strict_triangle : 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 1 + 1 := by
  refine ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    sq_nonneg (Real.sqrt 2 - 1)]

/-- The holding displacement may coincide with a nontrivial phased step. -/
theorem midpoint {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖Complex.I * c (z - 1) + Complex.I * c (z + 1) - sqrtTwo * c z‖ ≤ ε) (x : ℂ) :
    ‖c x‖ ^ 2 ≤ 32 * (2 + Real.sqrt 2) * ε * M :=
  MaskRight.normalized (p := -1) (q := 1) (Or.inr one_ne_zero)
    Complex.norm_I Complex.norm_I hc hm (fun z ↦ by simpa [← sub_eq_add_neg] using he z) x

/-- The longer tap and one of the shorter taps may share a site. -/
theorem two_coincide {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖c (z - 1) + Complex.I * c z - sqrtTwo * c z‖ ≤ ε) (x : ℂ) :
    ‖c x‖ ^ 2 ≤ 32 * (2 + Real.sqrt 2) * ε * M :=
  MaskRight.normalized (p := -1) (q := 0) (Or.inl (by norm_num))
    norm_one Complex.norm_I hc hm (fun z ↦ by simpa [← sub_eq_add_neg] using he z) x

/-- The finite-mask bound applies to a noncollinear placement with arbitrary
weights of the required magnitudes. -/
theorem noncollinear {w c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hv : ‖w 1‖ = ‖w 0‖) (hw : ‖w Complex.I‖ = Real.sqrt 2 * ‖w 0‖)
    (he : ∀ z, ‖MaskPower.mask {0, 1, Complex.I} w c z‖ ≤ ε) (x : ℂ) :
    ‖w 0‖ * ‖c x‖ ^ 2 ≤ 32 * (2 + Real.sqrt 2) * ε * M :=
  MaskRight.mask_bound (by norm_num) (Ne.symm Complex.I_ne_zero)
    (fun h ↦ by have := congrArg Complex.im h; norm_num at this) hc hm hv hw he x

/-- The scale may be different from one and the larger tap may have a nonreal phase. -/
theorem scaled {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖(2 * Complex.I) * c (z - 1) - 2 * c (z - 3) + (2 * sqrtTwo * Complex.I) * c z‖ ≤ ε)
    (x : ℂ) : 2 * ‖c x‖ ^ 2 ≤ 32 * (2 + Real.sqrt 2) * ε * M := by
  have h := MaskRight.bound (a := 1) (b := 3) (d := 0)
    (u := 2 * Complex.I) (v := -2) (w := 2 * sqrtTwo * Complex.I) (Or.inl one_ne_zero)
    (by norm_num) (by simp [abs_of_nonneg (Real.sqrt_nonneg _), mul_comm])
    hc hm (fun z ↦ by
      simpa only [sub_zero, neg_mul, sub_eq_add_neg, neg_zero, add_zero] using he z) x
  simpa using h

/-- The skipped position leaves only the zero signal at residual zero. -/
theorem exact_skipped {c : ℂ → ℂ} (hc : Summable c)
    (he : ∀ z, c (z - 1) + Complex.I * c (z - 3) - sqrtTwo * c z = 0) : c = 0 := by
  funext x
  have h := MaskRight.normalized (p := -1) (q := -3) (ε := 0)
    (Or.inl (by norm_num)) norm_one Complex.norm_I hc le_rfl
    (fun z ↦ by simp [← sub_eq_add_neg, he]) x
  simpa [sq_nonpos_iff] using h

/-- All taps at the same site can cancel a unit atom. -/
theorem complete_coincidence : ∃ (α β : ℂ) (c : ℂ → ℂ), ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
    Summable c ∧ c 0 = 1 ∧ ∀ z, α * c z + β * c z - sqrtTwo * c z = 0 := by
  obtain ⟨α, β, ha, hb, hsum, _⟩ := MaskRight.fixed_lower
  let c (z : ℂ) : ℂ := if z = 0 then 1 else 0
  exact ⟨α, β, c, ha, hb, summable_of_ne_finset_zero (s := {0}) (by simp [c]), by simp [c],
    fun z ↦ by linear_combination c z * hsum⟩

/-- A unit atom forces any quadratic constant to be at least `1/√2`. -/
theorem constant_lower {K : ℝ}
    (hk : ∀ c : ℂ → ℂ, Summable c → (∑' z, ‖c z‖) ≤ 1 →
      (∀ z, ‖c (z - 1) + Complex.I * c (z - 3) - sqrtTwo * c z‖ ≤ Real.sqrt 2) →
      ‖c 0‖ ^ 2 ≤ K * Real.sqrt 2) :
    1 / Real.sqrt 2 ≤ K := by
  have hs := strict_triangle.1
  let c (z : ℂ) : ℂ := if z = 0 then 1 else 0
  have hc : Summable c := summable_of_ne_finset_zero (s := {0}) (by simp [c])
  have hm : (∑' z, ‖c z‖) ≤ 1 := by simp [c, apply_ite norm]
  have hs' : 1 ≤ Real.sqrt 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hs.le
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have he (z : ℂ) : ‖c (z - 1) + Complex.I * c (z - 3) - sqrtTwo * c z‖ ≤ Real.sqrt 2 := by
    by_cases h : z = 0
    · norm_num [c, h, abs_of_nonneg hs.le]
    by_cases h₁ : z = 1
    · norm_num [c, h₁, hs']
    by_cases h₃ : z = 3
    · norm_num [c, h₃, hs']
    simp [c, sub_eq_zero, h, h₁, h₃]
  apply (div_le_iff₀ hs).mpr
  simpa [c] using hk c hc hm he

/-- The same phases and positions fail every proposed linear bound. -/
theorem fixed_linear_obstruction :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
      ∀ K : ℝ, 0 < K → ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧
        Summable c ∧ (∑' z, ‖c z‖) ≤ 1 ∧
        (∀ z, ‖α * c (z - 1) + β * c (z - 3) - sqrtTwo * c z‖ ≤ ε) ∧
        K * ε < ‖c 0‖ := by
  obtain ⟨α, β, ha, hb, _, h⟩ := MaskRight.fixed_lower
  exact ⟨α, β, ha, hb, h⟩

private def NaturalEstimate (n : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {a b d u v w : ℂ}, a ≠ b → a ≠ d → b ≠ d →
    ‖v‖ = ‖u‖ → ‖w‖ = Real.sqrt 2 * ‖u‖ →
    ∀ {c : ℂ → ℂ} {ε : ℝ}, Summable c → (∑' z, ‖c z‖) ≤ 1 →
    (∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) →
    ∀ x, ‖u‖ * ‖c x‖ ^ n ≤ K * ε

/-- Natural power zero fails as well. -/
theorem zero_power_fails : ¬NaturalEstimate 0 :=
  (MaskRight.power_iff 0).not.mpr (by decide)

/-- Natural power two succeeds. -/
theorem quadratic_power_succeeds : NaturalEstimate 2 :=
  (MaskRight.power_iff 2).mpr le_rfl

#print axioms TDCSG.Walls.MaskRight.walk
#print axioms TDCSG.Walls.MaskRight.smoothing
#print axioms TDCSG.Walls.MaskRight.decay
#print axioms TDCSG.Walls.MaskRight.criterion
#print axioms TDCSG.Walls.MaskRight.normalized
#print axioms TDCSG.Walls.MaskRight.bound
#print axioms TDCSG.Walls.MaskRight.mask_bound
#print axioms TDCSG.Walls.MaskRight.fixed_lower
#print axioms TDCSG.Walls.MaskRight.power_iff
#print axioms strict_triangle
#print axioms midpoint
#print axioms two_coincide
#print axioms noncollinear
#print axioms scaled
#print axioms exact_skipped
#print axioms complete_coincidence
#print axioms constant_lower
#print axioms fixed_linear_obstruction
#print axioms zero_power_fails
#print axioms quadratic_power_succeeds

end MaskRightTests
