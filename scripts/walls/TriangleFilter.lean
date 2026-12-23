/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open TDCSG.Walls TriangleFilter

namespace TriangleFilterTests

/-- Unequal sides and no right angle. -/
theorem scalene : ∃ K : ℝ, 0 < K ∧ Uniform 2 3 4 K :=
  TriangleFilter.bound (by norm_num) (by norm_num) (by norm_num)

theorem repeated_site :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖2 * f z - 3 * f z + (4 * Complex.I) * f (z - 1)‖ ≤ ε) →
      ∀ x, ‖f x‖ ^ 2 ≤ K * M * ε := by
  obtain ⟨K, hk, h⟩ := scalene
  refine ⟨K, hk, ?_⟩
  intro f M ε hf hm he x
  exact (h (r := 0) (s := 0) (t := 1) (u := 2) (v := -3) (w := 4 * Complex.I)
    (by norm_num) (by norm_num) (by norm_num) hf hm (ε := ε)
    (fun z ↦ by simpa [sub_eq_add_neg] using he z) x).1 (Or.inr zero_ne_one)

theorem gaussian : Function.Injective (address 1 Complex.I) := by
  intro i j h
  apply Prod.ext
  · simpa [address, zsmul_eq_mul] using congrArg Complex.re h
  · simpa [address, zsmul_eq_mul] using congrArg Complex.im h

theorem irrational_line :
    Function.Injective (address 1 ((Real.sqrt 2 : ℝ) : ℂ)) := by
  intro i j h
  have he := congrArg Complex.re h
  simp [address, zsmul_eq_mul] at he
  have h₂ : i.2 = j.2 := by
    by_contra hn
    refine irrational_sqrt_two ⟨((j.1 : ℚ) - i.1) / (i.2 - j.2), ?_⟩
    push_cast
    rw [div_eq_iff (sub_ne_zero.mpr (Int.cast_injective.ne hn))]
    linarith
  rw [h₂] at he
  exact Prod.ext (Int.cast_injective (add_right_cancel he)) h₂

theorem irrational_line_threshold (m : ℕ) :
    (∃ K : ℝ, 0 < K ∧ Power 1 ((Real.sqrt 2 : ℝ) : ℂ) 2 3 4 m 2 K) ↔ 3 ≤ m := by
  rw [independent_iff irrational_line (by norm_num) (by norm_num) (by norm_num)]
  omega

theorem rational_line : ¬ Function.Injective (address 1 2) := by
  intro h
  have he : address 1 2 (2, 0) = address 1 2 (0, 1) := by norm_num [address]
  exact (by decide : (2, 0) ≠ ((0, 1) : TriangleFilter.Index)) (h he)

/-- At the same three fixed sites the two exponents hold simultaneously,
with the constant independent of all phases. -/
theorem finite_mask :
    ∃ K : ℝ, 0 < K ∧ ∀ {w f : ℂ → ℂ} {M ε : ℝ},
      ‖w 0‖ = 2 → ‖w (-1)‖ = 3 → ‖w (-Complex.I)‖ = 4 →
      Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖MaskPower.mask {0, -1, -Complex.I} w f z‖ ≤ ε) →
      ∀ x, ‖f x‖ ^ 2 ≤ K * M * ε ∧ ‖f x‖ ^ 3 ≤ K * M * ε ^ 2 := by
  obtain ⟨K, hk, h⟩ := scalene
  refine ⟨K, hk, ?_⟩
  intro w f M ε hu hv hw hf hm he x
  have h₁ : (-1 : ℂ) ≠ -Complex.I := fun e ↦ by
    have := congrArg Complex.im e
    norm_num at this
  have ht := h.mask (by norm_num) (by simp [Complex.I_ne_zero]) h₁ hu hv hw hf hm he x
  exact ⟨ht.1, ht.2 (by simpa using gaussian)⟩

/-- A strict triangle of unequal magnitudes cannot rescue complete coincidence. -/
theorem coincidence :
    ∃ u v w : ℂ, ‖u‖ = 2 ∧ ‖v‖ = 3 ∧ ‖w‖ = 4 ∧
      ∃ f : ℂ → ℂ, Summable f ∧ f 0 = 1 ∧ ∀ z, u * f z + v * f z + w * f z = 0 := by
  obtain ⟨u, v, w, hu, hv, hw, he⟩ := cancellation (a := 2) (b := 3) (c := 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, v, w, hu, hv, hw, fun z ↦ if z = 0 then 1 else 0,
    summable_of_ne_finset_zero (s := {0}) (by simp), by simp, fun z ↦ ?_⟩
  rw [← add_mul, ← add_mul, he, zero_mul]

/-- Even the ratio of integer powers matters. The comparison with residual
cubed fails at power five and succeeds at six. -/
theorem uniform_threshold (m : ℕ) :
    (∃ K : ℝ, 0 < K ∧ ∀ {p q u v w : ℂ}, (p ≠ 0 ∨ q ≠ 0) →
      ‖u‖ = 2 → ‖v‖ = 3 → ‖w‖ = 4 → Power p q u v w m 3 K) ↔ 6 ≤ m :=
  TriangleFilter.power_iff (by norm_num) (by norm_num) (by norm_num) _ _

/-- On independent addresses with fixed nonreal phases the comparison with
residual cubed already succeeds at power five and fails at four. -/
theorem fixed_threshold (m : ℕ) :
    (∃ K : ℝ, 0 < K ∧ Power 1 Complex.I 2 (-3) (4 * Complex.I) m 3 K) ↔ 5 ≤ m := by
  rw [independent_iff gaussian (by norm_num) (by norm_num) (by norm_num)]
  omega

theorem fixed_finite_failure :
    Obstruction 1 Complex.I 2 (-3) (4 * Complex.I) 4 3 :=
  independent_lower gaussian (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem fixed_noiseless {f : ℂ → ℂ} (hf : Summable f)
    (he : ∀ z, 2 * f z - 3 * f (z + 1) + 4 * Complex.I * f (z + Complex.I) = 0) :
    f = 0 := by
  obtain ⟨K, hk, hK⟩ := scalene
  funext x
  have ht := (hK (r := 0) (s := -1) (t := -Complex.I)
    (u := 2) (v := -3) (w := 4 * Complex.I) (by norm_num) (by norm_num) (by norm_num)
    hf le_rfl (ε := 0) (fun z ↦ by simp [← sub_eq_add_neg, he z]) x).1 (Or.inl (by norm_num))
  simpa [sq_nonpos_iff] using ht

end TriangleFilterTests

#print axioms TDCSG.Walls.TriangleFilter.parseval
#print axioms TDCSG.Walls.TriangleFilter.coefficient
#print axioms TDCSG.Walls.TriangleFilter.of_axes
#print axioms TDCSG.Walls.TriangleFilter.bound
#print axioms TDCSG.Walls.TriangleFilter.Uniform.mask
#print axioms TDCSG.Walls.TriangleFilter.power_iff
#print axioms TDCSG.Walls.TriangleFilter.independent_iff
#print axioms TDCSG.Walls.TriangleFilter.tent
#print axioms TDCSG.Walls.TriangleFilter.line_lower
#print axioms TriangleFilterTests.finite_mask
#print axioms TriangleFilterTests.coincidence
#print axioms TriangleFilterTests.fixed_finite_failure
#print axioms TriangleFilterTests.fixed_noiseless
#print axioms TriangleFilterTests.irrational_line_threshold
