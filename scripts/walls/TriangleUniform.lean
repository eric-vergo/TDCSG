/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open TDCSG.Walls TriangleFilter TriangleUniform Finset

namespace TriangleUniformTests

/-- Three independently chosen complex weights in their original order. -/
theorem unsorted : ∃ B : ℝ, 0 < B ∧ ∀ {r s t u v w : ℂ}, r ≠ s → r ≠ t → s ≠ t →
    ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖u * f (z - r) + v * f (z - s) + w * f (z - t)‖ ≤ ε) →
      ∀ x, (‖u‖ + ‖v‖ + ‖w‖) * ‖f x‖ ^ 3 ≤ B * M ^ 2 * ε := by
  obtain ⟨B, hb, h⟩ := total
  refine ⟨B, hb, ?_⟩
  intro r s t u v w hrs hrt hst f M ε hf hm he x
  let a := fun z ↦ if z = r then u else if z = s then v else w
  have hr : r ∉ ({s, t} : Finset ℂ) := by simp [hrs, hrt]
  have ha : ({r, s, t} : Finset ℂ).card ≤ 3 := by
    rw [card_insert_of_notMem hr, card_pair hst]
  have h₁ := h _ ha (w := a) hf hm (ε := ε) (fun z ↦ by
    simpa [MaskPower.mask, sum_insert hr, sum_pair hst, a, hrs.symm, hrt.symm,
      hst.symm, add_assoc] using he z) x
  rw [mul_right_comm B]
  simpa [sum_insert hr, sum_pair hst, a, hrs.symm, hrt.symm, hst.symm, add_assoc] using h₁

/-- If the two largest weights coincide in position, cancellation defeats
a uniform bound even though the three magnitudes form a strict triangle. -/
theorem collision (K : ℝ) (hk : 0 < K) :
    ∃ (f : ℂ → ℂ) (η : ℝ), Summable f ∧ (∑' z, ‖f z‖) ≤ 1 ∧ 0 < η ∧ η < 2 ∧
      (∀ z, ‖f z - f z + (η : ℂ) * f (z - 1)‖ ≤ η) ∧
      K * η < (1 + 1 + η) * ‖f 0‖ ^ 3 := by
  let f : ℂ → ℂ := fun z ↦ if z = 0 then 1 else 0
  let η := 1 / (K + 1)
  have hη : 0 < η := by unfold η; positivity
  have hm : η < 1 := by unfold η; rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨f, η, summable_of_ne_finset_zero (s := {0}) (by simp [f]), ?_, hη,
    by linarith, ?_, ?_⟩
  · rw [tsum_eq_single 0 (by intro z hz; simp [f, hz])]
    simp [f]
  · intro z
    simp only [sub_self, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_le_of_le_one_right hη.le (by unfold f; split <;> simp)
  · have he : K * η ≤ 1 := by unfold η; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
    simp only [f, ite_true, norm_one, one_pow, mul_one]
    linarith

/-- The matching upper estimate in the units and positions of the lower example. -/
theorem skipped : ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖2 * f z - (3 - (η : ℂ)) * f (z - 1) + f (z - 3)‖ ≤ ε) →
      ∀ x, (6 - η) * ‖f x‖ ^ 2 ≤ A * √(1 / η) * M * ε := by
  obtain ⟨A, _, ha, _, h⟩ := angle
  refine ⟨A, ha, ?_⟩
  intro η hη hη' f M ε hf hm he x
  let S := 6 - η
  have hs : 0 < S := by unfold S; linarith
  let u := -(3 - (η : ℂ)) / (S : ℂ)
  let v := 2 / (S : ℂ)
  let w := 1 / (S : ℂ)
  have hn : ‖(S : ℂ)‖ = S := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hu : ‖u‖ = (3 - η) / S := by
    rw [show u = -((3 - η : ℝ) : ℂ) / (S : ℂ) by unfold u; push_cast; rfl,
      norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith), hn]
  have hv : ‖v‖ = 2 / S := by unfold v; rw [norm_div, hn]; norm_num
  have hw : ‖w‖ = 1 / S := by unfold w; rw [norm_div, hn, norm_one]
  have hg : ‖v‖ + ‖w‖ - ‖u‖ = η / S := by rw [hu, hv, hw]; ring
  have hε (z : ℂ) : ‖u * f z + v * f (z + 1) + w * f (z + -2)‖ ≤ ε / S := by
    rw [show u * f z + v * f (z + 1) + w * f (z + -2) =
        (2 * f (z + 1) - (3 - (η : ℂ)) * f (z + 1 - 1) + f (z + 1 - 3)) / S by
          rw [add_sub_cancel_right, show z + 1 - 3 = z + -2 by ring]
          unfold u v w
          ring, norm_div, hn]
    exact div_le_div_of_nonneg_right (he _) hs.le
  have hh := (h (p := 1) (q := -2) (u := u) (v := v) (w := w) one_ne_zero
    (by rw [hw]; positivity) (by rw [hw, hv]; gcongr; norm_num)
    (by rw [hu, hv]; gcongr; linarith) (by rw [← sub_pos, hg]; positivity)
    (by rw [hu, hv, hw, ← add_div, ← add_div, div_eq_iff hs.ne']; unfold S; ring)
    hf hm hε x).1
  rw [hg, hw, div_div_div_cancel_right₀ hs.ne', ← mul_div_assoc, le_div_iff₀ hs,
    mul_comm] at hh
  exact hh

theorem skipped_obstruction (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1)
    {K : ℝ} (h : ∀ (f : ℂ → ℂ) (M : ℝ), Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖2 * f z - (3 - (η : ℂ)) * f (z - 1) + f (z - 3)‖ ≤ 13) →
      ‖f 0‖ ^ 2 ≤ K * M * 13) : √(1 / η) ≤ 130 * K := by
  obtain ⟨f, M, _, hf, hp, hm, he, hl⟩ := angle_lower hη hη'
  apply le_of_mul_le_mul_right _ (show 0 < M * 13 by positivity)
  linarith only [h f M hf hm he, hl]

/-- Collinear shifts with no integer relation. All weights can vary. -/
theorem irrational : ∃ K : ℝ, 0 < K ∧ Quadratic 1 (Real.sqrt 2) K := by
  obtain ⟨K, hk, h⟩ := independent
  refine ⟨K, hk, h ?_⟩
  intro i j hij
  have he := congrArg Complex.re hij
  simp [address, zsmul_eq_mul] at he
  have h₂ : i.2 = j.2 := by
    by_contra hn
    refine irrational_sqrt_two ⟨((j.1 : ℚ) - i.1) / (i.2 - j.2), ?_⟩
    push_cast
    rw [div_eq_iff (sub_ne_zero.mpr (Int.cast_injective.ne hn))]
    linarith
  rw [h₂] at he
  exact Prod.ext (Int.cast_injective (add_right_cancel he)) h₂

/-- Repeated displacements separate the levels although the full address
map is not injective. -/
theorem repeated_levels {f : ℂ → ℂ} {M ε : ℝ} (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M)
    (he : ∀ z, ‖2 * f z - f (z + 1) + Complex.I * f (z + 1)‖ ≤ ε) (x : ℂ) :
    2 * ‖f x‖ ^ 2 ≤ 16 * M * ε := by
  have hi (i j : TriangleFilter.Index) (h : address 1 1 i = address 1 1 j) :
      i.1 + i.2 = j.1 + j.2 := by
    apply Int.cast_injective (α := ℂ)
    simpa [address, zsmul_eq_mul] using h
  simpa using dominant hi (u := 2) (v := -1) (w := Complex.I) (by norm_num) hf hm
    (ε := ε) (fun z ↦ by simpa [sub_eq_add_neg] using he z) x

end TriangleUniformTests

#print axioms TDCSG.Walls.TriangleUniform.tilt
#print axioms TDCSG.Walls.TriangleUniform.diff_low
#print axioms TDCSG.Walls.TriangleUniform.controls
#print axioms TDCSG.Walls.TriangleUniform.weighted_parseval
#print axioms TDCSG.Walls.TriangleUniform.square_act
#print axioms TDCSG.Walls.TriangleUniform.energies
#print axioms TDCSG.Walls.TriangleUniform.ordered
#print axioms TDCSG.Walls.TriangleUniform.angle
#print axioms TDCSG.Walls.TriangleUniform.angle_lower
#print axioms TriangleUniformTests.unsorted
#print axioms TriangleUniformTests.collision
#print axioms TriangleUniformTests.skipped
#print axioms TriangleUniformTests.skipped_obstruction
#print axioms TDCSG.Walls.TriangleUniform.dominant
#print axioms TDCSG.Walls.TriangleUniform.independent
#print axioms TriangleUniformTests.irrational
#print axioms TriangleUniformTests.repeated_levels
