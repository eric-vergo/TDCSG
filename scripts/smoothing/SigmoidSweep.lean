/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! Downstream checks for the unequal-radius sigmoid sweep. -/

open TDCSG.Smoothing Complex Filter Set
open scoped ComplexConjugate Real Topology

namespace SigmoidSweepChecks

noncomputable section

/-- A centered antipodal pair and a point at a different radius. -/
def seeds : Fin 3 → ℂ := ![I, -I, 2]

/-- The two radii move with different signed speeds. -/
def speeds : Fin 3 → ℝ := ![1, 1, -2]

private theorem seeds_injective : Function.Injective seeds := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [seeds, Complex.ext_iff] at hij

private theorem seeds_active (i : Fin 3) : seeds i ≠ 0 ∧ speeds i ≠ 0 := by
  fin_cases i <;> norm_num [seeds, speeds, Complex.ext_iff]

private theorem seeds_equal_speed (i j : Fin 3) (h : ‖seeds i‖ = ‖seeds j‖) :
    speeds i = speeds j := by
  fin_cases i <;> fin_cases j <;> simp [seeds, speeds] at h ⊢

private theorem centered_pair : SigmoidSweep.centeredOpposite √2 seeds 0 1 := by
  norm_num [SigmoidSweep.centeredOpposite, seeds, Real.sq_sqrt]

/-- The centered pair contributes equally and the unequal-radius coordinate
vanishes in every local constant relation. -/
theorem three_reading_relation {a : Fin 3 → ℝ} {b x : ℝ}
    (he : ∀ᶠ t in 𝓝 x, ∑ j, a j * logisticTurns (· ^ 2) 1 2 √2 1
      ‖SigmoidSweep.sweep seeds speeds t j - 1‖ = b) : a 0 = a 1 ∧ a 2 = 0 := by
  have heq i (_ : i ∈ (Finset.univ : Finset (Fin 3))) j
      (_ : j ∈ (Finset.univ : Finset (Fin 3))) :=
    seeds_equal_speed i j
  refine ⟨SigmoidSweep.antipodal_coeff one_ne_zero (by decide) one_ne_zero seeds_injective.injOn
    (fun j _ ↦ seeds_active j) heq he (by simp) (by simp) centered_pair,
    SigmoidSweep.coeff_eq_zero one_ne_zero (by decide) one_ne_zero seeds_injective.injOn
      (fun j _ ↦ seeds_active j) heq he (by simp) ?_⟩
  intro j _ hj
  have hR := hj.2
  norm_num [seeds, Complex.norm_two, Real.sq_sqrt] at hR

/-- Opposite speeds at a common radius can make two unpaired readings
identical, as witnessed by conjugate initial points. -/
theorem opposite_speed_obstruction :
    let z : Bool → ℂ := fun j ↦ if j then 1 + I else 1 - I
    let v : Bool → ℝ := fun j ↦ if j then 1 else -1
    (∀ i j, ¬SigmoidSweep.centeredOpposite 0 z i j) ∧
    ‖z true‖ = ‖z false‖ ∧ v true ≠ v false ∧ z true ≠ z false ∧
    ∀ t : ℝ, logisticTurns (· ^ 2) 1 2 0 1 ‖SigmoidSweep.sweep z v t true - 1‖ -
      logisticTurns (· ^ 2) 1 2 0 1 ‖SigmoidSweep.sweep z v t false - 1‖ = 0 := by
  dsimp only
  have hc : conj (1 + I) = 1 - I := by simp [sub_eq_add_neg]
  refine ⟨?_, ?_, by norm_num, by norm_num [Complex.ext_iff], fun t ↦ ?_⟩
  · intro i j he
    have h := he.2
    norm_num at h
    linarith [sq_nonneg ‖if i then (1 : ℂ) + I else 1 - I‖]
  · simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← hc, norm_conj]
  · have h : conj (SigmoidSweep.sweep (fun j ↦ if j then 1 + I else 1 - I)
        (fun j ↦ if j then 1 else -1) t true) =
        SigmoidSweep.sweep (fun j ↦ if j then 1 + I else 1 - I)
          (fun j ↦ if j then 1 else -1) t false := by
      simp only [SigmoidSweep.sweep, ite_true, Bool.false_eq_true, ite_false, one_mul,
        map_mul, ← exp_conj, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg, hc]
    rw [← h, ← map_one (conj : ℂ →+* ℂ), ← map_sub, norm_conj, map_one, sub_self]

/-- One verified irrational turn gives a whole coordinate plane in the mixed
configuration's forward closure, including at the centered antipodal weight. -/
theorem centered_mixed_fibre :
    let f : ℝ → ℝ := fun r ↦ √2 * r
    let g := logisticTurns (· ^ 2) 1 2 √2 1
    ∃ y : Fin 3 → ℂ, Function.Injective y ∧ ∀ p : ℂ,
      Function.update y 0 p ∈ closure (range (fun l i ↦ forwardWord f g l (seeds i))) := by
  let f : ℝ → ℝ := fun r ↦ √2 * r
  let g := logisticTurns (· ^ 2) 1 2 √2 1
  let K := closure (range (fun l i ↦ forwardWord f g l (seeds i)))
  have hcf : Continuous f := continuous_const.mul continuous_id
  have hcg : Continuous g := continuous_logisticTurns (continuous_id.pow 2) (by decide) _ _ _
  have hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K := by
    refine MapsTo.closure ?_
      (continuous_pi fun i ↦ (continuous_twist hcf 0).comp (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [false], funext fun i ↦ forwardWord_append _ _ _ _ _⟩
  have hT : MapsTo (fun y i ↦ twist 1 g (y i)) K K := by
    refine MapsTo.closure ?_
      (continuous_pi fun i ↦ (continuous_twist hcg 1).comp (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [true], funext fun i ↦ forwardWord_append _ _ _ _ _⟩
  exact SigmoidSweep.exists_fibre_of_left_irrational isClosed_closure hL hT hcf
    (fun _ _ _ _ he ↦ mul_left_cancel₀ (by positivity : (√2 : ℝ) ≠ 0) he)
    one_ne_zero (by decide) one_ne_zero (z := seeds) (subset_closure ⟨[], rfl⟩) seeds_injective
    (i := 0) (seeds_active 0).1 (by simpa [f, seeds] using irrational_sqrt_two)

/-- The joint-density theorem applies to the same distinct mixed-radius
configuration once the one-point access hypothesis holds. -/
theorem mixed_dense_of_access (ha : IrrationalAccess (fun r ↦ √2 * r)
    (logisticTurns (· ^ 2) 1 2 √2 1)) :
    DenseRange (fun l i ↦ forwardWord (fun r ↦ √2 * r)
      (logisticTurns (· ^ 2) 1 2 √2 1) l (seeds i)) :=
  denseRange_forwardWord_logistic_of_irrationalAccess (continuous_const.mul continuous_id)
    (fun _ _ _ _ he ↦ mul_left_cancel₀ (by positivity : (√2 : ℝ) ≠ 0) he)
    one_ne_zero (by decide) one_ne_zero ha seeds_injective

end

#check SigmoidPoles.free_pair
#print axioms SigmoidSweep.exists_centered_opposite_of_local
#print axioms SigmoidSweep.coeff_eq_zero
#print axioms SigmoidSweep.antipodal_coeff
#print axioms SigmoidSweep.right_circle_of_sweep
#print axioms SigmoidSweep.fibre_of_right_circle
#print axioms SigmoidSweep.exists_fibre_of_left_irrational
#print axioms SigmoidSweep.exists_left_irrational_of_right
#print axioms denseRange_forwardWord_logistic_of_irrationalAccess
#print axioms three_reading_relation
#print axioms opposite_speed_obstruction
#print axioms centered_mixed_fibre
#print axioms mixed_dense_of_access

end SigmoidSweepChecks
