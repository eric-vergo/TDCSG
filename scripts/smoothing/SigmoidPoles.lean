/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing

/-! Downstream checks for fixed simultaneous logistic orbits. -/

open TDCSG.Smoothing Complex Metric Set
open scoped Real ComplexConjugate

namespace SigmoidPolesChecks

noncomputable section

/-- Left profile giving an irrational turn on the unit circle. -/
def left := logisticTurns (· ^ 2) 1 2 0 (1 / Real.log √2)

/-- The threshold is centered on the entire left unit circle. -/
def right := logisticTurns (· ^ 2) 1 2 √2 1

/-- Conjugate starting points with an antipodal obstruction. -/
def pair (b : Bool) : ℂ := if b then I else -I

/-- Two antipodal pairs, one starting at the right center. -/
def cross : Fin 4 → ℂ := ![1, -1, I, -I]

theorem width_pos : 0 < 1 / Real.log √2 := by
  have hp : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact one_div_pos.mpr (Real.log_pos hp)

theorem cross_geometry : Function.Injective cross ∧ ∀ i, ‖cross i‖ = 1 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cross, Complex.ext_iff]
  · intro i
    fin_cases i <;> simp [cross]

theorem calibration :
    left 1 = (√2 - 1) / 2 ∧ Irrational (left 1) ∧
      SmallTurns left ∧ SmallTurns right := by
  have h : 0 < √2 := by positivity
  have he : left 1 = (√2 - 1) / 2 := by
    simp [left, logisticTurns, Real.exp_log h]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨he, ?_, smallTurns_logisticTurns (by norm_num) (by decide) _ _,
    smallTurns_logisticTurns (by norm_num) (by decide) _ _⟩
  rw [he]
  simpa using (irrational_sqrt_two.sub_intCast 1).div_intCast (by decide : (2 : ℤ) ≠ 0)

theorem unit_seeds {ι : Type*} [Finite ι] (z : ι → ℂ)
    (hd : Function.Injective z) (hz : ∀ i, ‖z i‖ = 1) :
    DenseRange (fun l i ↦ forwardWord left right l (z i)) := by
  exact denseRange_forwardWord_logistic_on_circle
    (continuous_logisticTurns (continuous_id.pow 2) (by decide) _ _ _)
    (injOn_logisticTurns (fun _ ha _ hb he ↦ (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp he)
      (by norm_num) (by decide) width_pos.ne') hd zero_lt_one hz calibration.2.1
    (by norm_num) (by decide) (by norm_num)

/-- The initial left and right turn vectors both have the relation
with coefficients one and minus one. Every common left phase also
leaves an integer relation among the new right turns. -/
theorem resonant_dense :
    pair false = conj (pair true) ∧ pair false ≠ pair true ∧
      left ‖pair false‖ = left ‖pair true‖ ∧
      right ‖pair false - 1‖ = right ‖pair true - 1‖ ∧
      (∀ t : ℝ, ∃ k : Bool → ℤ, k ≠ 0 ∧
        ∑ i, (k i : ℝ) * right ‖exp (t * I) * pair i - 1‖ = 1) ∧
      DenseRange (fun l i ↦ forwardWord left right l (pair i)) := by
  have hn : pair false ≠ pair true := by norm_num [pair, Complex.ext_iff]
  have hc : pair false = conj (pair true) := by simp [pair]
  have hr (b) : ‖pair b‖ = 1 := by cases b <;> simp [pair]
  refine ⟨hc, hn, by rw [hr, hr], ?_, ?_, unit_seeds _ ?_ hr⟩
  · rw [hc, ← map_one (conj : ℂ →+* ℂ), ← map_sub, norm_conj, map_one]
  · exact SigmoidPoles.locked_angles (by decide : 2 ≠ 0) 1 hr
      (by norm_num [Real.sq_sqrt] : (1 : ℝ) ^ 2 + 1 = (√2) ^ 2)
      (by decide : true ≠ false) rfl
  · intro a b
    cases a <;> cases b <;> simp [hn, hn.symm]

/-- The right center and multiple antipodal pairs are allowed. Targets
can coincide, and the approximation uses one common finite word. -/
theorem cross_targets (w : Fin 4 → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l, ∀ i, dist (forwardWord left right l (cross i)) (w i) < ε := by
  obtain ⟨l, hl⟩ := (unit_seeds _ cross_geometry.1 cross_geometry.2).exists_dist_lt w hε
  exact ⟨l, (dist_pi_lt_iff hε).mp (by simpa only [dist_comm w] using hl)⟩

/-- At zero turning radius a dense set of single sweeps unlocks the
same four points while avoiding the right center. -/
theorem cross_unlocked :
    Dense {t : ℝ | (∀ i, exp (t * I) * cross i ≠ 1) ∧ ∀ k : Fin 4 → ℤ,
      (∃ m : ℤ, ∑ i, (k i : ℝ) * left ‖exp (t * I) * cross i - 1‖ = m) → k = 0} := by
  exact SigmoidPoles.dense_free_angles (by norm_num) (by decide)
    width_pos.ne' zero_lt_one cross_geometry.2 cross_geometry.1 (.inl (by norm_num))

#print axioms SigmoidPoles.exists_exclusive_zero
#print axioms SigmoidPoles.coeff_eq_zero
#print axioms SigmoidPoles.independent
#print axioms SigmoidPoles.weight_add_opposite
#print axioms SigmoidPoles.dense_of_local_relations
#print axioms SigmoidPoles.displace_of_local
#print axioms SigmoidPoles.common_left
#print axioms SigmoidPoles.continuous_swing
#print axioms SigmoidPoles.swing_zero
#print axioms SigmoidPoles.swing_of_varying_radius
#print axioms SigmoidPoles.antipodal_sum
#print axioms SigmoidPoles.dense_free_angles
#print axioms SigmoidPoles.locked_angles
#print axioms SigmoidPoles.right_single
#print axioms SigmoidPoles.antipodal_coeff
#print axioms SigmoidPoles.right_opposite
#print axioms SigmoidPoles.independent_left
#print axioms SigmoidPoles.product_of_independent
#print axioms denseRange_forwardWord_logistic_on_circle
#print axioms width_pos
#print axioms cross_geometry
#print axioms calibration
#print axioms unit_seeds
#print axioms resonant_dense
#print axioms cross_targets
#print axioms cross_unlocked

end

end SigmoidPolesChecks
