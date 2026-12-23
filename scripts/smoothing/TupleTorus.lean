/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing.Profiles
import TDCSG.Smoothing.TupleTorusMotion
import Mathlib.Tactic.NormNum.Irrational

/-!
# Resonant turns and fixed logistic seeds

Run `lake env lean scripts/smoothing/TupleTorus.lean`.
-/

open TDCSG.Smoothing UnitAddTorus Set Metric
open scoped Real

namespace TupleTorusChecks

/-- A resonant pair can approximate every phase pair `(s, 2 * s)`. -/
theorem resonant_line (s : ℝ) :
    (fun i ↦ ((![s, 2 * s] : Fin 2 → ℝ) i : AddCircle (1 : ℝ))) ∈
      closure (range (fun n : ℕ ↦
        n • (fun i ↦ ((![√2, 2 * √2] : Fin 2 → ℝ) i : AddCircle (1 : ℝ))))) := by
  refine (mem_closure_range_nsmul_coe_real_iff _ _).mpr fun k ⟨m, hm⟩ ↦ ⟨0, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hm ⊢
  have he : ((k 0 + 2 * k 1 : ℤ) : ℝ) * √2 = m := by
    push_cast
    linear_combination hm
  have hk : k 0 + 2 * k 1 = 0 := by
    by_contra h
    exact (irrational_sqrt_two.intCast_mul h).ne_int m he
  have hcast : ((k 0 : ℤ) : ℝ) + 2 * (k 1 : ℝ) = 0 := by exact_mod_cast hk
  linear_combination s * hcast

/-- The individual phase circles are dense, while the pair misses this
target by the character with coefficients `(-2, 1)`. -/
theorem resonant_misses_half :
    (fun i ↦ ((![0, 1 / 2] : Fin 2 → ℝ) i : AddCircle (1 : ℝ))) ∉
      closure (range (fun n : ℕ ↦
        n • (fun i ↦ ((![√2, 2 * √2] : Fin 2 → ℝ) i : AddCircle (1 : ℝ))))) := by
  intro h
  obtain ⟨m, hm⟩ := (mem_closure_range_nsmul_coe_real_iff _ _).mp h ![-2, 1]
    ⟨0, by norm_num [Fin.sum_univ_two]⟩
  have he : (1 : ℝ) / 2 = m := by simpa [Fin.sum_univ_two] using hm
  have hlo : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega

/-- The first coordinate can make a full turn in the closed forward orbit
while the second stays fixed at its integer turn. -/
theorem irrational_coordinate_with_fixed_integer_turn :
    let z : Fin 2 → ℂ := ![(√2 : ℝ), 1]
    ∃ w : ℝ → Fin 2 → ℂ, Continuous w ∧ w 0 = z ∧
      (∀ s, w s ∈ closure (range (fun (n : ℕ) i ↦ (twist 0 id)^[n] (z i)))) ∧
      (∀ s, w s 0 = phase s * (√2 : ℝ)) ∧ (∀ s, w s 1 = 1) := by
  intro z
  have h₀ : id ‖z 0 - 0‖ = √2 := by
    change ‖((√2 : ℝ) : ℂ) - 0‖ = √2
    simp
  have h₁ : id ‖z 1 - 0‖ = 1 := by
    change ‖(1 : ℂ) - 0‖ = 1
    simp
  have hi : id ‖z 0 - 0‖ ∉ Submodule.span ℚ (insert 1
      ((fun j ↦ id ‖z j - 0‖) '' ({1} : Set (Fin 2)))) := by
    rw [h₀, image_singleton, h₁, insert_eq_of_mem (mem_singleton _)]
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨w, hw, hw₀, hmem, hmove, hfix⟩ :=
    exists_twist_orbit_curve_of_notMem_turn_span 0 id z {1} 0 hi
  exact ⟨w, hw, hw₀, hmem, fun s ↦ by simpa [z] using hmove s,
    fun s ↦ by simpa [z] using hfix s 1 (mem_singleton _)⟩

private theorem sqrt_two_three_no_relation {a b m : ℤ}
    (h : (a : ℝ) * √2 + b * √3 = m) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst a
    refine ⟨rfl, ?_⟩
    by_contra hb
    exact ((show Irrational √3 by norm_num).intCast_mul hb).ne_int m (by simpa using h)
  · by_cases hb : b = 0
    · subst b
      exact False.elim ((irrational_sqrt_two.intCast_mul ha).ne_int m (by simpa using h))
    · have hprod : √2 * √3 = √6 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hexp :
          ((a : ℝ) * √2 + (b : ℝ) * √3) ^ 2 =
            2 * (a : ℝ) ^ 2 + 3 * (b : ℝ) ^ 2 + 2 * (a : ℝ) * b * √6 := by
        calc
          _ = (a : ℝ) ^ 2 * (√2) ^ 2 + (b : ℝ) ^ 2 * (√3) ^ 2 +
              2 * (a : ℝ) * b * (√2 * √3) := by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), hprod]; ring
      have he : ((2 * a * b : ℤ) : ℝ) * √6 = ((m ^ 2 - 2 * a ^ 2 - 3 * b ^ 2 : ℤ) : ℝ) := by
        push_cast
        rw [h] at hexp
        linear_combination -hexp
      exact False.elim (((show Irrational √6 by norm_num).intCast_mul
        (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)).ne_int _ he)

/-- Positive squared-radius logistic turns of order two, with zero turning
radius and unit width in squared radius. -/
noncomputable def logisticProfile : ℝ → ℝ := logisticTurns (· ^ 2) 1 2 0 1

private noncomputable def seedRadius (a : ℝ) : ℝ := √(Real.log (4 / a - 1))

private theorem one_lt_seedArgument {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    1 < 4 / a - 1 := by
  have h : 2 < 4 / a := (lt_div_iff₀ ha).mpr (by linarith)
  linarith

private theorem seedRadius_pos {a : ℝ} (ha : 0 < a) (ha' : a < 2) : 0 < seedRadius a :=
  Real.sqrt_pos.mpr (Real.log_pos (one_lt_seedArgument ha ha'))

private theorem profile_seedRadius {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    logisticProfile ‖(seedRadius a : ℂ)‖ = a / 8 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (seedRadius_pos ha ha')]
  have harg := one_lt_seedArgument ha ha'
  simp only [logisticProfile, logisticTurns, seedRadius, Nat.cast_ofNat, zero_pow (by decide : 2 ≠ 0),
    sub_zero, div_one, Real.sq_sqrt (Real.log_pos harg).le, Real.exp_log (zero_lt_one.trans harg)]
  field_simp
  ring

/-- Fixed distinct logistic seeds with turns `√2 / 8` and `√3 / 8`. -/
noncomputable def logisticSeeds : Fin 2 → ℂ := ![seedRadius √2, seedRadius √3]

/-- One common forward word brings the two fixed seeds arbitrarily close
to any ordered pair of targets for the squared-radius logistic twists. -/
theorem logisticSeeds_forwardWord (w : Fin 2 → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l, ∀ i, dist (forwardWord logisticProfile logisticProfile l (logisticSeeds i)) (w i) < ε := by
  have h₂ : 0 < √2 := by positivity
  have h₃ : 0 < √3 := by positivity
  have h₂' : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₃' : √3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc : Continuous logisticProfile :=
    continuous_logisticTurns (continuous_id.pow 2) (by decide) 1 0 1
  have hi : InjOn logisticProfile (Ioi 0) := injOn_logisticTurns
    (fun _ ha _ hb heq ↦ (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp heq)
    (by norm_num) (by decide) (by norm_num)
  have hz (i : Fin 2) : logisticSeeds i ≠ 0 := by
    fin_cases i
    · change (seedRadius √2 : ℂ) ≠ 0
      exact_mod_cast (seedRadius_pos h₂ h₂').ne'
    · change (seedRadius √3 : ℂ) ≠ 0
      exact_mod_cast (seedRadius_pos h₃ h₃').ne'
  have ha (k : Fin 2 → ℤ)
      (hk : ∃ m : ℤ, ∑ i, (k i : ℝ) * logisticProfile ‖logisticSeeds i‖ = m) : k = 0 := by
    obtain ⟨m, hm⟩ := hk
    simp only [Fin.sum_univ_two, logisticSeeds, Matrix.cons_val_zero,
      Matrix.cons_val_one, profile_seedRadius h₂ h₂', profile_seedRadius h₃ h₃'] at hm
    have he : (k 0 : ℝ) * √2 + (k 1 : ℝ) * √3 = ((8 * m : ℤ) : ℝ) := by
      push_cast
      linear_combination 8 * hm
    obtain ⟨ha, hb⟩ := sqrt_two_three_no_relation he
    funext i
    fin_cases i
    · exact ha
    · exact hb
  obtain ⟨l, hl⟩ := DenseRange.exists_dist_lt
    (denseRange_forwardWord_of_left_no_relation hc hc hi hi logisticSeeds hz ha) w hε
  exact ⟨l, (dist_pi_lt_iff hε).mp (by simpa only [dist_comm w] using hl)⟩

#print axioms UnitAddTorus.mem_closure_range_nsmul_iff
#print axioms UnitAddTorus.denseRange_nsmul_of_no_relation
#print axioms TDCSG.Smoothing.mFourier_coe_real_eq_one_iff
#print axioms TDCSG.Smoothing.mem_closure_range_nsmul_coe_real_iff
#print axioms TDCSG.Smoothing.closure_range_iterate_twist
#print axioms TDCSG.Smoothing.smul_coe_real_mem_closure_range_nsmul
#print axioms TDCSG.Smoothing.denseRange_forwardWord_of_left_no_relation
#print axioms TDCSG.Smoothing.denseRange_forwardWord_of_right_no_relation
#print axioms TDCSG.Smoothing.denseRange_forwardWord_of_mem_closure
#print axioms TDCSG.Smoothing.exists_direction_of_notMem_turn_span
#print axioms TDCSG.Smoothing.exists_twist_orbit_curve_of_notMem_turn_span
#print axioms TDCSG.Smoothing.exists_twist_orbit_curve_of_irrational_turn
#print axioms TDCSG.Smoothing.twist_neg_mem_closure_range_iterate_twist
#print axioms TDCSG.Smoothing.mapsTo_twist_neg_of_isClosed
#print axioms resonant_line
#print axioms resonant_misses_half
#print axioms irrational_coordinate_with_fixed_integer_turn
#print axioms logisticSeeds_forwardWord

end TupleTorusChecks
