/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Checks on placement at fixed and varying slopes

Run with `lake env lean scripts/critical-radius/SturmianScale.lean`.
-/

open Set Submodule TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Suspension TDCSG.Family CubicRank Scale

namespace SturmianScaleChecks

/-- The two directions are tested with determinant two, beyond integer basis changes. -/
theorem half_slope {n : ℕ} (hn : n ≠ 0) : Small n alpha ↔ Small n (alpha / 2) := by
  have hi : Irrational (alpha / 2) := by
    simpa using alpha_irrational.div_natCast (show (2 : ℕ) ≠ 0 by decide)
  exact small_iff_related hn alpha_mem_Ioo hi
    ⟨by linarith [alpha_mem_Ioo.1], by linarith [alpha_mem_Ioo.2]⟩
    ⟨1, 0, 0, 2, by norm_num, by norm_num⟩

/-- A genuinely feasible slope at five gives the endpoint alternative. -/
theorem golden : Supports 5 alpha (criticalRadius 5) ∨ Small 5 alpha := by
  apply (infimum_iff (by decide) alpha_irrational alpha_mem_Ioo).mp
  exact QuarticTracks.equal (by decide) alpha_irrational alpha_mem_Ioo
    ((alpha_mem_iff (by decide)).mpr (by decide))

/-- A concrete cubic slope with a fractional part strictly inside the unit interval. -/
noncomputable def sevenSlope : ℝ := Int.fract (2 * (Letter.factor 7 .a).re)

theorem seven_spec :
    Irrational sevenSlope ∧ sevenSlope ∈ Ioo 0 1 ∧ (sevenSlope : ℂ) ∈ cyclotomicField 7 := by
  have hi : Irrational sevenSlope :=
    (irrational_two_mul_re_factor (n := 7) (by decide)).sub_intCast _
  have hq : Letter.factor 7 .a ∈ cyclotomicField 7 :=
    IntermediateField.subset_adjoin _ _ (mem_singleton _)
  refine ⟨hi, ⟨lt_of_le_of_ne (Int.fract_nonneg _) hi.ne_zero.symm, Int.fract_lt_one _⟩, ?_⟩
  rw [sevenSlope, Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast, ← Complex.add_conj,
    ← Complex.inv_eq_conj (Letter.norm_factor 7 .a)]
  exact sub_mem (add_mem hq (inv_mem hq)) (intCast_mem _ _)

/-- Varying slopes can approach every interval with arbitrarily short pairs
even in a dense rank-four example where the fixed slope has a positive gap. -/
theorem rank_four_control :
    ∃ S : Finset ℂ, Module.finrank ℚ (span ℚ (S : Set ℂ)) = 4 ∧
      Dense (span ℤ (S : Set ℂ) : Set ℂ) ∧ Gap (S : Set ℂ) sevenSlope ∧
      ∀ u v : ℝ, u < v → ∀ ε > 0, ∃ b ∈ Ioo u v, Unimodular sevenSlope b ∧
        ∃ d ∈ span ℤ (S : Set ℂ), d ≠ 0 ∧ ‖d‖ < ε ∧ b • d ∈ span ℤ (S : Set ℂ) := by
  obtain ⟨S, hs, hr, hd, hl⟩ := exists_dense_rank_four (N := 7) (by decide) (by decide)
  obtain ⟨ha, -, hk⟩ := seven_spec
  have hsize : ∀ x ∈ (S : Set ℂ), ∃ H, CyclotomicSize 7 H x := hs
  have he : span ℚ (S : Set ℂ) ≤ (cyclotomicField 7).toSubmodule := by
    apply span_le.mpr
    intro x hx
    exact (hsize _ hx).choose_spec.mem_field
  obtain ⟨x, hx, hx₀, hy⟩ := exists_pair_of_rank (by decide) (by decide) he hk ha.ne_zero hr.ge
  exact ⟨S, hr, hd, (gap_iff_not_line (by decide) (by decide) hsize ha hk).mpr hl,
    fun _ _ huv _ hε ↦ small_of_pair ha huv hε hx hx₀ hy⟩

theorem no_golden_seven (s : ℝ) : ¬ Supports 7 alpha s :=
  fun h ↦ (by decide : ¬5 ∣ 7) ((alpha_mem_iff (by decide)).mp
    (h.slope (by decide) alpha_irrational alpha_mem_Ioo))

/-- At the switching phase, every finite golden prefix can still be realized
under the nonalgebraicity hypothesis. The full golden record is excluded. -/
theorem seven_prefix (ht : ¬ IsAlgebraic ℚ (criticalRadius 7))
    {s : ℝ} (hs : criticalRadius 7 < s) (N : ℕ) :
    ¬ Supports 7 alpha s ∧
    ∃ b ∈ Ioo alpha 1, Unimodular sevenSlope b ∧ Irrational b ∧ Supports 7 b s ∧
      ∀ i < N, bit b (1 - alpha) i = bit alpha (1 - alpha) i := by
  obtain ⟨ha, -, hk⟩ := seven_spec
  exact ⟨no_golden_seven s, prefix_realization (by decide) (by decide) ht ha hk hs
    ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩ _ _⟩

theorem seven_fixed (ht : ¬ IsAlgebraic ℚ (criticalRadius 7)) :
    Placement 7 ↔ Infimum 7 sevenSlope :=
  placement_iff (by decide) (by decide) ht seven_spec.1 seven_spec.2.1 seven_spec.2.2

theorem seven_missed (hi : Infimum 7 sevenSlope)
    (hm : ¬ Supports 7 sevenSlope (criticalRadius 7)) : Placement 7 :=
  placement_of_missed (by decide) (by decide) seven_spec.1 seven_spec.2.1 hi hm

theorem seven_noncollapse (h : ∃ ε > 0, ∀ t > criticalRadius 7,
    ∃ d, ε ≤ ‖d‖ ∧ AtScale 7 sevenSlope t d) :
    IsAlgebraic ℚ (criticalRadius 7) ∧ (criticalRadius 7 : ℂ) ^ 2 ∈ cyclotomicField 7 :=
  ((attained_iff (by decide) seven_spec.1 seven_spec.2.1).mpr h).algebraic
    (by decide) seven_spec.1 seven_spec.2.1

theorem uniform_seven (ht : ¬ IsAlgebraic ℚ (criticalRadius 7)) :
    ∃ t > criticalRadius 7, ∀ a, Irrational a → a ∈ Ioo 0 1 →
      ∀ d, AtScale 7 a t d → ‖d‖ < (1 : ℝ) / 100 :=
  collapse (by decide) ht (by norm_num)

/-- At seven a nonidentity loop at arbitrarily small scales suffices.
No algebraicity hypothesis is used. -/
theorem seven_loops (h : ∀ ε > 0, ∃ p u, FrameChain 7 (criticalRadius 7) ε p p u ∧ u ≠ 1) :
    Placement 7 := by
  by_contra hg
  obtain ⟨ε, hε, he⟩ := seven_holonomy hg
  obtain ⟨p, u, hc, hu⟩ := h ε hε
  exact hu (he p u hc)

/-- At a single strict enlargement a failed placement forces trivial
loop factors at every infinite seed of the enlarged system. -/
theorem seven_thick (h : ¬ Placement 7) :
    ∃ s > criticalRadius 7, ∃ ε > 0, ∀ p u, FrameChain 7 s ε p p u → u = 1 := by
  obtain ⟨s, hs, ε, hε, f, hf, he⟩ := thick_orientation (by decide) (by decide) h
  refine ⟨s, hs, ε, hε, fun p u hc ↦ ?_⟩
  have hne : f p ≠ 0 := fun h ↦ by simpa [h] using hf p
  have hu : u ^ 6 = 1 := mul_right_cancel₀ hne ((he p p u hc).symm.trans (one_mul _).symm)
  have hpow := hc.pow_eq_one
  rwa [show 7 = 6 + 1 by decide, pow_succ, hu, one_mul] at hpow

theorem four_orders {n : ℕ} (hn : n ∈ ({7, 9, 14, 18} : Finset ℕ)) (h : ¬ Placement n) :
    ∃ ε > 0, ∀ p u, FrameChain n (criticalRadius n) ε p p u → u ^ 6 = 1 := by
  have h' : 3 ≤ n ∧ n.totient = 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  exact holonomy h'.1 h'.2 h

end SturmianScaleChecks

#print axioms TDCSG.CriticalRadius.Sturmian.Scale.AtScale.mono
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.supports_iff
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.Supports.infinite
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.Supports.slope
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.Supports.algebraic
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.infimum_iff_above
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.finite_menu
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.persist
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.attained_iff
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.collapse
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.infimum_iff

#print axioms TDCSG.CriticalRadius.Sturmian.Scale.mem_shifts_iff
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.words_of_span
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.Related.symm
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.Small.transfer
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.small_iff_related
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.related_of_cubic
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.placement_of_missed
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.placement_iff

#print axioms TDCSG.CriticalRadius.Sturmian.Scale.uniform_gap
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.holonomy
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.seven_holonomy
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.enlarged_holonomy
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.orientation
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.stable_space
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.transport
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.descend
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.thick_holonomy
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.thick_orientation

#print axioms TDCSG.CriticalRadius.Sturmian.Scale.Unimodular.irrational
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.aim
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.small_of_pair
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.dense_at_seed
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.dense
#print axioms TDCSG.CriticalRadius.Sturmian.Scale.prefix_realization

#print axioms SturmianScaleChecks.half_slope
#print axioms SturmianScaleChecks.golden
#print axioms SturmianScaleChecks.seven_spec
#print axioms SturmianScaleChecks.rank_four_control
#print axioms SturmianScaleChecks.no_golden_seven
#print axioms SturmianScaleChecks.seven_prefix
#print axioms SturmianScaleChecks.seven_fixed
#print axioms SturmianScaleChecks.seven_missed
#print axioms SturmianScaleChecks.seven_noncollapse
#print axioms SturmianScaleChecks.uniform_seven
#print axioms SturmianScaleChecks.seven_loops
#print axioms SturmianScaleChecks.seven_thick
#print axioms SturmianScaleChecks.four_orders
#print axioms TDCSG.CriticalRadius.eventually_approx_activeTurn
#print axioms TDCSG.CriticalRadius.frameChain_of_near_valid_word
