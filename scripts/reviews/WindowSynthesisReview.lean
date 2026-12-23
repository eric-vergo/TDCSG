/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Controls for strict returns and registered observations

Monomials test each Taylor degree. Opposite tips test the distinction between
a common observation radius and the radius of strict motion.
-/

open Filter Set Topology Polynomial MeasureTheory
open TDCSG TDCSG.Continuation TDCSG.Continuation.ReturnGermLimit TDCSG.CriticalRadius
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitMeter
open TDCSG.Walls.StarModel TDCSG.Physics.TwoSites

namespace WindowSynthesisReview

/-- The germ of a monomial at zero, including the constant term. -/
noncomputable def powerGerm (k : ℕ) : HolGerm 0 :=
  .of (f := fun z : ℂ ↦ z ^ k) (analyticAt_id.pow k)

theorem coeff_powerGerm (k j : ℕ) : (powerGerm k).coeff j = if j = k then 1 else 0 := by
  suffices (powerGerm k).coeff = fun i ↦ if i = k then 1 else 0 from congrFun this j
  apply HolGerm.coeff_eq
  refine Eventually.of_forall fun z ↦ (hasSum_ite_eq k (z ^ k)).congr_fun ?_
  intro i
  by_cases h : i = k <;> simp [h]

theorem constant_powerGerm (k : ℕ) : (powerGerm k).val.IsConstant ↔ k = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    change (fun z : ℂ ↦ z ^ k) =ᶠ[𝓝 0] fun _ ↦ c at hc
    by_contra hk
    obtain ⟨z, hz, hne⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    exact pow_ne_zero k (show z ≠ 0 from hne)
      (hz.trans (hc.eq_of_nhds.symm.trans (zero_pow hk)))
  · rintro rfl
    exact Germ.isConstant_coe (b := 1) fun _ ↦ pow_zero _

/-- At the same radius, degrees 5 and 7 pass complementary coefficient tests.
Degree 35 passes both while failing both representative tests. -/
theorem simultaneous_tests (k : ℕ) :
    PathIndependent 5 4 (powerGerm k) ∧ PathIndependent 7 4 (powerGerm k) ∧
    (CoeffContinuous 5 4 (powerGerm k) ↔ 5 ∣ k) ∧
    (CoeffContinuous 7 4 (powerGerm k) ↔ 7 ∣ k) ∧
    (LocalRepresentative 5 4 (powerGerm k) ↔ k = 0) ∧
    (LocalRepresentative 7 4 (powerGerm k) ↔ k = 0) := by
  have h₀ : seedThreshold 5 0 ≤ criticalRadius 5 := zero_mem_closedSublevel le_rfl
  obtain ⟨h₅, h₅'⟩ := five (h₀.trans_lt critical_lt_four) (powerGerm k)
  obtain ⟨hp, h₇, h₇'⟩ := seven (s := 4) (by norm_num) (powerGerm k)
  refine ⟨odd_pathIndependent (by decide) _, hp, ?_, ?_, h₅'.trans (constant_powerGerm k),
    h₇'.trans (constant_powerGerm k)⟩
  · simp [h₅, coeff_powerGerm]
  · simp [h₇, coeff_powerGerm]

/-- One fixed discrepancy in a forbidden coefficient recurs at nonzero endpoints. -/
theorem punctured_gap {k : ℕ} (hk : ¬ 7 ∣ k) :
    ∃ ε > (0 : ℝ), ∃ᶠ y in 𝓝 (0 : ℂ), y ≠ 0 ∧ ∃ a : Motion 7 2 0 y,
      dist ((a.transport (powerGerm k)).coeff k) ((powerGerm k).coeff k) = ε := by
  let u := Letter.factor 7 .a
  have hu : IsPrimitiveRoot u 7 := isPrimitiveRoot_factor (by decide)
  have hne : u⁻¹ ^ k ≠ 1 := by rwa [inv_pow, ne_eq, inv_eq_one, hu.pow_eq_one_iff_dvd]
  refine ⟨_, dist_pos.mpr hne, (seven_returns (s := 2) (by norm_num)
    hu.pow_eq_one (hu.ne_one (by decide))).mono ?_⟩
  rintro y ⟨hy, a, ha⟩
  exact ⟨hy, a, by simp [coeff_transport, coeff_powerGerm, ha]⟩

/-- At first contact all monomials admit a representative. -/
theorem contact (k : ℕ) : LocalRepresentative 7 1 (powerGerm k) := by
  refine (representative_iff_of_isolated (by decide) ?_ _).mpr (odd_pathIndependent (by decide) _)
  have ho : strictOrbit 7 1 0 = {0} := strictOrbit_outside_openUnion (by decide)
    (by simp [Supercritical.openUnion, Metric.mem_ball, leftCenter, rightCenter])
  rw [ho]
  exact fun h ↦ Infinite.of_accPt h (finite_singleton _)

/-- A single algebraic contraction supplies all these motions and a valid
positive real argument for the polynomial chain test. -/
theorem return_scale :
    ∃ c : ℂ, 0 < ‖c‖ ∧ ‖c‖ < 1 ∧
      (∀ k : ℕ, ∃ a : Motion 7 2 0 (c ^ k * (1 - Letter.factor 7 .a)),
        a.slope = Letter.factor 7 .a) ∧
      ¬ IsAlgebraic ℚ (Mahler.weighted 7 (X ^ 5) ‖c‖) := by
  obtain ⟨c, ha, h₀, h₁, hc⟩ := seven_scales (s := 2) (by norm_num)
  refine ⟨c, h₀, h₁, hc _ (isPrimitiveRoot_factor (by decide : 7 ≠ 0)).pow_eq_one, ?_⟩
  rw [Mahler.isAlgebraic_weighted_iff_chainTest (by decide) (by simp [coeff_X_pow])
    ⟨h₀, h₁⟩ (IntervalWalk.isAlgebraic_norm ha), Mahler.chainTest_eq_true_iff (by decide)]
  intro h
  have he := h 5 (by decide) (by decide)
  simp [Mahler.chainCoeff_X_pow_of_not_dvd (by decide : ¬ 7 ∣ 5)] at he

private theorem threshold_left : seedThreshold 5 (-5) = 4 := by
  rw [seedThreshold_neg, threshold_five]

/-- The correct translation from the right tip chart to the left one is
unique even if the common erasure hides the two observed sites. -/
theorem tip_translation {E : Set ℂ} (hE : ¬ RelativelyDense E) (u : ℂ) :
    (fun z ↦ z + u) '' sample 5 0 4 \ E = sample (-5) 0 4 \ E ↔ u = internal cosetOffset := by
  rw [five_alignment_iff critical_lt_four threshold_left.le threshold_five.le hE]
  constructor
  · rintro ⟨b, hb, he, rfl⟩
    rw [endpoint_zero_index] at he
    have hp : proj b = proj cosetOffset := by
      rw [proj_cosetOffset]
      linear_combination he / 2
    rw [eq_of_weight_proj (hb.trans weight_cosetOffset.symm) hp]
  · rintro rfl
    exact ⟨_, weight_cosetOffset, by norm_num [proj_cosetOffset], rfl⟩

/-- At the origin, even a translated registered chart cannot fake an exact
primitive loop outside a common erasure with arbitrarily large holes. -/
theorem origin_mismatch {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    ¬ ∃ u, (fun z ↦ z + u) '' sample 0 0 4 \ E = sample 0 1 4 \ E := by
  have h₀ : seedThreshold 5 0 ≤ criticalRadius 5 := zero_mem_closedSublevel le_rfl
  have h := h₀.trans_lt critical_lt_four
  rw [← five_chart_iff critical_lt_four h.le h.le h h hE]
  rintro ⟨a, ha⟩
  rw [odd_loop (by decide) a] at ha
  have hp : IsPrimitiveRoot (dir 1) 5 := isPrimitiveRoot_zeta.pow_of_coprime _ (by decide)
  exact hp.ne_one (by decide) ha.symm

/-- An occupied pair at the two tips does not guarantee strict motion at
radius four. Every larger radius works, even though the two radius-four
windows at that displacement have overlap of zero area. -/
theorem tip_threshold :
    (∃ t, t ∈ sample (-5) 0 4 ∧ t - internal cosetOffset ∈ sample (-5) 0 4) ∧
    (∀ s : ℝ, (∃ a : Motion 5 s (-5) 5, a.slope = 1) ↔ 4 < s) ∧
    volume (overlap 4 4 10) = 0 := by
  have ht := (tip_pair_iff threshold_left.le 0 weight_cosetOffset).mpr
    (by norm_num [proj_cosetOffset])
  refine ⟨⟨_, ht⟩, fun s ↦ ⟨?_, ?_⟩, by simp [overlap_four_four]⟩
  · rintro ⟨a, -⟩
    by_contra! h
    have hm := (motion_iff (by decide)).mp ⟨a⟩
    have hs : (-5 : ℂ) ∉ Supercritical.openUnion s := by
      have hl : dist (-5 : ℂ) leftCenter = 4 := by norm_num [dist_eq_norm, leftCenter]
      have hr : dist (-5 : ℂ) rightCenter = 6 := by norm_num [dist_eq_norm, rightCenter]
      simp [Supercritical.openUnion, Metric.mem_ball, hl, hr, h, show s ≤ 6 by linarith]
    rw [strictOrbit_outside_openUnion (by decide) hs] at hm
    norm_num at hm
  · intro hs
    simpa using (five_tip_iff threshold_left.le hs 0).mpr ⟨_, ht⟩

#print axioms coeff_powerGerm
#print axioms constant_powerGerm
#print axioms simultaneous_tests
#print axioms punctured_gap
#print axioms contact
#print axioms return_scale
#print axioms tip_translation
#print axioms origin_mismatch
#print axioms tip_threshold
#print axioms ReturnGermLimit.coeff_iff_eventually
#print axioms ReturnGermLimit.representative_iff
#print axioms ReturnGermLimit.seven
#print axioms ReturnGermLimit.five
#print axioms ReturnGermLimit.five_path_iff
#print axioms ReturnGermLimit.five_isolated

end WindowSynthesisReview
