/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Checks on strict transport and fivefold chart comparisons

Run with `lake env lean scripts/walls/WindowSynthesis.lean`.
-/

open Filter Set Topology Metric TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Continuation TDCSG.Continuation.ReturnGermLimit TDCSG.Walls.StarModel
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow

namespace WindowSynthesis

local notation "B" => (1.623576155884372 : ℝ)
variable {s : ℝ}

/-- The germ of the monomial at zero. -/
noncomputable def power (m : ℕ) : HolGerm 0 := .of (analyticAt_id.pow m)

noncomputable def zeroGerm : HolGerm 0 := .of (f := fun _ ↦ 0) analyticAt_const

theorem power_coeff (m : ℕ) : (power m).coeff = fun j ↦ if j = m then 1 else 0 := by
  refine HolGerm.coeff_eq _ (Eventually.of_forall fun z ↦ ?_)
  convert hasSum_ite_eq m (z ^ m) using 1
  · funext j
    by_cases hj : j = m <;> simp [hj]
  · rfl

theorem zero_coeff : zeroGerm.coeff = fun _ ↦ 0 := by
  refine HolGerm.coeff_eq _ (Eventually.of_forall fun z ↦ ?_)
  simp

theorem power_tests (hs : B < s) (m : ℕ) :
    (CoeffContinuous 7 s (power m) ↔ 7 ∣ m) ∧
    (LocalRepresentative 7 s (power m) ↔ m = 0) := by
  rw [(seven hs _).2.1, (seven hs _).2.2, power_coeff]
  refine ⟨by simp, ?_⟩
  constructor
  · rintro ⟨c, hc⟩
    by_contra hne
    have h : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ m) univ := fun _ _ ↦ analyticAt_id.pow m
    have he := h.eq_of_eventuallyEq (g := fun _ ↦ c) (fun _ _ ↦ analyticAt_const)
      (z₀ := 0) hc
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    simp [hne] at h₀ h₁
    exact zero_ne_one (h₀.trans h₁.symm)
  rintro rfl
  exact ⟨1, Eventually.of_forall fun z ↦ pow_zero z⟩

/-- The coordinate passes every exact loop test and fails the coefficient test. -/
theorem coordinate (hs : B < s) :
    PathIndependent 7 s (power 1) ∧ ¬ CoeffContinuous 7 s (power 1) :=
  ⟨(seven hs _).1, mt (power_tests hs 1).1.mp (by decide)⟩

/-- The seventh power agrees in all coordinates even at distant endpoints. -/
theorem seventh (hs : B < s) :
    CoeffContinuous 7 s (power 7) ∧ ¬ LocalRepresentative 7 s (power 7) ∧
      ∀ y (a : Motion 7 s 0 y), (a.transport (power 7)).coeff = (power 7).coeff := by
  have h := (power_tests hs 7).1.mpr dvd_rfl
  exact ⟨h, mt (power_tests hs 7).2.mp (by decide),
    fun _ ↦ coeff_eq_of_dvd (by decide) ((seven hs _).2.1.mp h)⟩

/-- At arbitrarily close nonzero endpoints, the order-seven Taylor
remainder for the transported value has normalized size exactly one. -/
theorem seventh_remainder (hs : B < s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (y : ℂ) (a : Motion 7 s 0 y), y ≠ 0 ∧ ‖y‖ < δ ∧
      ‖(a.transport (power 7)).coeff 0 - y ^ 7‖ / ‖y‖ ^ 7 = 1 := by
  have ht : ∀ᶠ y : ℂ in 𝓝 0, ‖y‖ < δ := by
    simpa [mem_ball] using (eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) hδ))
  obtain ⟨y, ⟨hy, hm⟩, hlt⟩ :=
    ((accPt_iff_frequently.mp (seven_accPt hs)).and_eventually ht).exists
  obtain ⟨a⟩ := (motion_iff (by decide)).mpr hm
  refine ⟨y, a, hy, hlt, ?_⟩
  simp [coeff_transport, power_coeff, norm_pow, hy]

/-- Even seeing every endpoint and every transport through one fixed degree
leaves all three possibilities for the two stronger tests. -/
theorem finite_jets (hs : B < s) (d : ℕ) :
    ∃ p q : HolGerm 0, ¬ CoeffContinuous 7 s p ∧ CoeffContinuous 7 s q ∧
      ¬ LocalRepresentative 7 s q ∧ LocalRepresentative 7 s zeroGerm ∧
      ∀ y (a : Motion 7 s 0 y) (k : ℕ), k ≤ d →
        (a.transport p).coeff k = (a.transport zeroGerm).coeff k ∧
        (a.transport q).coeff k = (a.transport zeroGerm).coeff k := by
  let m := 7 * (d + 1)
  have hm : d < m := by unfold m; omega
  refine ⟨power (m + 1), power m, mt (power_tests hs _).1.mp (by unfold m; omega),
    (power_tests hs _).1.mpr (dvd_mul_right ..), mt (power_tests hs _).2.mp (by omega),
    (seven hs _).2.2.mpr Germ.isConstant_coe_const, fun y a k hk ↦ ?_⟩
  simp [coeff_transport, power_coeff, zero_coeff, (hk.trans_lt hm).ne,
    (show k ≠ m + 1 by omega)]

/-- At radius four the only strict loop at the rightmost tip is empty. -/
theorem tip_boundary (a : Motion 5 4 5 5) : a.slope = 1 := by
  obtain ⟨t, ht, w, he, hw⟩ := a.active (by decide)
  cases w with
  | nil =>
    have h := congrFun he 6
    norm_num [globalWord, Motion.act] at h
    linear_combination -h
  | cons l w =>
    have h := mem_closedBall.mp hw.1
    cases l <;> norm_num [Letter.center, leftCenter, rightCenter, dist_eq_norm] at h <;> linarith

theorem tip_local (p : HolGerm 5) : LocalRepresentative 5 4 p := by
  apply (five_isolated critical_lt_four threshold_five.ge p).2.mpr
  rw [pathIndependent_iff (by decide)]
  intro a
  rw [show a = Motion.refl 5 4 5 from Motion.ext (tip_boundary a), Motion.transport_refl]

/-- The very same tip acquires all return slopes at each larger radius. -/
theorem tip_loops (hs : 4 < s) (i : Fin 5) : ∃ a : Motion 5 s 5 5, a.slope = dir i :=
  (five_tip_iff threshold_five.le hs i).mpr ((Four.not_repetitive_iff_pair threshold_five.le).mp
    ((Four.not_repetitive_iff_orbit threshold_five.le i).mpr rfl))

theorem tip_above (hs : 4 < s) (p : HolGerm 5) :
    (PathIndependent 5 s p ↔ CoeffContinuous 5 s p) ∧
    (LocalRepresentative 5 s p ↔ p.val.IsConstant) := by
  obtain ⟨a, he⟩ := tip_loops hs 1
  have hu : IsPrimitiveRoot a.slope 5 := by
    rw [he]
    exact isPrimitiveRoot_zeta.pow_of_coprime _ (by decide)
  rw [pathIndependent_iff_of_primitive (by decide) a hu]
  exact ⟨(five (threshold_five.trans_lt hs) p).1.symm, (five (threshold_five.trans_lt hs) p).2⟩

/-- Failing to require strict threshold slack gives a false positive for
chart alignment, even without erasure. -/
theorem tip_false_positive :
    (∃ u, (fun z ↦ z + u) '' sample 5 0 4 = sample 5 1 4) ∧
    ¬ ∃ a : Motion 5 4 5 5, a.slope = dir 1 := by
  have h : (4 : ℝ) < 5 := by norm_num
  have ht := threshold_five.trans_lt h
  have hu : IsPrimitiveRoot (dir 1) 5 := isPrimitiveRoot_zeta.pow_of_coprime _ (by decide)
  refine ⟨?_, fun ⟨a, ha⟩ ↦ hu.ne_one (by decide) (ha.symm.trans (tip_boundary a))⟩
  simpa using (five_chart_iff critical_lt_four threshold_five.le threshold_five.le ht ht
    (not_relativelyDense_of_bounded Bornology.isBounded_empty) 1).mp (tip_loops h 1)

/-- A strict path from zero to five would conjugate a primitive return to zero. -/
theorem tip_inaccessible (hs : 4 < s) : ¬ Nonempty (Motion 5 s 0 5) := by
  rintro ⟨a⟩
  obtain ⟨b, hb⟩ := tip_loops hs 1
  have hu : IsPrimitiveRoot (dir 1) 5 := isPrimitiveRoot_zeta.pow_of_coprime _ (by decide)
  apply hu.ne_one (by decide)
  have he := congrArg Motion.slope
    (odd_loop (by decide) ((a.trans b).trans (a.symm (by decide))))
  change a.slope⁻¹ * (b.slope * a.slope) = 1 at he
  rwa [hb, mul_left_comm, inv_mul_cancel₀ (a.slope_ne_zero (by decide)), mul_one] at he

theorem separated_charts (hs : 4 < s) (i : Fin 5) {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    ¬ ∃ u, (fun z ↦ z + u) '' sample 5 0 s \ E = sample 0 i s \ E := by
  have h := critical_lt_four.trans hs
  have h₀ : seedThreshold 5 0 < s :=
    (show seedThreshold 5 0 ≤ criticalRadius 5 from zero_mem_closedSublevel le_rfl).trans_lt h
  have ht := threshold_five.trans_lt hs
  rw [← five_chart_iff h h₀.le ht.le h₀ ht hE]
  exact fun ⟨a, _⟩ ↦ tip_inaccessible hs ⟨a⟩

#print axioms motion_iff
#print axioms CoeffContinuous.pow_eq_one
#print axioms coeff_iff
#print axioms coeff_iff_eventually
#print axioms CoeffContinuous.pathIndependent
#print axioms coeff_eq_of_dvd
#print axioms coeff_iff_of_primitive
#print axioms representative_iff_of_accPt
#print axioms representative_iff_of_isolated
#print axioms representative_iff
#print axioms five_motion_iff
#print axioms five_alignment_iff
#print axioms five_chart_iff
#print axioms five_tip_iff
#print axioms five_returns
#print axioms five
#print axioms five_path_iff
#print axioms five_isolated
#print axioms odd_loop
#print axioms odd_pathIndependent
#print axioms scaled_motions
#print axioms seven_scales
#print axioms seven_returns
#print axioms seven_slope_iff
#print axioms seven_accPt
#print axioms seven
#print axioms power_coeff
#print axioms zero_coeff
#print axioms power_tests
#print axioms coordinate
#print axioms seventh
#print axioms seventh_remainder
#print axioms finite_jets
#print axioms tip_boundary
#print axioms tip_local
#print axioms tip_loops
#print axioms tip_above
#print axioms tip_false_positive
#print axioms tip_inaccessible
#print axioms separated_charts

end WindowSynthesis
