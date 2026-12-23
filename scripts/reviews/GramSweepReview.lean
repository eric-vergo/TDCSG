/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Independent controls for exponential Gram bounds and sigmoid access -/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open TDCSG.Physics.ExponentialGram TDCSG.Smoothing
open scoped Topology

namespace TDCSG.GramSweepReview

noncomputable section

/-- A single three-bit integer vector gives ten-bit cancellation on the interval.
The column at zero also forces its integer mass to vanish exactly. -/
theorem interval_cancellation_zero_mass {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hn : Fintype.card ι = 1867) (hx : ∀ i, |x i| ≤ 1) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |a i| < 8) ∧ (∑ i, a i) = 0 ∧
      ∀ y : ℝ, |y| ≤ 1 → |∑ i, (a i : ℝ) * Real.exp (Real.log 2 * x i * y)| < 1 / 1024 := by
  obtain ⟨a, ha, hb, hc⟩ := exists_small_columns (t := 3) (p := 10)
    (y := fun y : {y : ℝ // |y| ≤ 1} ↦ y.val) (by decide) (by decide)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (by rw [Real.exp_log (by norm_num)]; norm_num)
    hx (fun y ↦ y.property) (by norm_num [hn]) (by norm_num [hn])
  have hmass : |((∑ i, a i : ℤ) : ℝ)| < 1 := by
    push_cast
    simpa using (hc ⟨0, by simp⟩).trans (by norm_num : 1 / (2 : ℝ) ^ 10 < 1)
  have hmass' : |∑ i, a i| < (1 : ℤ) := by exact_mod_cast hmass
  refine ⟨a, ha, by simpa using hb, ?_, fun y hy ↦ ?_⟩
  · rw [abs_lt] at hmass'
    omega
  · simpa only [show (2 : ℝ) ^ 10 = 1024 by norm_num] using hc ⟨y, hy⟩

/-- Five distinct columns strictly between the two row locations distinguish the rows. -/
theorem disjoint_rectangular_columns (a : Fin 2 → ℤ)
    (ha : ∀ j : Fin 5, ∑ i : Fin 2, (a i : ℝ) *
      Real.exp (Real.log 2 * ![(-1 : ℝ), 1] i * ((j.val : ℝ) / 4 - 1 / 2)) = 0) :
    a = 0 := by
  have hx : Function.Injective ![(-1 : ℝ), 1] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  have hy : Function.Injective (fun j : Fin 5 ↦ (j.val : ℝ) / 4 - 1 / 2) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  exact columns_separate (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hx hy (by decide) a ha

private def phaseSeven : ℂ := phase (1 / 7)

private theorem phaseSeven_primitive : IsPrimitiveRoot phaseSeven 7 := by
  convert Complex.isPrimitiveRoot_exp 7 (by decide) using 1
  rw [phaseSeven, phase, Circle.coe_exp]
  push_cast
  ring_nf

/-- The trace of the positive turn of order seven satisfies its real cubic. -/
theorem phaseSeven_trace_cubic :
    let u := 2 * phaseSeven.re
    u ^ 3 = 1 + 2 * u - u ^ 2 := by
  let u := 2 * phaseSeven.re
  change u ^ 3 = 1 + 2 * u - u ^ 2
  have hξ := phaseSeven_primitive.ne_zero (by decide)
  have hnorm : ‖phaseSeven‖ = 1 := norm_phase _
  have hne : phaseSeven ≠ 1 := by
    intro he
    have horder := phaseSeven_primitive.eq_orderOf
    norm_num [he] at horder
  have htrace : (u : ℂ) * phaseSeven = phaseSeven ^ 2 + 1 := by
    rw [show (u : ℂ) = phaseSeven + phaseSeven⁻¹ by
      rw [Complex.inv_eq_conj hnorm, Complex.add_conj], add_mul, inv_mul_cancel₀ hξ, pow_two]
  let P := phaseSeven ^ 6 + phaseSeven ^ 5 + phaseSeven ^ 4 + phaseSeven ^ 3 +
    phaseSeven ^ 2 + phaseSeven + 1
  have hzero : (phaseSeven - 1) * P = 0 := by
    calc
      _ = phaseSeven ^ 7 - 1 := by dsimp only [P]; ring
      _ = 0 := by rw [phaseSeven_primitive.pow_eq_one, sub_self]
  have hP := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  have hc : ((u : ℂ) ^ 3 - (1 + 2 * (u : ℂ) - (u : ℂ) ^ 2)) * phaseSeven ^ 3 = P := by
    calc
      _ = ((u : ℂ) * phaseSeven) ^ 3 - phaseSeven ^ 3 -
          2 * ((u : ℂ) * phaseSeven) * phaseSeven ^ 2 +
          ((u : ℂ) * phaseSeven) ^ 2 * phaseSeven := by ring
      _ = _ := by rw [htrace]; dsimp only [P]; ring
  have he := (mul_eq_zero.mp (hc.trans hP)).resolve_right (pow_ne_zero _ hξ)
  exact_mod_cast sub_eq_zero.mp he

/-- A cubic trace such as the order-seven trace needs only five consecutive
increments when the middle increment is nonzero. -/
theorem five_exps_of_cubic_trace {u : ℝ} {a : ℕ → ℝ}
    (hu : LinearIndependent ℚ ![(1 : ℝ), u, u ^ 2]) (hpoly : u ^ 3 = 1 + 2 * u - u ^ 2)
    (ha : a 2 ≠ 0) (hr : ∀ j < 3, u * a (j + 1) = a j + a (j + 2)) :
    ∃ j : ℕ, j < 5 ∧ Irrational (Real.exp (a j)) := by
  by_contra! h
  let Q := (Rat.castHom ℝ).fieldRange
  have hmem (x : ℝ) : x ∈ Q ↔ ¬Irrational x := RingHom.mem_fieldRange.trans
    ⟨fun ⟨q, hq⟩ hi ↦ hi.ne_rat q hq.symm,
      fun hi ↦ (exists_rat_of_not_irrational hi).imp fun _ hq ↦ hq.symm⟩
  have hq (j : ℕ) (hj : j < 5) : Real.exp (a j) ∈ Q := (hmem _).mpr (h j hj)
  have hadd {x y : ℝ} (hx : Real.exp x ∈ Q) (hy : Real.exp y ∈ Q) :
      Real.exp (x + y) ∈ Q := by
    rw [Real.exp_add]
    exact Q.mul_mem hx hy
  have hdouble {x : ℝ} (hx : Real.exp x ∈ Q) : Real.exp (2 * x) ∈ Q := by
    rw [two_mul]
    exact hadd hx hx
  have hrel₁ : u * a 2 = a 1 + a 3 := hr 1 (by decide)
  have hrel₂ : u ^ 2 * a 2 = a 0 + 2 * a 2 + a 4 := by
    linear_combination u * hrel₁ + hr 0 (by decide) + hr 2 (by decide)
  have h₁ : Real.exp (u * a 2) ∈ Q := by
    rw [hrel₁]
    exact hadd (hq 1 (by decide)) (hq 3 (by decide))
  have h₂ : Real.exp (u ^ 2 * a 2) ∈ Q := by
    rw [hrel₂]
    exact hadd (hadd (hq 0 (by decide)) (hdouble (hq 2 (by decide)))) (hq 4 (by decide))
  have h₃ : Real.exp (u ^ 3 * a 2) ∈ Q := by
    rw [show u ^ 3 * a 2 = a 2 + 2 * (u * a 2) - u ^ 2 * a 2 by rw [hpoly]; ring,
      Real.exp_sub]
    exact Q.div_mem (hadd (hq 2 (by decide)) (hdouble h₁)) h₂
  obtain ⟨j, hj, hi⟩ := irrational_pow_le_three (abs_pos.mpr ha) hu
  have hm : Real.exp (a 2 * u ^ j) ∈ Q := by
    rw [mul_comm]
    interval_cases j
    · simpa using hq 2 (by decide)
    · simpa using h₁
    · exact h₂
    · exact h₃
  apply (hmem _).mp _ hi
  rcases le_or_gt 0 (a 2) with hp | hp
  · simpa only [abs_of_nonneg hp] using hm
  · rw [abs_of_neg hp, neg_mul, Real.exp_neg]
    exact Q.inv_mem hm

/-- Order seven already gives an independent trace. The eight-reading test
applies with a negative rational multiplier and a negative width. -/
theorem seven_opposite_readings :
    ∃ j : ℕ, j ≤ 7 ∧ Irrational
      (logisticTurns (· ^ 2) ((-3 / 7 : ℚ) : ℝ) 3 0 (-2 / 5)
        ‖phaseSeven ^ j * (2 / phaseSeven ^ 3) - 1‖) := by
  have hnorm : ‖phaseSeven‖ = 1 := norm_phase _
  have hnonzero : phaseSeven ≠ 0 := by
    intro he
    simp [he] at hnorm
  have hne : phaseSeven ≠ 1 := by
    intro he
    have horder := phaseSeven_primitive.eq_orderOf
    norm_num [he] at horder
  have hthree : phaseSeven ^ 3 * (2 / phaseSeven ^ 3) = (2 : ℂ) := by
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hnonzero)]
  have hfour : phaseSeven ^ 4 * (2 / phaseSeven ^ 3) = phaseSeven * (2 : ℂ) := by
    rw [pow_succ', mul_assoc, hthree]
  have hsq (z : ℂ) : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
    simp
  have hre : phaseSeven.re < 1 := by
    have hpos := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
    rw [hsq, hnorm] at hpos
    linarith
  have hdiff : ‖phaseSeven ^ 3 * (2 / phaseSeven ^ 3) - 1‖ ≠
      ‖phaseSeven ^ 4 * (2 / phaseSeven ^ 3) - 1‖ := by
    rw [hthree, hfour]
    intro he
    have hs := congrArg (· ^ 2 : ℝ → ℝ) he
    norm_num [hsq, norm_mul, hnorm, Complex.mul_re] at hs
    linarith
  exact SigmoidAccess.exists_irrational_logistic_reading hnorm (Rat.not_irrational _)
    (by norm_num) (by decide) (by norm_num) hdiff
    (SigmoidAccess.linearIndependent_trace hnorm phaseSeven_primitive
      (by rw [Nat.totient_prime (by decide : Nat.Prime 7)]; decide))

private def left : ℝ → ℝ := logisticTurns (· ^ 2) (-1) 2 0 (2 / 5)
private def right : ℝ → ℝ := logisticTurns (· ^ 2) 1 4 2 (-3 / 7)
private def seeds : Fin 4 → ℂ := ![0, 1, -1, Complex.I]

/-- One common forward word approximates a target with two equal entries
while the actual images of the four distinct seeds stay distinct. -/
theorem common_word_clusters_and_separates {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List Bool,
      (∀ i, dist (forwardWord left right l (seeds i)) (![5, 5, -5, 7 * Complex.I] i) < ε) ∧
      Function.Injective (fun i ↦ forwardWord left right l (seeds i)) := by
  have hi : Function.Injective seeds := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [seeds, Complex.ext_iff] at he
  have hd : DenseRange (fun l i ↦ forwardWord left right l (seeds i)) :=
    denseRange_forwardWord_logistic_sq_radius (by norm_num) (by norm_num) (by decide)
      (by decide) (by norm_num) (by norm_num) hi
  obtain ⟨l, hl⟩ := hd.exists_mem_open isOpen_ball
    (⟨_, mem_ball_self hε⟩ : (ball (![5, 5, -5, 7 * Complex.I] : Fin 4 → ℂ) ε).Nonempty)
  exact ⟨l, (dist_pi_lt_iff hε).mp hl, (forwardWord_injective left right l).comp hi⟩

private theorem word_preserves_area (l : List Bool) :
    MeasurePreserving (forwardWord left right l) volume volume := by
  have hl : Measurable left := (continuous_logisticTurns (continuous_id.pow 2) (by decide)
    (-1) 0 (2 / 5)).measurable
  have hr : Measurable right := (continuous_logisticTurns (continuous_id.pow 2) (by decide)
    1 2 (-3 / 7)).measurable
  induction l with
  | nil => exact MeasurePreserving.id volume
  | cons b l ih =>
    cases b
    · exact ih.comp (measurePreserving_volume_twist 0 hl)
    · exact ih.comp (measurePreserving_volume_twist 1 hr)

private theorem area_le_of_eventually_mem {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, MeasurePreserving (F n) volume volume) {A B : Set ℂ} (hB : MeasurableSet B)
    (hAB : ∀ x ∈ A, ∀ᶠ n in atTop, F n x ∈ B) : volume A ≤ volume B := by
  let stable (m : ℕ) := ⋂ n ≥ m, F n ⁻¹' B
  have hstable : Monotone stable := fun _ _ hmk _ hx ↦ mem_iInter₂.mpr fun n hkn ↦
    mem_iInter₂.mp hx n (hmk.trans hkn)
  have hsub : A ⊆ ⋃ m, stable m := by
    intro x hx
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hAB x hx)
    exact mem_iUnion.mpr ⟨m, mem_iInter₂.mpr hm⟩
  calc
    volume A ≤ volume (⋃ m, stable m) := measure_mono hsub
    _ = ⨆ m, volume (stable m) := hstable.measure_iUnion
    _ ≤ volume B := iSup_le fun m ↦
      (measure_mono (iInter₂_subset m le_rfl)).trans_eq
        ((hF m).measure_preimage hB.nullMeasurableSet)

/-- The injective contraction belongs to the pointwise closure but cannot be
the pointwise limit of a sequence of words, because it compresses a ball. -/
theorem contraction_closure_not_seqClosure :
    (fun z : ℂ ↦ (1 / 2 : ℂ) * z) ∈ closure (range (forwardWord left right)) ∧
      (fun z : ℂ ↦ (1 / 2 : ℂ) * z) ∉ seqClosure (range (forwardWord left right)) := by
  have hsq : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi 0) :=
    fun _ ha _ hb he ↦ (sq_eq_sq₀ ha.le hb.le).mp he
  have hd : DenseRange (forwardWord left right) :=
    denseRange_forwardWord_logistic_pointwise
      (continuous_logisticTurns (continuous_id.pow 2) (by decide) (-1) 0 (2 / 5))
      (injOn_logisticTurns hsq (by norm_num) (by decide) (by norm_num))
      (smallTurns_logisticTurns (by norm_num) (by decide) 0 (2 / 5))
      (by norm_num) (by decide) (by norm_num)
  refine ⟨hd _, ?_⟩
  rintro ⟨F, hF, hlim⟩
  have hpres (n : ℕ) : MeasurePreserving (F n) volume volume := by
    obtain ⟨l, hl⟩ := hF n
    exact hl ▸ word_preserves_area l
  have harea : volume (ball (0 : ℂ) 2) ≤ volume (ball (0 : ℂ) (3 / 2)) := by
    apply area_le_of_eventually_mem hpres measurableSet_ball
    intro z hz
    have hzn : ‖z‖ < 2 := by simpa using hz
    have hz' : (1 / 2 : ℂ) * z ∈ ball (0 : ℂ) (3 / 2) := by
      rw [mem_ball, dist_zero_right, norm_mul, norm_div, norm_one]
      norm_num
      linarith
    exact (tendsto_pi_nhds.mp hlim z) (isOpen_ball.mem_nhds hz')
  have hlt : volume (ball (0 : ℂ) (3 / 2)) < volume (ball (0 : ℂ) 2) := by
    rw [Complex.volume_ball, Complex.volume_ball]
    gcongr
    · exact_mod_cast NNReal.pi_pos.ne'
    · exact ENNReal.coe_ne_top
    · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact hlt.not_ge harea

end

#print axioms TDCSG.Physics.ExponentialGram.hasSum_form
#print axioms TDCSG.Physics.ExponentialGram.card_le
#print axioms TDCSG.Physics.ExponentialGram.six_exponentials
#print axioms TDCSG.Smoothing.irrationalAccess_logistic
#print axioms TDCSG.Smoothing.denseRange_forwardWord_logistic_pointwise
#print axioms interval_cancellation_zero_mass
#print axioms disjoint_rectangular_columns
#print axioms phaseSeven_trace_cubic
#print axioms five_exps_of_cubic_trace
#print axioms seven_opposite_readings
#print axioms common_word_clusters_and_separates
#print axioms contraction_closure_not_seqClosure

end TDCSG.GramSweepReview
