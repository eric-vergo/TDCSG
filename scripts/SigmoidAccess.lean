/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! Downstream checks for irrational access and simultaneous logistic steering. -/

open TDCSG.Smoothing Set Metric Filter MeasureTheory
open scoped Topology

namespace SigmoidAccessChecks

noncomputable section

private def ξ : ℂ := phase (1 / 13)

private theorem root_thirteen : IsPrimitiveRoot ξ 13 := by
  convert Complex.isPrimitiveRoot_exp 13 (by decide) using 1
  unfold ξ phase
  rw [Circle.coe_exp]
  push_cast
  ring_nf

/-- A genuine rational turn of order thirteen has an irrational opposite
reading among the first eight positions, with a non-unit rational
multiplier and a negative irrational transition width. -/
theorem thirteen_readings :
    ∃ j : ℕ, j ≤ 7 ∧ Irrational (logisticTurns (· ^ 2) ((3 / 7 : ℚ) : ℝ) 2 1 (-√2)
      ‖ξ ^ j * ((2 : ℂ) / ξ ^ 3) - 1‖) := by
  have hnorm : ‖ξ‖ = 1 := norm_phase _
  have hξ₀ : ξ ≠ 0 := by
    intro he
    simp [he] at hnorm
  have hξ₁ : ξ ≠ 1 := by
    intro he
    have horder := root_thirteen.eq_orderOf
    norm_num [he] at horder
  let z : ℂ := 2 / ξ ^ 3
  have h3 : ξ ^ 3 * z = 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hξ₀)
  have h4 : ξ ^ 4 * z = ξ * 2 := by rw [pow_succ', mul_assoc, h3]
  have hsq (w : ℂ) : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 + 1 - 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
    simp
  have hre : ξ.re < 1 := by
    have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hξ₁)) 2
    rw [hsq, hnorm] at hp
    linarith
  have hdiff : ‖ξ ^ 3 * z - 1‖ ≠ ‖ξ ^ 4 * z - 1‖ := by
    rw [h3, h4]
    intro he
    have he' := congrArg (· ^ 2 : ℝ → ℝ) he
    norm_num [hsq, norm_mul, hnorm, Complex.mul_re] at he'
    linarith
  have htrace := SigmoidAccess.linearIndependent_trace hnorm root_thirteen
    (by rw [Nat.totient_prime (by decide : Nat.Prime 13)]; decide)
  exact SigmoidAccess.exists_irrational_logistic_reading hnorm (Rat.not_irrational _)
    (by norm_num) (by decide) (neg_ne_zero.mpr (by positivity)) hdiff htrace

private def leftTurns : ℝ → ℝ := logisticTurns (· ^ 2) (-1) 2 3 (-√2)
private def rightTurns : ℝ → ℝ := logisticTurns (· ^ 2) 1 3 0 (1 / 9)
private def seeds : Fin 3 → ℂ := ![0, 1, 2]

/-- From three distinct seeds, including both centers, one word places the
points near three prescribed distant targets. -/
theorem hits_separated_targets {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List Bool, ∀ i, dist (forwardWord leftTurns rightTurns l (seeds i))
      (![10, -10, 10 * Complex.I] i) < ε := by
  have hi : Function.Injective seeds := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [seeds, Complex.ext_iff] at he
  have hd : DenseRange (fun l i ↦ forwardWord leftTurns rightTurns l (seeds i)) :=
    denseRange_forwardWord_logistic_sq_radius (by norm_num) (by norm_num) (by decide)
      (by decide) (neg_ne_zero.mpr (by positivity)) (by norm_num) hi
  obtain ⟨l, hl⟩ := hd.exists_mem_open isOpen_ball
    (⟨_, mem_ball_self hε⟩ : (ball (![10, -10, 10 * Complex.I] : Fin 3 → ℂ) ε).Nonempty)
  exact ⟨l, (dist_pi_lt_iff hε).mp hl⟩

/-- Equal starting points force equal endpoints under every common word. -/
theorem repeated_seed_not_dense :
    ¬DenseRange (fun l (_ : Fin 2) ↦ forwardWord leftTurns rightTurns l 0) := by
  intro hd
  let D : Set (Fin 2 → ℂ) := {x | x 0 = x 1}
  have hD : IsClosed D := isClosed_eq (continuous_apply 0) (continuous_apply 1)
  have hsub : range (fun l (_ : Fin 2) ↦ forwardWord leftTurns rightTurns l 0) ⊆ D := by
    rintro _ ⟨l, rfl⟩
    rfl
  have he : (![0, 1] : Fin 2 → ℂ) ∈ D := closure_minimal hsub hD (hd ![0, 1])
  simp [D] at he

/-- For a sequence of area-preserving maps, the set of points converging
to a single prescribed value has area zero. -/
theorem volume_converges_to_const_eq_zero (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, MeasurePreserving (F n) volume volume) (z : ℂ) :
    volume {x | Tendsto (fun n ↦ F n x) atTop (𝓝 z)} = 0 := by
  let A : Set ℂ := {x | Tendsto (fun n ↦ F n x) atTop (𝓝 z)}
  apply nonpos_iff_eq_zero.mp
  by_contra! hpos
  obtain ⟨U, hzU, hU, hsmall⟩ := isCompact_singleton.exists_isOpen_lt_of_lt
    (μ := (volume : Measure ℂ)) (K := {z}) (volume A) (by simpa using hpos)
  let T (m : ℕ) := ⋂ n ≥ m, F n ⁻¹' U
  have hT : Monotone T := fun m k hmk _ hx ↦ mem_iInter₂.mpr fun n hkn ↦
    mem_iInter₂.mp hx n (hmk.trans hkn)
  have hsub : A ⊆ ⋃ m, T m := by
    intro x hx
    have hev : ∀ᶠ n in atTop, F n x ∈ U := hx (hU.mem_nhds (hzU (mem_singleton z)))
    obtain ⟨m, hm⟩ := eventually_atTop.mp hev
    exact mem_iUnion.mpr ⟨m, mem_iInter₂.mpr hm⟩
  apply hsmall.not_ge
  calc
    volume A ≤ volume (⋃ m, T m) := measure_mono hsub
    _ = ⨆ m, volume (T m) := hT.measure_iUnion
    _ ≤ volume U := iSup_le fun m ↦
      (measure_mono (iInter₂_subset m le_rfl)).trans_eq
        ((hF m).measure_preimage hU.measurableSet.nullMeasurableSet)

private theorem measurePreserving_word {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (l : List Bool) : MeasurePreserving (forwardWord f g l) volume volume := by
  induction l with
  | nil => exact MeasurePreserving.id volume
  | cons b l ih =>
    cases b
    · exact ih.comp (measurePreserving_volume_twist 0 hf)
    · exact ih.comp (measurePreserving_volume_twist 1 hg)

/-- Constant maps are excluded from the sequential closure of any pair of
measurable radial twists in the pointwise topology. -/
theorem const_not_mem_seqClosure_forwardWord {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (z : ℂ) :
    (fun _ : ℂ ↦ z) ∉ seqClosure (range (forwardWord f g)) := by
  rintro ⟨F, hF, hl⟩
  have hvol (n : ℕ) : MeasurePreserving (F n) volume volume := by
    obtain ⟨l, he⟩ := hF n
    exact he ▸ measurePreserving_word hf hg l
  have he : {x | Tendsto (fun n ↦ F n x) atTop (𝓝 z)} = (univ : Set ℂ) :=
    eq_univ_of_forall (tendsto_pi_nhds.mp hl)
  have hz := volume_converges_to_const_eq_zero F hvol z
  rw [he] at hz
  have hb : volume (ball z 1) ≤ 0 := hz ▸ measure_mono (subset_univ (ball z 1))
  exact (measure_ball_pos volume z zero_lt_one).not_ge hb

/-- At zero width the formal real-division convention makes every reading
of this signed profile the same rational turn. -/
theorem zero_width_reading (r : ℝ) : logisticTurns (· ^ 2) 1 2 1 0 r = 1 / 4 := by
  norm_num [logisticTurns]

end

#print axioms SigmoidAccess.exists_irrational_exp_of_recurrence
#print axioms SigmoidAccess.exists_irrational_logistic_reading
#print axioms SigmoidAccess.exists_open_region
#print axioms SigmoidAccess.linearIndependent_trace
#print axioms irrationalAccess_logistic
#print axioms denseRange_forwardWord_logistic
#print axioms denseRange_forwardWord_logistic_pointwise
#print axioms denseRange_forwardWord_logistic_sq_radius
#print axioms thirteen_readings
#print axioms hits_separated_targets
#print axioms repeated_seed_not_dense
#print axioms volume_converges_to_const_eq_zero
#print axioms const_not_mem_seqClosure_forwardWord
#print axioms zero_width_reading

end SigmoidAccessChecks
