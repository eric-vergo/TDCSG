/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.ChordObserverOrbit

open TDCSG TDCSG.Walls.ChordObserver TDCSG.Continuation.MultiplicativeSpectrum

private theorem pentagon_regular : Regular Five.dir :=
  ⟨1, Five.zeta, Equiv.refl _, norm_one, Five.isPrimitiveRoot_zeta, fun i ↦ by simp [Five.dir]⟩

example : zeroValue Five.dir fiveWeight = 0 :=
  (pentagon_iff_zeroValue (pentagon_regular.normalized (by decide))).mp pentagon_regular

example : 1 + reading Five.dir fiveWeight 1 + reading Five.dir fiveWeight 2 +
    reading Five.dir fiveWeight 3 = 0 :=
  (pentagon_iff_three_coefficient_sum (pentagon_regular.normalized (by decide))).mp pentagon_regular

example (χ : DirichletCharacter ℂ 5) (hχ : χ 2 = -1) {X : Fin 5 → ℂ} (hX : Normalized X) :
    Regular X ↔ zeroValue X (chordWeight χ) = 0 := by
  rw [← fiveWeight_eq_chordWeight χ hχ, pentagon_iff_zeroValue hX]

private noncomputable def ζ₇ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 7)
private noncomputable def ω₃ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / 3)

private theorem heptagon_regular : Regular (fun i : Fin 7 ↦ ζ₇ ^ i.val) :=
  ⟨1, ζ₇, Equiv.refl _, norm_one, Complex.isPrimitiveRoot_exp 7 (by decide),
    fun i ↦ by simp⟩

example : reading (fun i : Fin 7 ↦ ζ₇ ^ i.val) (sevenWeight ω₃) 1 = 1 ∧
    reading (fun i : Fin 7 ↦ ζ₇ ^ i.val) (sevenWeight ω₃) 2 = ω₃ :=
  (heptagon_iff_two_coefficients (heptagon_regular.normalized (by decide))
    (Complex.isPrimitiveRoot_exp 3 (by decide))).mp heptagon_regular

example (χ : DirichletCharacter ℂ 7) (ω : ℂ) (hω : IsPrimitiveRoot ω 3)
    (h₂ : χ 2 = ω) (h₃ : χ 3 = ω ^ 2) {X : Fin 7 → ℂ} (hX : Normalized X) :
    Regular X ↔ reading X (chordWeight χ) 1 = 1 ∧ reading X (chordWeight χ) 2 = ω := by
  rw [← sevenWeight_eq_chordWeight χ ω h₂ h₃, heptagon_iff_two_coefficients hX hω]

example {R : ℝ} {v : ℂ} (hR : 0 ≤ R) (h : R < ‖v‖) :
    exteriorAnchorDistance .a R v = exteriorAnchorDistance .bInv R v := by
  funext j
  rw [exteriorAnchorDistance_eq _ hR h, exteriorAnchorDistance_eq _ hR h]

/- Repeated sites satisfy the normalization hypotheses but fail the recognition tests. -/
section
local notation "t₅" => ((Real.sqrt (5 / 4) : ℝ) : ℂ)
local notation "t₇" => ((Real.sqrt (7 / 6) : ℝ) : ℂ)
private noncomputable def X₅ : Fin 5 → ℂ := ![0, t₅, -t₅, t₅, -t₅]
private noncomputable def X₇ : Fin 7 → ℂ := ![0, t₇, -t₇, t₇, -t₇, t₇, -t₇]

example : zeroValue X₅ fiveWeight ≠ 0 := by
  have hn : Normalized X₅ := by
    norm_num [Normalized, X₅, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ,
      Complex.normSq_ofReal, ← sq, Real.sq_sqrt]
  intro h
  have hr := ((pentagon_iff_zeroValue hn).mpr h).norm_eq_one 0
  norm_num [X₅] at hr

example (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    ¬ (reading X₇ (sevenWeight ω) 1 = 1 ∧ reading X₇ (sevenWeight ω) 2 = ω) := by
  have hn : Normalized X₇ := by
    norm_num [Normalized, X₇, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ,
      Complex.normSq_ofReal, ← sq, Real.sq_sqrt]
  intro h
  have hr := ((heptagon_iff_two_coefficients hn hω).mpr h).norm_eq_one 0
  norm_num [X₇] at hr

end

example : (fiveWeight (exteriorAnchorDistance .bInv 1 2 2)).re < 0 := by
  rw [exteriorAnchorDistance_eq _ (by norm_num) (by norm_num), fiveWeight_eq,
    Complex.ofReal_re, fiveAnchorDistance]
  norm_num
  nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]

#print axioms TDCSG.Walls.ChordObserver.expect_pairDistance_sq
#print axioms TDCSG.Walls.ChordObserver.chordAverage_two
#print axioms TDCSG.Walls.ChordObserver.chordAverage_of_unit
#print axioms TDCSG.Walls.ChordObserver.regular_of_unit_of_moments
#print axioms TDCSG.Walls.ChordObserver.pentagon_iff_zeroValue
#print axioms TDCSG.Walls.ChordObserver.heptagon_iff_zeroValue
#print axioms TDCSG.Walls.ChordObserver.pentagon_three_coefficient_identity
#print axioms TDCSG.Walls.ChordObserver.pentagon_iff_three_coefficient_sum
#print axioms TDCSG.Walls.ChordObserver.heptagon_iff_two_coefficients
#print axioms TDCSG.Walls.ChordObserver.exterior_poisson_five
#print axioms TDCSG.Walls.ChordObserver.exteriorWeight_eq_signed_step
#print axioms TDCSG.Walls.ChordObserver.five_star_adjacent
