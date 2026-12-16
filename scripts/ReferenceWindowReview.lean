/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent checks for known one-site loss and the finite half-turn window -/

open scoped ComplexConjugate InnerProductSpace Real
open Set TDCSG TDCSG.Tiling.Distance TDCSG.Tiling.SpinFlip
  TDCSG.Tiling.SpinReference TDCSG.CriticalRadius.HalfWindow

namespace TDCSG.ReferenceWindowReview

noncomputable section

/-- The same decoder gives the exact range of each guarantee at every site of the witness code. -/
theorem sixWord_ranges (t : Fin 3) :
    ∃ D : Decoder (Fin 2) (Kept t) Bool,
      (∀ q : ℝ, Fidelity sixWordCode t D q ↔ q ≤ (2 + √3) / 4) ∧
      (∀ d : ℝ, Gap sixWordCode t D d ↔ (2 - √3) / 4 ≤ d) ∧
      (∀ d : ℝ, Diamond sixWordCode t D d ↔ (2 - √3) / 2 ≤ d) := by
  obtain ⟨D, hFidelity, hGap, hDiamond⟩ := attain t
  refine ⟨D, ?_, ?_, ?_⟩
  · exact fun _ ↦ ⟨fun h ↦ h.bell_bound.trans (sixWord_bell_le t D),
      fun h R _ x hx ↦ h.trans (hFidelity R x hx)⟩
  · intro d
    refine ⟨fun h ↦ ?_, fun h R _ X hX f g hf hg ↦ (hGap R X hX f g hf hg).trans h⟩
    linarith [h.bell_bound, sixWord_bell_le t D]
  · intro d
    refine ⟨fun h ↦ ?_, fun h R _ X hX f g hf hg ↦ (hDiamond R X hX f g hf hg).trans h⟩
    linarith [h.bell_bound sixWordCode_isCode, sixWord_bell_le t D]

private def failureDecoder (t : Fin 3) : Decoder (Fin 2) (Kept t) PEmpty where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' _ _ := by simp [← WithLp.toLp_add]
  map_smul' _ _ := by simp [← WithLp.toLp_smul]
  norm_map' x := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg x)]

/-- A decoder that always records failure has unit Bell-test gap and diamond error at least two. -/
theorem failure_obstruction (t : Fin 3) :
    ∃ D : Decoder (Fin 2) (Kept t) PEmpty,
      bell sixWordCode t D = 0 ∧
      (∀ d : ℝ, Gap sixWordCode t D d → 1 ≤ d) ∧
      (∀ d : ℝ, Diamond sixWordCode t D d → 2 ≤ d) := by
  let D := failureDecoder t
  have hzero : bell sixWordCode t D = 0 := by
    have he (i : Fin 2) : env D (branch sixWordCode {t}) i i = 0 := by
      ext ⟨_, b⟩
      exact b.elim
    simp [bell, he]
  refine ⟨D, hzero, ?_, ?_⟩
  · intro d h
    simpa [hzero] using h.bell_bound
  · intro d h
    simpa [hzero] using h.bell_bound sixWordCode_isCode

/-- The Pauli theorem gives a nonzero error on a non-Hermitian input in the trace ball. -/
theorem nonhermitian_input (t : Fin 3) :
    ∃ D : Decoder (Fin 2) (Kept t) Bool,
      ∃ X : Op (Fin 2 × Unit), TraceBall X ∧ X.conjTranspose ≠ X ∧
        (ideal t X - recovered sixWordCode t D X).1 (0, ()) (1, ()) = ((4 * weight : ℝ) : ℂ) := by
  obtain ⟨D, hD⟩ := sixWord_pauli t
  let x : Vec (Fin 2 × Unit) := EuclideanSpace.single (0, ()) 1
  let y : Vec (Fin 2 × Unit) := EuclideanSpace.single (1, ()) 1
  let X := dyad x y
  refine ⟨D, X, ?_, ?_, ?_⟩
  · intro f hf
    simpa [X, x, y, EuclideanSpace.single, PiLp.norm_single] using hf x y
  · intro h
    have he := congrArg (fun A : Op (Fin 2 × Unit) ↦ A (0, ()) (1, ())) h
    norm_num [X, x, y, dyad, EuclideanSpace.single, Matrix.conjTranspose_apply,
      PiLp.single_apply] at he
  · rw [hD Unit X]
    norm_num [X, x, y, dyad, EuclideanSpace.single, PiLp.single_apply, pauli, shift, phase]
    ring

/-- If the mixed-order infinite region is nonempty, its first-coordinate infimum lies
strictly beyond the second chord. -/
theorem second_chord_lt_mixed_inf {n : ℕ} (hn : 5 ≤ n)
    (hne : {h : ℝ | ∃ r : ℝ, Infinite (GG 2 n h r)}.Nonempty) :
    2 * Real.sin (2 * π / n) < sInf {h : ℝ | ∃ r : ℝ, Infinite (GG 2 n h r)} := by
  obtain ⟨H, hH, hfinite⟩ := exists_gt_finite hn
  apply hH.trans_le (le_csInf hne ?_)
  rintro h ⟨r, hi⟩
  refine (not_le.mp fun hh ↦ ?_).le
  let := hfinite h hh r
  exact hi.false

/-- A second-step contact really occurs at the finite endpoint radius for every covered order. -/
theorem second_chord_contact {n : ℕ} (hn : 5 ≤ n) :
    ∃ u : ℂ, ‖u‖ = 2 * Real.sin (2 * π / n) ∧
      ‖spin (factor n ^ 2) u‖ = 2 * Real.sin (2 * π / n) ∧
      spin (factor n ^ 2) u = 1 - factor n ^ 2 := by
  let a := factor n ^ 2
  have ha : ‖a‖ = 1 := by simp [a, norm_pow, norm_factor]
  have ha₀ : a ≠ 0 := by simp [a, factor_ne_zero]
  have hc : ‖1 - a‖ = 2 * Real.sin (2 * π / n) := by
    dsimp [a]
    rw [chord_eq_sin (by omega) (by omega : 2 ≤ n)]
    congr 2
    push_cast
    ring
  have he : spin a (1 - a⁻¹) = 1 - a := by
    unfold spin
    linear_combination -(mul_inv_cancel₀ ha₀)
  exact ⟨1 - a⁻¹, (norm_one_sub_inv ha).trans hc, he ▸ hc, he⟩

/-- The strict inequality in the opposite-return exclusion is necessary even when the
intermediate point is inside the disk. -/
theorem opposite_returns_at_equality {a b : ℂ} (hab : a * b = 1) :
    ∃ u : ℂ, ‖u‖ = 2 * ‖1 - b‖ ∧ halfReturn a u = 0 ∧
      ‖halfReturn b (halfReturn a u)‖ = 2 * ‖1 - b‖ := by
  refine ⟨-(2 * (1 - b)), by rw [norm_neg, norm_mul, Complex.norm_two], ?_, ?_⟩
  · unfold halfReturn spin
    linear_combination -2 * hab
  · rw [halfReturn_opposite hab, show -(2 * (1 - b)) + 4 * (1 - b) = 2 * (1 - b) by ring,
      norm_mul, Complex.norm_two]

#print axioms sixWord_ranges
#print axioms failure_obstruction
#print axioms nonhermitian_input
#print axioms second_chord_lt_mixed_inf
#print axioms second_chord_contact
#print axioms opposite_returns_at_equality

end

end TDCSG.ReferenceWindowReview
