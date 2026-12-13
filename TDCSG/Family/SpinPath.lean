/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Topology.Connected.Clopen
public import TDCSG.Family.SpinMatrix

/-!
# Continuous lifts of disk rotations

A determinant-one projective lift of a rotation has two choices of sign. The continuous path
of square roots starting at phase one chooses the canonical clockwise lift. The sign of the
other lift after one full turn depends on the number of generator steps.
-/

@[expose] public section

open Complex Matrix Metric
open scoped ComplexConjugate

namespace TDCSG.Family

/-- The phase that lifts a clockwise rotation through angle `2 * t`. -/
noncomputable def clockwiseSpinPhase (t : ℝ) : ℂ :=
  exp (-((t : ℂ) * I))

/-- The clockwise spin phase depends continuously on its parameter. -/
@[fun_prop]
theorem continuous_clockwiseSpinPhase : Continuous clockwiseSpinPhase := by
  unfold clockwiseSpinPhase
  exact (continuous_ofReal.mul continuous_const).neg.cexp

/-- The clockwise lift starts at phase one. -/
@[simp]
theorem clockwiseSpinPhase_zero : clockwiseSpinPhase 0 = 1 := by
  simp [clockwiseSpinPhase]

/-- Squaring the clockwise spin phase gives the rotation multiplier. -/
theorem clockwiseSpinPhase_sq (t : ℝ) :
    clockwiseSpinPhase t ^ 2 = exp (-(2 * (t : ℂ) * I)) := by
  rw [clockwiseSpinPhase, ← exp_nat_mul]
  push_cast
  congr 1
  ring

/-- The continuous square root of the clockwise rotation path starting at one is unique. -/
theorem eq_clockwiseSpinPhase_of_continuous {s : ℝ → ℂ} (hs : Continuous s)
    (hs₀ : s 0 = 1) (hsq : ∀ t : ℝ, s t ^ 2 = exp (-(2 * (t : ℂ) * I))) :
    s = clockwiseSpinPhase := by
  let A : Set ℝ := {t | s t = clockwiseSpinPhase t}
  let B : Set ℝ := {t | s t = -clockwiseSpinPhase t}
  have hA : IsClosed A := isClosed_eq hs continuous_clockwiseSpinPhase
  have hB : IsClosed B := isClosed_eq hs continuous_clockwiseSpinPhase.neg
  have hcompl : Aᶜ = B := by
    ext t
    change (¬s t = clockwiseSpinPhase t) ↔ s t = -clockwiseSpinPhase t
    constructor
    · intro hne
      have h := (hsq t).trans (clockwiseSpinPhase_sq t).symm
      exact (eq_or_eq_neg_of_sq_eq_sq _ _ h).resolve_left hne
    · intro hneg hpos
      have heq := hpos.symm.trans hneg
      have hzero : clockwiseSpinPhase t = 0 := by
        linear_combination (1 / 2 : ℂ) * heq
      exact exp_ne_zero _ hzero
  have hAclopen : IsClopen A := ⟨hA, isClosed_compl_iff.mp (hcompl.symm ▸ hB)⟩
  have hA₀ : (0 : ℝ) ∈ A := by simp [A, hs₀]
  funext t
  have ht : t ∈ A := by
    rw [hAclopen.eq_univ ⟨0, hA₀⟩]
    exact Set.mem_univ _
  exact ht

/-- The continuous square root starting at negative one is the opposite phase path. -/
theorem eq_neg_clockwiseSpinPhase_of_continuous {s : ℝ → ℂ} (hs : Continuous s)
    (hs₀ : s 0 = -1) (hsq : ∀ t : ℝ, s t ^ 2 = exp (-(2 * (t : ℂ) * I))) :
    s = fun t ↦ -clockwiseSpinPhase t := by
  have hneg : (fun t ↦ -s t) = clockwiseSpinPhase :=
    eq_clockwiseSpinPhase_of_continuous hs.neg (by simp [hs₀]) (by simpa using hsq)
  funext t
  simpa using congrArg (fun f : ℝ → ℂ ↦ -f t) hneg

/-- The encoded phase is the endpoint of the clockwise lift for a single generator step. -/
theorem phase_encode_eq_clockwiseSpinPhase (n : ℕ) {r : ℝ} (hr : 0 < r) :
    phase (encode n r) = clockwiseSpinPhase (Real.pi / n) := by
  rw [phase_encode n hr, clockwiseSpinPhase, ofReal_div, ofReal_natCast, div_mul_eq_mul_div]

/-- On an active disk, the endpoint of the continuous lift starting at one gives the encoded
spin matrix at every point. -/
theorem spinPhaseMatrix_path_encode {s : ℝ → ℂ} (hs : Continuous s) (hs₀ : s 0 = 1)
    (hsq : ∀ t : ℝ, s t ^ 2 = exp (-(2 * (t : ℂ) * I))) (n : ℕ) {r : ℝ} (hr : 0 < r)
    {c z : ℂ} (hz : z ∈ closedBall c r) :
    spinPhaseMatrix c (s (Real.pi / n)) = spinMatrix c (encode n r) z := by
  have hz' : z ∈ closedBall c (‖encode n r‖ ^ 2) := by rwa [norm_encode_sq n hr.le]
  rw [eq_clockwiseSpinPhase_of_continuous hs hs₀ hsq, spinMatrix_of_mem hz',
    phase_encode_eq_clockwiseSpinPhase n hr]

/-- Repeating the generator lift selected by continuity gives the negative identity after one
clockwise turn and the identity after two clockwise turns. -/
theorem spinPhaseMatrix_path_encode_pow {s : ℝ → ℂ} (hs : Continuous s) (hs₀ : s 0 = 1)
    (hsq : ∀ t : ℝ, s t ^ 2 = exp (-(2 * (t : ℂ) * I))) {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) {c : ℂ} :
    spinPhaseMatrix c (s (Real.pi / n)) ^ n = -1 ∧
      spinPhaseMatrix c (s (Real.pi / n)) ^ (2 * n) = 1 := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  rw [spinPhaseMatrix_path_encode hs hs₀ hsq n hr hc]
  exact ⟨spinMatrix_encode_pow hn hr hc, spinMatrix_encode_pow_double hn hr hc⟩

/-- The opposite lift gives the negative identity after `n` steps for an even order, and
the identity for an odd order. -/
theorem spinPhaseMatrix_neg_encode_pow {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) (c : ℂ) :
    spinPhaseMatrix c (-(phase (encode n r))) ^ n = if Even n then -1 else 1 := by
  have hphase : phase (encode n r) ^ n = -1 := by
    rw [phase_encode n hr, ← exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), exp_neg_pi_mul_I]
  rw [spinPhaseMatrix_pow, ← neg_one_mul (phase (encode n r)), mul_pow, hphase]
  by_cases he : Even n
  · rw [ite_eq_left he, he.neg_one_pow, one_mul, spinPhaseMatrix_neg, spinPhaseMatrix_one]
  · have ho := Nat.not_even_iff_odd.mp he
    rw [ite_eq_right he, ho.neg_one_pow, neg_one_mul, neg_neg, spinPhaseMatrix_one]

/-- The phase matrix implements the rotation in homogeneous coordinates. -/
private theorem spinPhaseMatrix_projective (c : ℂ) {s : ℂ} (hs : ‖s‖ = 1) (z : ℂ) :
    (spinPhaseMatrix c s *ᵥ ![z, 1]) 0 =
      (c + s ^ 2 * (z - c)) * (spinPhaseMatrix c s *ᵥ ![z, 1]) 1 := by
  have hconj : s * conj s = 1 := by simp [Complex.mul_conj', hs]
  simp only [spinPhaseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero,
    cons_val_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
    mul_one]
  linear_combination -(s * (z - c)) * hconj

/-- A determinant-one complex matrix implements the rotation on a positive-radius disk
exactly when it is the phase matrix or its negative. -/
theorem projectiveOn_closedBall_iff_eq_spinPhaseMatrix_or_neg
    {M : Matrix (Fin 2) (Fin 2) ℂ} {c s : ℂ} {r : ℝ}
    (hr : 0 < r) (hs : ‖s‖ = 1) (hdet : M.det = 1) :
    (∀ z ∈ closedBall c r,
      (M *ᵥ ![z, 1]) 0 = (c + s ^ 2 * (z - c)) * (M *ᵥ ![z, 1]) 1) ↔
      M = spinPhaseMatrix c s ∨ M = -spinPhaseMatrix c s := by
  constructor
  · intro hM
    have h {z : ℂ} (hz : z ∈ closedBall c r) :
        M 0 0 * z + M 0 1 = (c + s ^ 2 * (z - c)) * (M 1 0 * z + M 1 1) := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hM z hz
    have hcenter := h (mem_closedBall_self hr.le)
    have hplus := h (z := c + (r : ℂ)) (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hr.le])
    have hminus := h (z := c - (r : ℂ)) (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        Complex.norm_of_nonneg hr.le])
    have hsne : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
    have hrne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hquad : (2 * s ^ 2 * (r : ℂ) ^ 2) * M 1 0 = 0 := by
      linear_combination 2 * hcenter - hplus - hminus
    have hlower : M 1 0 = 0 :=
      (mul_eq_zero.mp hquad).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hsne)) (pow_ne_zero _ hrne))
    simp only [hlower, zero_mul, zero_add] at hcenter hplus
    have hlin : (r : ℂ) * (M 0 0 - s ^ 2 * M 1 1) = 0 := by
      linear_combination hplus - hcenter
    have ha : M 0 0 = s ^ 2 * M 1 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hrne)
    have hb : M 0 1 = (M 1 1 - M 0 0) * c := by
      linear_combination hcenter
    have hshape : M = !![M 0 0, (M 1 1 - M 0 0) * c; 0, M 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hlower]
    have hsq : (s * M 1 1) ^ 2 = 1 ^ 2 := by
      simp only [Matrix.det_fin_two, hlower, mul_zero, sub_zero] at hdet
      linear_combination hdet - M 1 1 * ha
    have hconj : s * conj s = 1 := by simp [Complex.mul_conj', hs]
    have hsqConj : s ^ 2 * conj s = s := by
      linear_combination s * hconj
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hpos | hneg
    · have hd : M 1 1 = conj s := mul_left_cancel₀ hsne (hpos.trans hconj.symm)
      have ha' : M 0 0 = s := by rw [ha, hd, hsqConj]
      exact Or.inl (by simpa only [ha', hd, spinPhaseMatrix] using hshape)
    · have hd : M 1 1 = -conj s := by
        apply mul_left_cancel₀ hsne
        rw [mul_neg, hconj, hneg]
      have ha' : M 0 0 = -s := by rw [ha, hd, mul_neg, hsqConj]
      refine Or.inr ?_
      rw [← spinPhaseMatrix_neg]
      simpa only [ha', hd, spinPhaseMatrix, map_neg] using hshape
  · rintro (rfl | h) z _
    · exact spinPhaseMatrix_projective c hs z
    · rw [h, ← spinPhaseMatrix_neg]
      simpa using (spinPhaseMatrix_projective c (s := -s) (by simpa using hs) z)

/-- The two signed phase matrices are the only determinant-one lifts of the rotation on the
complex plane. -/
theorem eq_spinPhaseMatrix_or_neg_of_projective
    {M : Matrix (Fin 2) (Fin 2) ℂ} {c s : ℂ} (hs : ‖s‖ = 1) (hdet : M.det = 1)
    (hM : ∀ z : ℂ, (M *ᵥ ![z, 1]) 0 = (c + s ^ 2 * (z - c)) * (M *ᵥ ![z, 1]) 1) :
    M = spinPhaseMatrix c s ∨ M = -spinPhaseMatrix c s := by
  exact (projectiveOn_closedBall_iff_eq_spinPhaseMatrix_or_neg (r := 1) zero_lt_one hs hdet).1
    (fun z _ ↦ hM z)

end TDCSG.Family

end
