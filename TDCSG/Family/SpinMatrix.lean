/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TDCSG.Family.Spin

/-!
# Matrix lifts of spin permutations

A unit phase acts by a determinant-one matrix on homogeneous coordinates. On an active disk
the projective action has multiplier equal to the square of the phase, so opposite phases
induce the same rotation. The lift of an encoded order-`n` generator on its disk reaches the
negative identity at the `n`-th power and the identity at the `2n`-th power.

The matrix depends on the evaluation point through the disk membership test.
-/

@[expose] public section

open Complex Matrix Metric
open scoped ComplexConjugate

namespace TDCSG.Family

/-- The homogeneous-coordinate matrix of a phase around the centre `c`. -/
noncomputable def spinPhaseMatrix (c s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s, (conj s - s) * c; 0, conj s]

open Classical in
/-- The phase selected by the disk membership test, with phase one outside the disk. -/
noncomputable def spinGatePhase (c w z : ℂ) : ℂ :=
  if z ∈ closedBall c (‖w‖ ^ 2) then phase w else 1

/-- The homogeneous-coordinate lift of a spin permutation at a point. -/
noncomputable def spinMatrix (c w z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinPhaseMatrix c (spinGatePhase c w z)

/-- The affine frame whose second column is the homogeneous coordinate vector of `z`. -/
noncomputable def affineFrame (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, z; 0, 1]

private theorem mul_conj_eq_one_of_norm_eq_one {s : ℂ} (hs : ‖s‖ = 1) :
    s * conj s = 1 := by
  simp [Complex.mul_conj', hs]

/-- A unit phase gives a matrix of determinant one. -/
theorem spinPhaseMatrix_det (c : ℂ) {s : ℂ} (hs : ‖s‖ = 1) :
    (spinPhaseMatrix c s).det = 1 := by
  simpa [spinPhaseMatrix, det_fin_two_of] using mul_conj_eq_one_of_norm_eq_one hs

/-- Matrix multiplication realises phase multiplication at a fixed centre. -/
theorem spinPhaseMatrix_mul (c s t : ℂ) :
    spinPhaseMatrix c s * spinPhaseMatrix c t = spinPhaseMatrix c (s * t) := by
  have h : s * ((conj t - t) * c) + (conj s - s) * c * conj t =
      (conj s * conj t - s * t) * c := by ring
  simp [spinPhaseMatrix, map_mul, h]

/-- Phase one gives the identity matrix. -/
@[simp]
theorem spinPhaseMatrix_one (c : ℂ) : spinPhaseMatrix c 1 = 1 := by
  simp [spinPhaseMatrix, one_fin_two]

/-- Opposite phases give opposite matrices. -/
@[simp]
theorem spinPhaseMatrix_neg (c s : ℂ) : spinPhaseMatrix c (-s) = -spinPhaseMatrix c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinPhaseMatrix]
  ring

/-- Natural powers of the phase matrix are obtained by raising the phase to the same power. -/
theorem spinPhaseMatrix_pow (c s : ℂ) (k : ℕ) :
    spinPhaseMatrix c s ^ k = spinPhaseMatrix c (s ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, spinPhaseMatrix_mul]

/-- The phase selected at any point has norm one. -/
@[simp]
theorem norm_spinGatePhase (c w z : ℂ) : ‖spinGatePhase c w z‖ = 1 := by
  classical
  by_cases hz : z ∈ closedBall c (‖w‖ ^ 2) <;> simp [spinGatePhase, hz]

/-- The conjugate phase is a nonzero scalar in the homogeneous-coordinate action. -/
theorem spinGatePhase_conj_ne_zero (c w z : ℂ) : conj (spinGatePhase c w z) ≠ 0 := by
  apply norm_ne_zero_iff.1
  simp

/-- At an active point, the lift is the matrix of the spin parameter's phase. -/
theorem spinMatrix_of_mem {c w z : ℂ} (hz : z ∈ closedBall c (‖w‖ ^ 2)) :
    spinMatrix c w z = spinPhaseMatrix c (phase w) := by
  classical
  simp [spinMatrix, spinGatePhase, hz]

/-- At an inactive point, the lift is the identity matrix. -/
theorem spinMatrix_of_notMem {c w z : ℂ} (hz : z ∉ closedBall c (‖w‖ ^ 2)) :
    spinMatrix c w z = 1 := by
  classical
  simp [spinMatrix, spinGatePhase, hz]

/-- The lift has determinant one at every point. -/
@[simp]
theorem spinMatrix_det (c w z : ℂ) : (spinMatrix c w z).det = 1 :=
  spinPhaseMatrix_det c (norm_spinGatePhase c w z)

/-- Reapplying a spin permutation uses the same matrix because disk membership is preserved. -/
theorem spinMatrix_spinPerm (c w z : ℂ) : spinMatrix c w (spinPerm c w z) = spinMatrix c w z := by
  classical
  simp only [spinMatrix, spinGatePhase, spinPerm_apply_mem_iff]

private theorem spinPerm_eq_spinGatePhase (c w z : ℂ) :
    spinPerm c w z = c + spinGatePhase c w z ^ 2 * (z - c) := by
  classical
  by_cases hz : z ∈ closedBall c (‖w‖ ^ 2)
  · simp [spinPerm_apply_of_mem hz, spinGatePhase, hz]
  · simp [spinPerm_apply_of_notMem hz, spinGatePhase, hz]

/-- The lift takes the affine frame at a point to the frame at its image, scaled on the two
columns by the selected phase and its conjugate. -/
theorem spinMatrix_mul_affineFrame (c w z : ℂ) :
    spinMatrix c w z * affineFrame z =
      affineFrame (spinPerm c w z) *
        diagonal ![spinGatePhase c w z, conj (spinGatePhase c w z)] := by
  let s := spinGatePhase c w z
  have hs : s * conj s = 1 := mul_conj_eq_one_of_norm_eq_one (norm_spinGatePhase c w z)
  have h : s * z + (conj s - s) * c = (c + s ^ 2 * (z - c)) * conj s := by
    linear_combination -(s * (z - c)) * hs
  dsimp only [s] at h
  simp only [spinMatrix, spinPhaseMatrix, spinPerm_eq_spinGatePhase, affineFrame, diagonal_vec2,
    mul_fin_two, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, h]

/-- The lift sends the homogeneous coordinates of a point to those of its image, scaled by the
conjugate phase. -/
theorem spinMatrix_mulVec (c w z : ℂ) :
    spinMatrix c w z *ᵥ ![z, 1] =
      conj (spinGatePhase c w z) • ![spinPerm c w z, 1] := by
  have hcol (a : ℂ) : (affineFrame a).col 1 = ![a, 1] := by
    funext i
    fin_cases i <;> rfl
  have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ ↦ m.col 1)
    (spinMatrix_mul_affineFrame c w z)
  rw [col_mul_eq_mulVec_col, hcol] at h
  funext i
  have hi := congrFun h i
  rw [col_apply, mul_diagonal, ← col_apply (affineFrame (spinPerm c w z)) 1 i, hcol] at hi
  simpa only [cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_comm] using hi

/-- On the encoded disk, the lift reaches the negative identity at the `n`-th power. -/
theorem spinMatrix_encode_pow {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {c z : ℂ} (hz : z ∈ closedBall c r) :
    spinMatrix c (encode n r) z ^ n = -1 := by
  have hz' : z ∈ closedBall c (‖encode n r‖ ^ 2) := by rwa [norm_encode_sq n hr.le]
  have hphase : phase (encode n r) ^ n = -1 := by
    rw [phase_encode n hr, ← exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), exp_neg_pi_mul_I]
  rw [spinMatrix_of_mem hz', spinPhaseMatrix_pow, hphase, spinPhaseMatrix_neg, spinPhaseMatrix_one]

/-- On the encoded disk, the lift returns to the identity at the `2n`-th power. -/
theorem spinMatrix_encode_pow_double {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {c z : ℂ} (hz : z ∈ closedBall c r) :
    spinMatrix c (encode n r) z ^ (2 * n) = 1 := by
  simp [two_mul, pow_add, spinMatrix_encode_pow hn hr hz]

/-- At the `n`-th power the encoded disk rotation is the identity and its lift on the disk is the
negative identity. -/
theorem spinMatrix_diskPerm_encode_pow {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {c z : ℂ} (hz : z ∈ closedBall c r) :
    spinMatrix c (encode n r) z ^ n = -1 ∧ diskPerm n c r ^ n = 1 := by
  refine ⟨spinMatrix_encode_pow hn hr hz, Equiv.Perm.ext fun x ↦ ?_⟩
  rw [Equiv.Perm.coe_pow]
  change (diskRotation n c r)^[n] x = x
  rw [iterate_diskRotation_self hn]
  rfl

end TDCSG.Family

end
