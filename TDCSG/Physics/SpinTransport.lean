/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.AnalyticPeriods
public import TDCSG.Family.SpinLift
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spin transport in moving affine frames

Targets for a legal word with endpoint y and signed exponent e:
* M F(z) = F(y) D(s^e), where s is the encoded half phase and D(u) = diag(u, ū).
* D(s^e) is unitary. The homogeneous lift at a nonzero centre fails unitarity
  whenever its phase is nonreal.
* Inserting an active full turn preserves the point and negates the transport.
-/

@[expose] public section

open Complex Matrix Metric TDCSG.Family TDCSG.CriticalRadius.IntervalWalk
open scoped ComplexConjugate

namespace TDCSG.Physics

noncomputable section

/-- Signed turn of a letter in units of one clockwise generator. -/
def turn : Letter → ℤ
  | .a | .b => 1
  | .aInv | .bInv => -1

/-- Algebraic number of generator steps, retaining orientation. -/
def turns (w : List Letter) : ℤ := (w.map turn).sum

/-- The lift with the disk test made at the current point. Inverse letters invert
the selected phase, including the identity outside the disk. -/
def liftedLetter (n : ℕ) (r : ℝ) (l : Letter) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinPhaseMatrix l.center (spinGatePhase l.center (encode n r) z ^ turn l)

/-- Multiply from the left as successive letters act on columns. -/
def liftedWord (n : ℕ) (r : ℝ) : List Letter → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | [], _ => 1
  | l :: w, z => liftedWord n r w (l.perm n r z) * liftedLetter n r l z

/-- The matrix in the moving frame. -/
def rotor (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := spinPhaseMatrix 0 s

variable {n : ℕ} {r : ℝ} {l : Letter} {z s : ℂ}

theorem liftedLetter_forward (n : ℕ) (r : ℝ) (h : turn l = 1) (z : ℂ) :
    liftedLetter n r l z = spinMatrix l.center (encode n r) z := by
  simp [liftedLetter, h, spinMatrix]

theorem liftedLetter_backward (n : ℕ) (r : ℝ) (h : turn l = -1) (z : ℂ) :
    liftedLetter n r l z * spinMatrix l.center (encode n r) z = 1 := by
  have hn : spinGatePhase l.center (encode n r) z ≠ 0 := norm_ne_zero_iff.mp (by simp)
  simp [liftedLetter, h, spinMatrix, spinPhaseMatrix_mul, hn]

private theorem factor_eq (hr : 0 < r) (n : ℕ) (l : Letter) :
    l.factor n = (phase (encode n r) ^ turn l) ^ 2 := by
  rw [phase_encode n hr]
  cases l <;> simp only [Letter.factor, turn, zpow_one, zpow_neg, ← exp_neg,
    neg_neg, ← exp_nat_mul] <;> congr 1 <;> push_cast <;> ring

private theorem frame_mul (c z : ℂ) (hs : ‖s‖ = 1) :
    spinPhaseMatrix c s * affineFrame z = affineFrame (c + s ^ 2 * (z - c)) * rotor s := by
  have hu : s * conj s = 1 := by simp [Complex.mul_conj', hs]
  have he : s * z + (conj s - s) * c = (c + s ^ 2 * (z - c)) * conj s := by
    linear_combination -(s * (z - c)) * hu
  simp [rotor, affineFrame, spinPhaseMatrix, he]

theorem liftedLetter_frame (hr : 0 < r) (hz : z ∈ closedBall l.center r) (n : ℕ) :
    liftedLetter n r l z * affineFrame z =
      affineFrame (l.glob n z) * rotor (phase (encode n r) ^ turn l) := by
  classical
  simp only [liftedLetter, spinGatePhase, norm_encode_sq n hr.le, hz, ↓reduceIte,
    Letter.glob, factor_eq hr]
  exact frame_mul _ _ (by simp [norm_zpow])

theorem liftedWord_frame (hr : 0 < r) {w : List Letter} (hw : WordValid n r w z z) :
    liftedWord n r w z * affineFrame z =
      affineFrame (globalWord n w z) * rotor (phase (encode n r) ^ turns w) := by
  induction w generalizing z with
  | nil => simp [liftedWord, globalWord, turns, rotor]
  | cons l w ih =>
    obtain ⟨hz, _, hw⟩ := hw
    have hn : phase (encode n r) ≠ 0 := norm_ne_zero_iff.mp (by simp)
    rw [liftedWord, Letter.perm_apply_of_mem hz, Matrix.mul_assoc,
      liftedLetter_frame hr hz, ← Matrix.mul_assoc, ih hw, Matrix.mul_assoc, globalWord,
      show turns (l :: w) = turns w + turn l by simp [turns, add_comm], zpow_add₀ hn,
      rotor, rotor, rotor, spinPhaseMatrix_mul]

theorem rotor_unitary (hs : ‖s‖ = 1) : rotor s ∈ unitaryGroup (Fin 2) ℂ := by
  have hu : s * conj s = 1 := by simp [Complex.mul_conj', hs]
  have hv : conj s * s = 1 := by rw [mul_comm, hu]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotor, spinPhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]

theorem spinPhaseMatrix_not_unitary {c : ℂ} (hc : c ≠ 0) (hs : ‖s‖ = 1)
    (hne : conj s ≠ s) : spinPhaseMatrix c s ∉ unitaryGroup (Fin 2) ℂ := by
  intro h
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
  have hn : s ≠ 0 := norm_ne_zero_iff.mp (by simp [hs])
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [spinPhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two, hn, hc, sub_ne_zero.mpr hne] at he

theorem affineFrame_mul (x y : ℂ) : affineFrame x * affineFrame y = affineFrame (x + y) := by
  simp [affineFrame, add_comm]

@[simp] theorem affineFrame_zero : affineFrame 0 = 1 := by simp [affineFrame, one_fin_two]

/-- Recover the unitary transport by changing frames at both endpoints. -/
theorem moving_frame (hr : 0 < r) {w : List Letter} (hw : WordValid n r w z z) :
    affineFrame (-(applyWord n r w z)) * liftedWord n r w z * affineFrame z ∈
      unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mul_assoc, liftedWord_frame hr hw, applyWord_eq_globalWord_of_valid hw,
    ← Matrix.mul_assoc, affineFrame_mul, neg_add_cancel, affineFrame_zero, one_mul]
  exact rotor_unitary (by simp [norm_zpow])
/-- The existing spin bundle action, with inverse permutations for inverse letters. -/
def bundleLetter (n : ℕ) (r : ℝ) (l : Letter) : Equiv.Perm SpinBundle :=
  if turn l = 1 then spinBundlePerm l.center (encode n r)
  else (spinBundlePerm l.center (encode n r))⁻¹

/-- Ordered product in the permutation group of the bundle. -/
def bundleWord (n : ℕ) (r : ℝ) : List Letter → Equiv.Perm SpinBundle
  | [] => 1
  | l :: w => bundleWord n r w * bundleLetter n r l

theorem bundleLetter_apply (hr : 0 ≤ r) (n : ℕ) (l : Letter) (z : ℂ) (v : SpinFiber) :
    bundleLetter n r l (z, v) = (l.perm n r z, liftedLetter n r l z *ᵥ v) := by
  by_cases h : turn l = 1
  · rw [bundleLetter, ite_eq_left h, spinBundlePerm_apply, spinPerm_encode _ _ hr,
      liftedLetter_forward n r h]
    cases l <;> first | rfl | contradiction
  · have ht : turn l = -1 := by cases l <;> first | rfl | contradiction
    have hp : spinPerm l.center (encode n r) (l.perm n r z) = z := by
      rw [spinPerm_encode _ _ hr]
      cases l <;> first | contradiction | exact Equiv.apply_symm_apply _ _
    have hm : spinMatrix l.center (encode n r) (l.perm n r z) =
        spinMatrix l.center (encode n r) z :=
      (spinMatrix_spinPerm _ _ _).symm.trans (congrArg _ hp)
    rw [bundleLetter, ite_eq_right h, Equiv.Perm.inv_eq_iff_eq, spinBundlePerm_apply, hp, hm,
      mulVec_mulVec, mul_eq_one_comm.mp (liftedLetter_backward n r ht z), one_mulVec]

theorem bundleWord_apply (hr : 0 ≤ r) (n : ℕ) (w : List Letter) (z : ℂ) (v : SpinFiber) :
    bundleWord n r w (z, v) = (applyWord n r w z, liftedWord n r w z *ᵥ v) := by
  induction w generalizing z v with
  | nil => simp [bundleWord, liftedWord, applyWord]
  | cons l w ih =>
    rw [bundleWord, Equiv.Perm.mul_apply, bundleLetter_apply hr, ih, applyWord, liftedWord,
      mulVec_mulVec]

/-- A full forward turn at an active disk reverses every subsequent spinor. -/
theorem bundleWord_insert (hn : n ≠ 0) (hr : 0 < r) (hl : turn l = 1)
    (hz : z ∈ closedBall l.center r) (w : List Letter) (v : SpinFiber) :
    bundleWord n r (List.replicate n l ++ w) (z, v) =
      (applyWord n r w z, -(liftedWord n r w z *ᵥ v)) := by
  have h (k : ℕ) : bundleWord n r (List.replicate k l ++ w) =
      bundleWord n r w * spinBundlePerm l.center (encode n r) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, bundleWord, ih, bundleLetter, ite_eq_left hl,
        mul_assoc, pow_succ]
  obtain ⟨hm, hp⟩ := spinMatrix_diskPerm_encode_pow hn hr hz
  rw [h, Equiv.Perm.mul_apply, spinBundlePerm_pow_apply, spinPerm_encode _ _ hr.le, hp, hm,
    Equiv.Perm.one_apply, neg_mulVec, one_mulVec, bundleWord_apply hr.le, mulVec_neg]

end
end TDCSG.Physics
end
