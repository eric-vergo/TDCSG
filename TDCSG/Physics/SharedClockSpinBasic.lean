/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SharedClock
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Spin coordinates on the six-site shared clock

In a site-dependent affine frame, the two actual disk lifts act on the
six labels and a Boolean sign. The affine frame describes the full fibre.
-/

@[expose] public section

open Equiv Matrix Metric TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Physics.ThickClock
open TDCSG.Physics.SensorBlocks
open scoped ComplexConjugate

namespace TDCSG.Physics.SharedClock

/-- A label and the sign of the spin coordinates in its chosen frame. -/
abbrev SpinLabel := Fin 6 × Bool

/-- The closed disk test on the reference square and its two bays. -/
def spinActive (b : Bool) (i : Fin 6) : Bool :=
  if b then decide (i.val < 2 ∨ 4 ≤ i.val) else decide (i.val < 4)

theorem spinActive_iff (b : Bool) (i : Fin 6) :
    spinActive b i = true ↔ position i ∈ closedBall (center b) 2 := by
  have left (j : ZMod 4) : site reference j ∈ closedBall leftCenter 2 :=
    mem_closedBall.mpr (by rw [site_dist]; norm_num)
  have not_left (j : ZMod 4) : bay reference j ∉ closedBall leftCenter 2 := by
    intro hj
    have h := le_trans (bay_dist reference j) (mem_closedBall.mp hj)
    norm_num at h
  have right (j : ZMod 4) (hj : j.val < 2) :
      site reference j ∈ closedBall rightCenter 2 :=
    mem_closedBall.mpr ((square_test j).mpr hj)
  have not_right (j : ZMod 4) (hj : ¬ j.val < 2) :
      site reference j ∉ closedBall rightCenter 2 :=
    fun h ↦ hj ((square_test j).mp (mem_closedBall.mp h))
  have right_bay (j : ZMod 4) (hj : j.val < 2) :
      bay reference j ∈ closedBall rightCenter 2 := by
    rw [mem_closedBall, dist_eq_norm, show bay reference j - rightCenter =
      -(site reference j - rightCenter) by unfold bay rightCenter; ring, norm_neg, ← dist_eq_norm]
    exact (square_test j).mpr hj
  cases b <;> fin_cases i
  · exact iff_of_true rfl (left 0)
  · exact iff_of_true rfl (left 1)
  · exact iff_of_true rfl (left 2)
  · exact iff_of_true rfl (left 3)
  · exact iff_of_false (by decide) (not_left 0)
  · exact iff_of_false (by decide) (not_left 1)
  · exact iff_of_true rfl (right 0 (by decide))
  · exact iff_of_true rfl (right 1 (by decide))
  · exact iff_of_false (by decide) (not_right 2 (by decide))
  · exact iff_of_false (by decide) (not_right 3 (by decide))
  · exact iff_of_true rfl (right_bay 0 (by decide))
  · exact iff_of_true rfl (right_bay 1 (by decide))

/-- Left and right permutations of the six labels. -/
def turn (b : Bool) : Perm (Fin 6) :=
  if b then swap 0 4 * swap 1 5 else swap 0 1 * swap 0 2 * swap 0 3

private theorem turn_apply (b : Bool) (i : Fin 6) :
    turn b i = step (reduce (b, 1)) i := by
  cases b <;> fin_cases i <;> decide

/-- Negate exactly the named input labels. -/
def flipSpin (S : Finset (Fin 6)) : Perm SpinLabel :=
  prodCongrRight fun i ↦ if i ∈ S then swap false true else 1

theorem flipSpin_apply (S : Finset (Fin 6)) (i : Fin 6) (e : Bool) :
    flipSpin S (i, e) = (i, if i ∈ S then !e else e) := by
  by_cases h : i ∈ S <;> cases e <;> simp [flipSpin, h]

theorem sign_flipSpin (S : Finset (Fin 6)) : Perm.sign (flipSpin S) = (-1) ^ S.card := by
  rw [flipSpin, Perm.sign_prodCongrRight]
  simp only [apply_ite Perm.sign, Perm.sign_swap (by decide : false ≠ true),
    map_one, ← Finset.prod_filter, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- The input labels where the generator reverses the chosen spin coordinates. -/
def turnMask (b : Bool) : Finset (Fin 6) :=
  if b then {4, 5} else {1}

/-- A single positive disk turn in the chosen spin coordinates. -/
def spinTurn (b : Bool) : Perm SpinLabel :=
  prodCongrLeft (fun _ ↦ turn b) * flipSpin (turnMask b)

theorem spinTurn_apply (b : Bool) (i : Fin 6) (e : Bool) :
    spinTurn b (i, e) = (turn b i, if i ∈ turnMask b then !e else e) := by
  rw [spinTurn, Perm.mul_apply, flipSpin_apply, prodCongrLeft_apply]

private theorem sign_turn (b : Bool) : Perm.sign (turn b) = if b then 1 else -1 := by
  cases b <;> simp [turn, show (0 : Fin 6) ≠ 1 by decide,
    show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 3 by decide,
    show (0 : Fin 6) ≠ 4 by decide, show (1 : Fin 6) ≠ 5 by decide]

private theorem sign_spinTurn (b : Bool) : Perm.sign (spinTurn b) = Perm.sign (turn b) := by
  rw [spinTurn, map_mul, Perm.sign_prodCongrLeft, Fintype.prod_bool,
    sign_flipSpin, sign_turn]
  cases b <;> simp [turnMask, show (4 : Fin 6) ≠ 5 by decide]

/-- The positional projection of a word as a six-site permutation. -/
def baseRun : Word → Perm (Fin 6)
  | [] => 1
  | (b, k) :: w => turn b ^ k * baseRun w

/-- The six-site lifted action in the chosen spin coordinates. -/
def spinRun : Word → Perm SpinLabel
  | [] => 1
  | (b, k) :: w => spinTurn b ^ k * spinRun w

theorem sign_spinRun (w : Word) : Perm.sign (spinRun w) = Perm.sign (baseRun w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    simp only [spinRun, baseRun, map_mul, map_zpow, sign_spinTurn, ih]

noncomputable section

/-- The half-angle phase of an encoded order at radius two. -/
def alpha (n : ℕ) : ℂ := Family.phase (encode n 2)

private theorem alpha_pow {n : ℕ} (hn : n ≠ 0) : alpha n ^ n = -1 := by
  rw [alpha, phase_encode _ (by norm_num), ← Complex.exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Complex.exp_neg_pi_mul_I]

/-- Parallel phases from the first site along left and right generator edges. -/
def beta : Fin 6 → ℂ :=
  ![1, alpha 4 ^ 3, alpha 4 ^ 2, alpha 4, alpha 2, alpha 2 * alpha 4 ^ 3]

private theorem norm_beta (i : Fin 6) : ‖beta i‖ = 1 := by
  fin_cases i <;> simp [beta, alpha, norm_phase, norm_pow]

/-- The affine frame with its columns scaled by the chosen phases. -/
def fiberFrame (i : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  affineFrame (position i) * spinPhaseMatrix 0 (beta i)

private theorem det_fiberFrame (i : Fin 6) : (fiberFrame i).det = 1 := by
  rw [fiberFrame, det_mul, spinPhaseMatrix_det _ (norm_beta i)]
  simp [affineFrame, det_fin_two_of]

/-- Encode both homogeneous spin coordinates in the frame at a labelled site. -/
def spinChart (s : SpinLabel) (v : SpinFiber) : SpinBundle :=
  (position s.1, fiberFrame s.1 *ᵥ (if s.2 then -v else v))

theorem spinChart_surjective_fiber (i : Fin 6) (v : SpinFiber) :
    ∃ t, spinChart (i, false) t = (position i, v) := by
  refine ⟨(fiberFrame i).adjugate *ᵥ v, ?_⟩
  simp [spinChart, mulVec_mulVec, mul_adjugate, det_fiberFrame]

theorem spinChart_flip (S : Finset (Fin 6)) (i : Fin 6) (v : SpinFiber) :
    spinChart (flipSpin S (i, false)) v =
      spinChart (i, false) (if i ∈ S then -v else v) := by
  by_cases hi : i ∈ S <;> simp [flipSpin_apply, spinChart, hi]

private def localPhase (b : Bool) (i : Fin 6) : ℂ :=
  spinGatePhase (center b) (encode (if b then 2 else 4) 2) (position i)

private theorem localPhase_eq (b : Bool) (i : Fin 6) :
    localPhase b i = if spinActive b i then alpha (if b then 2 else 4) else 1 := by
  classical
  simp only [localPhase, spinGatePhase, norm_encode_sq _ (by norm_num : (0 : ℝ) ≤ 2),
    ← spinActive_iff, alpha]

private theorem frame_phase (b : Bool) (i : Fin 6) :
    localPhase b i * beta i = if i ∈ turnMask b then -beta (turn b i) else beta (turn b i) := by
  have ha := alpha_pow (n := 4) (by decide)
  have hb := alpha_pow (n := 2) (by decide)
  rw [localPhase_eq]
  cases b <;> fin_cases i
  · exact mul_one _
  · change alpha 4 * alpha 4 ^ 3 = -1
    rwa [← pow_succ']
  · exact (pow_succ' (alpha 4) 2).symm
  · exact (pow_two (alpha 4)).symm
  · exact one_mul _
  · exact one_mul _
  · exact mul_one _
  · rfl
  · exact one_mul _
  · exact one_mul _
  · change alpha 2 * alpha 2 = -1
    rwa [← pow_two]
  · change alpha 2 * (alpha 2 * alpha 4 ^ 3) = -(alpha 4 ^ 3)
    rw [← mul_assoc, ← pow_two, hb, neg_one_mul]

private theorem matrix_fiberFrame (b : Bool) (i : Fin 6) :
    spinMatrix (center b) (encode (if b then 2 else 4) 2) (position i) * fiberFrame i =
      if i ∈ turnMask b then -fiberFrame (turn b i) else fiberFrame (turn b i) := by
  have hp : spinPerm (center b) (encode (if b then 2 else 4) 2) (position i) =
      position (turn b i) := by
    rw [turn_apply, ← signed_step (b, 1) i, zpow_one]
    rfl
  have hd (z : ℂ) : Matrix.diagonal ![z, conj z] = spinPhaseMatrix 0 z := by
    simp [Matrix.diagonal_vec2, spinPhaseMatrix]
  rw [fiberFrame, ← mul_assoc, spinMatrix_mul_affineFrame, hp, hd, mul_assoc,
    spinPhaseMatrix_mul, ← localPhase, frame_phase]
  by_cases hi : i ∈ turnMask b <;> simp [hi, fiberFrame]

private theorem gate_spinChart (b : Bool) (s : SpinLabel) (v : SpinFiber) :
    (gate 4 2 2 b).2 (spinChart s v) = spinChart (spinTurn b s) v := by
  obtain ⟨i, e⟩ := s
  have hp : (gate 4 2 2 b).1 (position i) = position (turn b i) := by
    rw [turn_apply, ← signed_step (b, 1) i, zpow_one]
  rw [spinTurn_apply, spinChart, spinChart]
  change (_, spinMatrix (center b) (encode (if b then 2 else 4) 2) (position i) *ᵥ
    (fiberFrame i *ᵥ (if e then -v else v))) = _
  rw [show spinPerm (center b) (encode (if b then 2 else 4) 2) (position i) = _ from hp,
    mulVec_mulVec, matrix_fiberFrame]
  by_cases hi : i ∈ turnMask b <;> cases e <;> simp [hi, Matrix.neg_mulVec, Matrix.mulVec_neg]

private theorem semiconj_zpow {α β : Type*} {f : α → β} {p : Perm α} {q : Perm β}
    (h : Function.Semiconj f p q) (k : ℤ) :
    Function.Semiconj f (p ^ k : Perm α) (q ^ k : Perm β) := by
  have hinv : Function.Semiconj f (p⁻¹ : Perm α) (q⁻¹ : Perm β) := by
    intro i
    apply q.injective
    calc
      q (f (p.symm i)) = f (p (p.symm i)) := (h _).symm
      _ = q (q.symm (f i)) := by simp
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Perm.coe_pow] using h.iterate_right n
  | negSucc n =>
    simpa only [zpow_negSucc, ← inv_pow, Perm.coe_pow] using hinv.iterate_right (n + 1)

/-- The finite signed action intertwines every signed word with the actual bundle. -/
theorem eval_spinChart (w : Word) (s : SpinLabel) (v : SpinFiber) :
    (eval 4 2 2 w).2 (spinChart s v) = spinChart (spinRun w s) v := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    have hc : Function.Semiconj (fun s ↦ spinChart s v) (spinTurn b) (gate 4 2 2 b).2 :=
      fun s ↦ (gate_spinChart b s v).symm
    rw [eval, spinRun, Prod.snd_mul, Perm.mul_apply, Perm.mul_apply, ih, gate_zpow_snd]
    exact (semiconj_zpow hc k _).symm

end

theorem spinRun_fst_baseRun (w : Word) (s : SpinLabel) :
    (spinRun w s).1 = baseRun w s.1 := by
  induction w generalizing s with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    have h : Function.Semiconj (Prod.fst : SpinLabel → Fin 6) (spinTurn b) (turn b) := by
      rintro ⟨i, e⟩
      rw [spinTurn_apply]
    rw [spinRun, baseRun, Perm.mul_apply, Perm.mul_apply, semiconj_zpow h k _, ih]

theorem baseRun_apply (w : Word) (i : Fin 6) : baseRun w i = run w i := by
  apply position_injective
  have h := congrArg Prod.fst (eval_spinChart w (i, false) 0)
  rw [eval_fst] at h
  change (eval 4 2 2 w).1 (position i) = position (spinRun w (i, false)).1 at h
  rw [eval_position, spinRun_fst_baseRun] at h
  exact h.symm

/-- Changing the sign bit at every site commutes with every lifted word. -/
theorem commute_spinRun (w : Word) : Commute (spinRun w) (flipSpin Finset.univ) := by
  induction w with
  | nil => exact Commute.one_left _
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    have h : Commute (spinTurn b) (flipSpin Finset.univ) := by
      apply Perm.ext
      rintro ⟨i, e⟩
      simp only [Perm.mul_apply, flipSpin_apply, spinTurn_apply, Finset.mem_univ, ite_true]
      split <;> cases e <;> rfl
    exact (h.zpow_left k).mul_left ih

end TDCSG.Physics.SharedClock
