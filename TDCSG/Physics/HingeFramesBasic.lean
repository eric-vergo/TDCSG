/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingeSpinParity

/-! # Squared phases and the moving frame on a strict hinge -/

@[expose] public section

open Equiv Matrix Metric Set TDCSG.Family
open scoped ComplexConjugate

namespace TDCSG.Physics.HingeSpin

open SpinMask

noncomputable section

variable {ι : Type*} {N M : ℕ} {R : ℝ}

private def scale (s : ℂ) (v : SpinFiber) : SpinFiber :=
  spinPhaseMatrix 0 s *ᵥ v

private theorem scale_one (v : SpinFiber) : scale 1 v = v := by simp [scale]

private theorem scale_neg_one (v : SpinFiber) : scale (-1) v = -v := by
  simp [scale, neg_mulVec]

private theorem scale_mul (s t : ℂ) (v : SpinFiber) :
    scale s (scale t v) = scale (s * t) v := by
  rw [scale, scale, mulVec_mulVec, spinPhaseMatrix_mul, scale]

private theorem frame_surjective (z : ℂ) :
    Function.Surjective (fun v : SpinFiber ↦ affineFrame z *ᵥ v) := by
  have h : affineFrame z * affineFrame (-z) = 1 := by simp [affineFrame, one_fin_two]
  intro v
  refine ⟨affineFrame (-z) *ᵥ v, ?_⟩
  change affineFrame z *ᵥ (affineFrame (-z) *ᵥ v) = v
  rw [mulVec_mulVec, h, one_mulVec]

private theorem gate_frame (b : Bool) (z : ℂ) (v : SpinFiber) :
    (gate N M R b).2 (z, affineFrame z *ᵥ v) =
      ((gate N M R b).1 z, affineFrame ((gate N M R b).1 z) *ᵥ
        scale (spinGatePhase (center b) (encode (order N M b) R) z) v) := by
  simp only [gate, order, spinLiftGenerator, spinBundlePerm_apply, mulVec_mulVec,
    spinMatrix_mul_affineFrame]
  have h (s : ℂ) : diagonal ![s, conj s] = spinPhaseMatrix 0 s := by
    simp [diagonal_vec2, spinPhaseMatrix]
  rw [h, scale, mulVec_mulVec]

/-- A disk turn multiplies the displacement from its centre by the squared selected phase.
The equality also holds at inactive points. -/
theorem gate_displacement (b : Bool) (z : ℂ) :
    (gate N M R b).1 z - center b =
      spinGatePhase (center b) (encode (order N M b) R) z ^ 2 * (z - center b) := by
  classical
  simp only [gate, order, spinLiftGenerator, spinPerm_apply, spinGatePhase]
  split_ifs <;> simp

private def transportGroup (site field : ι → ℂ) (hne : ∀ i, field i ≠ 0) : Subgroup Lift where
  carrier := {g | ∃ (p : Perm ι) (s : ι → ℂ),
    (∀ i, g.1 (site i) = site (p i)) ∧
    (∀ i, field (p i) = s i ^ 2 * field i) ∧
    (∀ i (v : SpinFiber), g.2 (site i, affineFrame (site i) *ᵥ v) =
      (site (p i), affineFrame (site (p i)) *ᵥ scale (s i) v))}
  one_mem' := ⟨1, fun _ ↦ 1, by simp, by simp, by simp [scale_one]⟩
  mul_mem' := by
    rintro g h ⟨p, s, hp, hs, hgs⟩ ⟨q, t, hq, ht, hht⟩
    refine ⟨p * q, fun i ↦ s (q i) * t i, ?_, ?_, ?_⟩
    · simp [Perm.mul_apply, hp, hq]
    · intro i
      simp only [Perm.mul_apply, mul_pow, mul_assoc, ← ht i, ← hs (q i)]
    · simp [Perm.mul_apply, hgs, hht, scale_mul]
  inv_mem' := by
    rintro g ⟨p, s, hp, hs, hgs⟩
    have hsn (i : ι) : s i ≠ 0 := by
      intro h
      exact hne (p i) (by simp [hs i, h])
    refine ⟨p⁻¹, fun i ↦ (s (p.symm i))⁻¹, ?_, ?_, ?_⟩
    · intro i
      exact g.1.symm_apply_eq.mpr (by rw [hp, Perm.inv_def, p.apply_symm_apply])
    · intro i
      have ho := hs (p.symm i)
      rw [p.apply_symm_apply] at ho
      change field (p.symm i) = (s (p.symm i))⁻¹ ^ 2 * field i
      rw [ho, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hsn _)), one_mul]
    · intro i v
      apply g.2.symm_apply_eq.mpr
      rw [hgs, Perm.inv_def, p.apply_symm_apply, scale_mul, mul_inv_cancel₀ (hsn _), scale_one]

/-- If a nonvanishing field on registered sites transforms by the square of the phase
of each disk step, every actual word fixing the sites acts by scalar signs on
their full spin fibres. -/
theorem exists_signs_of_field [Finite ι] [DecidableEq ι]
    (site : ι → ℂ) (hinj : Function.Injective site) (turn : Bool → Perm ι)
    (field : ι → ℂ) (hne : ∀ i, field i ≠ 0)
    (hstep : ∀ b i, (gate N M R b).1 (site i) = site (turn b i))
    (hfield : ∀ b i, field (turn b i) =
      spinGatePhase (center b) (encode (order N M b) R) (site i) ^ 2 * field i)
    (w : Word) (hw : ∀ i, (eval N M R w).1 (site i) = site i) :
    ∃ S : Finset ι, ∀ i (v : SpinFiber),
      (eval N M R w).2 (site i, v) = (site i, if i ∈ S then -v else v) := by
  classical
  let := Fintype.ofFinite ι
  have hgate (b : Bool) : gate N M R b ∈ transportGroup site field hne := by
    refine ⟨turn b, fun i ↦ spinGatePhase (center b) (encode (order N M b) R) (site i),
      hstep b, hfield b, fun i v ↦ ?_⟩
    rw [gate_frame, hstep]
  have hword : eval N M R w ∈ transportGroup site field hne := by
    clear hw
    induction w with
    | nil => exact Subgroup.one_mem _
    | cons a w ih =>
      obtain ⟨b, k⟩ := a
      exact (transportGroup site field hne).mul_mem
        ((transportGroup site field hne).zpow_mem (hgate b) k) ih
  obtain ⟨p, s, hp, hs, hv⟩ := hword
  have hfix (i : ι) : p i = i := hinj ((hp i).symm.trans (hw i))
  have hsq (i : ι) : s i ^ 2 = 1 := by
    have h := hs i
    rw [hfix i, ← one_mul (field i)] at h
    exact mul_right_cancel₀ (hne i) (by simpa only [one_mul] using h.symm)
  refine ⟨Finset.univ.filter (fun i ↦ s i = -1), fun i v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := frame_surjective (site i) v
  rw [hv, hfix i]
  rcases sq_eq_one_iff.mp (hsq i) with h | h
  · simp [h, scale_one, show (1 : ℂ) ≠ -1 by norm_num]
  · simp [h, scale_neg_one, mulVec_neg]

namespace Register

variable [Fintype ι] (P : Register ι N M R)

private theorem joint_fixed_of_center (b : Bool) (i : ι) (hi : P.active b i)
    (hc : P.site i = center b) : P.turn b P.joint = P.joint := by
  have hi' : P.turn b i = i := by
    apply P.injective
    rw [← P.step, ← sub_eq_zero, show (gate N M R b).1 (P.site i) - P.site i =
      (gate N M R b).1 (P.site i) - center b by rw [← hc], gate_displacement, hc,
      sub_self, mul_zero]
  obtain ⟨k, hk⟩ := P.reachable b i hi
  apply (P.turn b ^ k).injective
  rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hk, hi']

private theorem eq_joint_of_fixed (b : Bool) (h : P.turn b P.joint = P.joint)
    (i : ι) (hi : P.active b i) : i = P.joint := by
  obtain ⟨k, hk⟩ := P.reachable b i hi
  exact hk.symm.trans (Perm.pow_apply_eq_self_of_apply_eq_self h k)

/-- The squared frame on one cycle, normalized to one at the joint. -/
def cycleField (b : Bool) (i : ι) : ℂ :=
  if P.site P.joint = center b then 1
    else (P.site i - center b) / (P.site P.joint - center b)

private theorem cycleField_joint (b : Bool) : P.cycleField b P.joint = 1 := by
  by_cases h : P.site P.joint = center b <;> simp [cycleField, h, sub_ne_zero]

private theorem cycleField_ne_zero (b : Bool) (i : ι) (hi : P.active b i) :
    P.cycleField b i ≠ 0 := by
  by_cases h : P.site P.joint = center b
  · simp [cycleField, h]
  have hn : P.site i ≠ center b := by
    intro hc
    have hj := P.eq_joint_of_fixed b (P.joint_fixed_of_center b i hi hc) i hi
    exact h (hj ▸ hc)
  simp [cycleField, h, sub_ne_zero, hn]

private theorem cycleField_turn (b : Bool) (i : ι) (hi : P.active b i) :
    P.cycleField b (P.turn b i) = scalarPhase P b i ^ 2 * P.cycleField b i := by
  by_cases hc : P.site P.joint = center b
  · have hf := P.joint_fixed_of_center b P.joint (P.active_joint b) hc
    have horder : order N M b = 1 := by
      rw [← P.card_active, Nat.card_eq_one_iff_exists]
      exact ⟨⟨P.joint, P.active_joint b⟩,
        fun j ↦ Subtype.ext (P.eq_joint_of_fixed b hf j j.property)⟩
    have hphase : scalarPhase P b i = -1 := by
      rw [scalarPhase, spinGatePhase, norm_encode_sq _ P.radius_pos.le,
        ite_eq_left ((P.mem_closedBall_iff b i).mpr hi), horder, phase_encode _ P.radius_pos]
      simpa only [Nat.cast_one, div_one] using Complex.exp_neg_pi_mul_I
    simp [cycleField, hc, hphase]
  simp only [cycleField, hc, ite_false]
  rw [← P.step, gate_displacement, mul_div_assoc, scalarPhase]

open Classical in
/-- On each cycle the displacement from its centre divided by the joint displacement.
An active centre, when it occurs, is its own order-one cycle and has value one. -/
def squaredFrame (i : ι) : ℂ :=
  if P.active false i then cycleField P false i else cycleField P true i

private theorem squaredFrame_eq (b : Bool) (i : ι) (hi : P.active b i) :
    P.squaredFrame i = P.cycleField b i := by
  cases b
  · simp [squaredFrame, hi]
  · by_cases hl : P.active false i
    · have hj := (P.overlap i).mp ⟨hl, hi⟩
      subst i
      simp [squaredFrame, hl, cycleField_joint]
    · simp [squaredFrame, hl]

theorem squaredFrame_ne_zero (i : ι) : P.squaredFrame i ≠ 0 := by
  rcases P.cover i with hl | hr
  · rw [P.squaredFrame_eq false i hl]
    exact P.cycleField_ne_zero false i hl
  · rw [P.squaredFrame_eq true i hr]
    exact P.cycleField_ne_zero true i hr

/-- The squared frame is transported by the square of the actual step phase. -/
theorem squaredFrame_turn (b : Bool) (i : ι) :
    P.squaredFrame (P.turn b i) = scalarPhase P b i ^ 2 * P.squaredFrame i := by
  by_cases hi : P.active b i
  · rw [P.squaredFrame_eq b i hi, P.squaredFrame_eq b _ ((P.active_turn b i).mpr hi)]
    exact P.cycleField_turn b i hi
  · rw [P.turn_fixed b i hi, scalarPhase, spinGatePhase, norm_encode_sq _ P.radius_pos.le,
      ite_eq_right ((P.mem_closedBall_iff b i).not.mpr hi), one_pow, one_mul]

end Register
end
end TDCSG.Physics.HingeSpin
end
