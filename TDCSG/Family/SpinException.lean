/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SpinKernel
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# An order-two lift with a nonsign phase

At radius two the sixth power of the product of the two half-turn lifts fixes the plane.
At the left centre its phase is the negative imaginary unit. Both facts follow by
tracking the cyclic action of the half-turns and the disk tests along the cycles.
-/

@[expose] public section

open Complex Equiv Matrix Metric Set

namespace TDCSG.Family

local notation "A" => spinLiftGenerator 2 2 leftCenter
local notation "B" => spinLiftGenerator 2 2 rightCenter
local notation "P" => (A * B)
local notation "F" => (P.1)
local notation "L" => closedBall leftCenter (2 : ℝ)
local notation "R" => closedBall rightCenter (2 : ℝ)

private theorem mem_A : A ∈ spinLiftGroup 2 2 :=
  Subgroup.subset_closure (by simp)

private theorem mem_B : B ∈ spinLiftGroup 2 2 :=
  Subgroup.subset_closure (by simp)

private theorem mem_P : P ∈ spinLiftGroup 2 2 :=
  (spinLiftGroup 2 2).mul_mem mem_A mem_B

private theorem phase_encode_two_two : phase (encode 2 2) = -I := by
  rw [phase_encode 2 (by norm_num)]
  convert exp_neg_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

private theorem halfTurn_apply_of_mem {c z : ℂ} (hz : z ∈ closedBall c (2 : ℝ)) :
    (spinLiftGenerator 2 2 c).1 z = 2 * c - z := by
  have h := norm_encode_sq 2 (r := 2) (by norm_num)
  have hz' : z ∈ closedBall c (‖encode 2 2‖ ^ 2) := h.symm ▸ hz
  change spinPerm c (encode 2 2) z = _
  rw [spinPerm_apply_of_mem hz', phase_encode_two_two, neg_sq, I_sq]
  ring

private theorem halfTurn_apply_of_notMem {c z : ℂ} (hz : z ∉ closedBall c (2 : ℝ)) :
    (spinLiftGenerator 2 2 c).1 z = z := by
  have h := norm_encode_sq 2 (r := 2) (by norm_num)
  exact spinPerm_apply_of_notMem (h.symm ▸ hz)

private theorem halfTurn_mem_closedBall_iff (c z : ℂ) :
    (spinLiftGenerator 2 2 c).1 z ∈ closedBall c (2 : ℝ) ↔ z ∈ closedBall c (2 : ℝ) := by
  simpa only [spinLiftGenerator, norm_encode_sq 2 (r := 2) (by norm_num)] using
    spinPerm_apply_mem_iff c (encode 2 2) z

private theorem halfTurn_apply_apply (c z : ℂ) :
    (spinLiftGenerator 2 2 c).1 ((spinLiftGenerator 2 2 c).1 z) = z := by
  have h := spinLiftGenerator_pow (n := 2) (r := 2) (by decide) (by norm_num) c
  rw [pow_two] at h
  simpa only [Prod.fst_mul, Perm.mul_apply, Perm.one_apply] using
    congrArg (fun f : Perm ℂ × Perm SpinBundle ↦ f.1 z) h

private theorem pow_mul_apply_of_pow_apply {f : Perm ℂ} {m : ℕ} {z : ℂ}
    (hz : (f ^ m) z = z) (k : ℕ) : (f ^ (m * k)) z = z := by
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Perm.mul_apply, hz, ih]

private theorem pow_apply_fixed_iff {f : Perm ℂ} {k : ℕ} {z : ℂ} :
    (f ^ k) (f z) = f z ↔ (f ^ k) z = z := by
  have h := congrArg (fun e : Perm ℂ ↦ e z) ((Commute.refl f).pow_right k).eq
  simp only [Perm.mul_apply] at h
  rw [← h, f.apply_eq_iff_eq]

private theorem leftCenter_mem_right : leftCenter ∈ R := by
  norm_num [mem_closedBall, dist_eq_norm, leftCenter, rightCenter, sub_eq_add_neg, ← neg_add]

private theorem rightCenter_mem_left : rightCenter ∈ L := by
  norm_num [mem_closedBall, dist_eq_norm, leftCenter, rightCenter]

private theorem three_notMem_left : (3 : ℂ) ∉ L := by
  norm_num [mem_closedBall, dist_eq_norm, leftCenter]

private theorem three_mem_right : (3 : ℂ) ∈ R := by
  norm_num [mem_closedBall, dist_eq_norm, rightCenter]

private theorem neg_three_notMem_right : (-3 : ℂ) ∉ R := by
  norm_num [mem_closedBall, dist_eq_norm, rightCenter, sub_eq_add_neg, ← neg_add]

private theorem neg_three_mem_left : (-3 : ℂ) ∈ L := by
  norm_num [mem_closedBall, dist_eq_norm, leftCenter, sub_eq_add_neg]

private theorem rightTurn_leftCenter : B.1 leftCenter = 3 := by
  rw [halfTurn_apply_of_mem leftCenter_mem_right]
  norm_num [leftCenter, rightCenter]

private theorem rightTurn_three : B.1 (3 : ℂ) = leftCenter := by
  rw [← rightTurn_leftCenter, halfTurn_apply_apply]

private theorem product_leftCenter : F leftCenter = 3 := by
  change A.1 (B.1 leftCenter) = _
  rw [rightTurn_leftCenter, halfTurn_apply_of_notMem three_notMem_left]

private theorem product_three : F (3 : ℂ) = leftCenter := by
  change A.1 (B.1 (3 : ℂ)) = _
  rw [rightTurn_three, halfTurn_apply_of_mem (mem_closedBall_self (by norm_num) : leftCenter ∈ L)]
  ring

private theorem product_rightCenter : F rightCenter = -3 := by
  have h : B.1 rightCenter = rightCenter := by
    rw [halfTurn_apply_of_mem (mem_closedBall_self (by norm_num) : rightCenter ∈ R)]
    ring
  change A.1 (B.1 rightCenter) = _
  rw [h, halfTurn_apply_of_mem rightCenter_mem_left]
  norm_num [leftCenter, rightCenter]

private theorem product_neg_three : F (-3 : ℂ) = rightCenter := by
  change A.1 (B.1 (-3 : ℂ)) = _
  rw [halfTurn_apply_of_notMem neg_three_notMem_right, halfTurn_apply_of_mem neg_three_mem_left]
  norm_num [leftCenter, rightCenter]

private theorem abs_re_sub_le_two {c z : ℂ} (hz : z ∈ closedBall c (2 : ℝ)) :
    |z.re - c.re| ≤ 2 := by
  have h := abs_re_le_norm (z - c)
  rw [sub_re] at h
  exact h.trans (by simpa only [mem_closedBall, dist_eq_norm] using hz)

private theorem re_le_one_of_mem_left {z : ℂ} (hz : z ∈ L) : z.re ≤ 1 := by
  have h := (abs_le.mp (abs_re_sub_le_two hz)).2
  simp only [leftCenter, neg_re, one_re] at h
  linarith

private theorem neg_one_le_re_of_mem_right {z : ℂ} (hz : z ∈ R) : -1 ≤ z.re := by
  have h := (abs_le.mp (abs_re_sub_le_two hz)).1
  simp only [rightCenter, one_re] at h
  linarith

private theorem im_eq_of_abs_re_sub_eq_two {c z : ℂ} (hz : z ∈ closedBall c (2 : ℝ))
    (he : |z.re - c.re| = 2) : z.im = c.im := by
  have hnorm : ‖z - c‖ ≤ 2 := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hsq := pow_le_pow_left₀ (norm_nonneg (z - c)) hnorm 2
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, ← pow_two, ← pow_two] at hsq
  have hre : (z.re - c.re) ^ 2 = 4 := by rw [← sq_abs, he]; norm_num
  have him : (z.im - c.im) ^ 2 ≤ 0 := by linarith only [hre, hsq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm him (sq_nonneg _)))

private theorem eq_leftCenter_of_re_eq {z : ℂ} (hz : z ∈ R) (he : z.re = -1) :
    z = leftCenter := by
  refine Complex.ext (by simpa [leftCenter] using he) ?_
  have h := im_eq_of_abs_re_sub_eq_two hz (by norm_num [rightCenter, he])
  simpa [leftCenter, rightCenter] using h

private theorem eq_rightCenter_of_re_eq {z : ℂ} (hz : z ∈ L) (he : z.re = 1) :
    z = rightCenter := by
  refine Complex.ext (by simpa [rightCenter] using he) ?_
  have h := im_eq_of_abs_re_sub_eq_two hz (by norm_num [leftCenter, he])
  simpa [leftCenter, rightCenter] using h

private theorem pow_six_apply_of_mem_both {z : ℂ} (hL : z ∈ L) (hR : z ∈ R) :
    (F ^ 6) z = z := by
  by_cases hleft : z.re = -1
  · rw [eq_leftCenter_of_re_eq hR hleft]
    apply pow_mul_apply_of_pow_apply (m := 2) (k := 3)
    rw [pow_two, Perm.mul_apply, product_leftCenter, product_three]
  by_cases hright : z.re = 1
  · rw [eq_rightCenter_of_re_eq hL hright]
    apply pow_mul_apply_of_pow_apply (m := 2) (k := 3)
    rw [pow_two, Perm.mul_apply, product_rightCenter, product_neg_three]
  have hb : B.1 z ∉ L := by
    intro h
    have hre := re_le_one_of_mem_left h
    rw [halfTurn_apply_of_mem hR] at hre
    simp [rightCenter, sub_re] at hre
    exact hright (le_antisymm (re_le_one_of_mem_left hL) (by linarith))
  have ha : A.1 z ∉ R := by
    intro h
    have hre := neg_one_le_re_of_mem_right h
    rw [halfTurn_apply_of_mem hL] at hre
    simp [leftCenter, sub_re] at hre
    exact hleft (le_antisymm (by linarith) (neg_one_le_re_of_mem_right hR))
  have h₁ : F z = B.1 z := halfTurn_apply_of_notMem hb
  have h₂ : F (B.1 z) = A.1 z := by
    change A.1 (B.1 (B.1 z)) = _
    rw [halfTurn_apply_apply]
  have h₃ : F (A.1 z) = z := by
    change A.1 (B.1 (A.1 z)) = _
    rw [halfTurn_apply_of_notMem ha, halfTurn_apply_apply]
  apply pow_mul_apply_of_pow_apply (m := 3) (k := 2)
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
  change F (F (F z)) = z
  rw [h₁, h₂, h₃]

private theorem product_pow_six_apply (z : ℂ) : (F ^ 6) z = z := by
  by_cases hL : z ∈ L
  · by_cases hR : z ∈ R
    · exact pow_six_apply_of_mem_both hL hR
    · have h : F z = A.1 z := by
        change A.1 (B.1 z) = _
        rw [halfTurn_apply_of_notMem hR]
      by_cases ha : A.1 z ∈ R
      · apply pow_apply_fixed_iff.mp
        rw [h]
        exact pow_six_apply_of_mem_both ((halfTurn_mem_closedBall_iff _ _).2 hL) ha
      · apply pow_mul_apply_of_pow_apply (m := 2) (k := 3)
        rw [pow_two, Perm.mul_apply, h]
        change A.1 (B.1 (A.1 z)) = z
        rw [halfTurn_apply_of_notMem ha, halfTurn_apply_apply]
  · by_cases hR : z ∈ R
    · by_cases hb : B.1 z ∈ L
      · have h : F (B.1 z) = z := by
          change A.1 (B.1 (B.1 z)) = z
          rw [halfTurn_apply_apply, halfTurn_apply_of_notMem hL]
        rw [← h]
        exact pow_apply_fixed_iff.mpr
          (pow_six_apply_of_mem_both hb ((halfTurn_mem_closedBall_iff _ _).2 hR))
      · have h : F z = B.1 z := halfTurn_apply_of_notMem hb
        apply pow_mul_apply_of_pow_apply (m := 2) (k := 3)
        rw [pow_two, Perm.mul_apply, h]
        change A.1 (B.1 (B.1 z)) = z
        rw [halfTurn_apply_apply, halfTurn_apply_of_notMem hL]
    · have h : F z = z := by
        change A.1 (B.1 z) = z
        rw [halfTurn_apply_of_notMem hR, halfTurn_apply_of_notMem hL]
      exact pow_mul_apply_of_pow_apply (m := 1) (by simpa only [pow_one] using h) 6

private theorem halfTurn_phase_of_mem {c z : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hz : z ∈ closedBall c (2 : ℝ)) : spinLiftPhase (spinLiftGenerator 2 2 c) z = -I := by
  rw [spinLiftPhase_spinLiftGenerator (by decide) (by norm_num) hc,
    spinGatePhase, norm_encode_sq 2 (r := 2) (by norm_num), ite_eq_left hz, phase_encode_two_two]

private theorem halfTurn_phase_of_notMem {c z : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hz : z ∉ closedBall c (2 : ℝ)) : spinLiftPhase (spinLiftGenerator 2 2 c) z = 1 := by
  rw [spinLiftPhase_spinLiftGenerator (by decide) (by norm_num) hc,
    spinGatePhase, norm_encode_sq 2 (r := 2) (by norm_num), ite_eq_right hz]

private theorem phase_product_leftCenter : spinLiftPhase P leftCenter = -I := by
  rw [spinLiftPhase_mul (by decide) (by norm_num) mem_A mem_B, rightTurn_leftCenter,
    halfTurn_phase_of_notMem (by simp) three_notMem_left,
    halfTurn_phase_of_mem (by simp) leftCenter_mem_right, one_mul]

private theorem phase_product_three : spinLiftPhase P (3 : ℂ) = -1 := by
  rw [spinLiftPhase_mul (by decide) (by norm_num) mem_A mem_B, rightTurn_three,
    halfTurn_phase_of_mem (by simp) (mem_closedBall_self (by norm_num) : leftCenter ∈ L),
    halfTurn_phase_of_mem (by simp) three_mem_right, ← pow_two, neg_sq, I_sq]

private theorem firstFrame_pow_apply_iff_dvd {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r)
    {z : ℂ} (hz : G.1 z = z) {d : ℕ} (hphase : IsPrimitiveRoot (spinLiftPhase G z) d)
    (k : ℕ) : (G ^ k).2 (z, ![1, 0]) = (z, ![1, 0]) ↔ d ∣ k := by
  have hbase : (G ^ k).1 z = z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Prod.fst_mul, Perm.mul_apply, hz, ih]
  rw [spinLift_apply_first_frame_vec hn hr ((spinLiftGroup n r).pow_mem hG k), hbase,
    spinLiftPhase_pow_of_fixed hn hr hG hz]
  constructor
  · intro h
    exact (hphase.pow_eq_one_iff_dvd k).mp (congrArg (fun v : SpinBundle ↦ v.2 0) h)
  · intro h
    rw [(hphase.pow_eq_one_iff_dvd k).mpr h]

/-- At order and radius two, six pairs of half-turns fix every base point. -/
theorem spinLiftGenerator_two_mul_pow_six_fst : (P ^ 6).1 = 1 := by
  change (MonoidHom.fst (Perm ℂ) (Perm SpinBundle)) (P ^ 6) = 1
  rw [map_pow]
  exact Perm.ext product_pow_six_apply

private theorem product_sq_fst_left : (P ^ 2).1 leftCenter = leftCenter := by
  rw [pow_two, Prod.fst_mul, Perm.mul_apply, product_leftCenter, product_three]

/-- Two pairs of half-turns return the left centre and give it phase `I`. -/
theorem spinLiftGenerator_two_mul_sq_phase_left : spinLiftPhase (P ^ 2) leftCenter = I := by
  rw [pow_two, spinLiftPhase_mul (by decide) (by norm_num) mem_P mem_P, product_leftCenter,
    phase_product_three, phase_product_leftCenter, neg_one_mul, neg_neg]

/-- The first frame vector at the left centre returns after a multiple of four repeats of the
two-pair loop. -/
theorem spinLiftGenerator_two_mul_sq_apply_first_left_pow_iff (k : ℕ) :
    ((P ^ 2) ^ k).2 (leftCenter, ![1, 0]) = (leftCenter, ![1, 0]) ↔ 4 ∣ k := by
  refine firstFrame_pow_apply_iff_dvd (by decide) (by norm_num)
    ((spinLiftGroup 2 2).pow_mem mem_P 2) product_sq_fst_left ?_ k
  rw [spinLiftGenerator_two_mul_sq_phase_left]
  exact isPrimitiveRoot_I

/-- The pure lift given by six pairs of half-turns has phase `-I` at the left centre. -/
theorem spinLiftGenerator_two_mul_pow_six_phase_left :
    spinLiftPhase (P ^ 6) leftCenter = -I := by
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul,
    spinLiftPhase_pow_of_fixed (by decide) (by norm_num) ((spinLiftGroup 2 2).pow_mem mem_P 2)
      product_sq_fst_left, spinLiftGenerator_two_mul_sq_phase_left,
    show (3 : ℕ) = 2 + 1 by decide, pow_succ, I_sq, neg_one_mul]

/-- The pure lift multiplies the first frame vector at the left centre by `-I`. -/
theorem spinLiftGenerator_two_mul_pow_six_apply_first_left :
    (P ^ 6).2 (leftCenter, ![1, 0]) = (leftCenter, ![-I, 0]) := by
  rw [spinLift_apply_first_frame_vec (by decide) (by norm_num)
    ((spinLiftGroup 2 2).pow_mem mem_P 6), spinLiftGenerator_two_mul_pow_six_fst,
    Perm.one_apply, spinLiftGenerator_two_mul_pow_six_phase_left]

/-- The first frame vector at the left centre returns after a multiple of four repeats of the
six-pair lift. -/
theorem spinLiftGenerator_two_mul_pow_six_apply_first_left_pow_iff (k : ℕ) :
    ((P ^ 6) ^ k).2 (leftCenter, ![1, 0]) = (leftCenter, ![1, 0]) ↔ 4 ∣ k := by
  refine firstFrame_pow_apply_iff_dvd (by decide) (by norm_num)
    ((spinLiftGroup 2 2).pow_mem mem_P 6) ?_ ?_ k
  · rw [spinLiftGenerator_two_mul_pow_six_fst, Perm.one_apply]
  · rw [spinLiftGenerator_two_mul_pow_six_phase_left]
    exact isPrimitiveRoot_neg_I

private theorem mem_pure_product_pow_six : ((1 : Perm ℂ), (P ^ 6).2) ∈ spinLiftGroup 2 2 := by
  rw [← spinLiftGenerator_two_mul_pow_six_fst]
  exact (spinLiftGroup 2 2).pow_mem mem_P 6

private theorem phase_pure_product_pow_six_left :
    spinLiftPhase ((1 : Perm ℂ), (P ^ 6).2) leftCenter = -I := by
  rw [← spinLiftGenerator_two_mul_pow_six_fst]
  exact spinLiftGenerator_two_mul_pow_six_phase_left

/-- The left centre is finitely isolated at order and radius two. -/
theorem finitelyIsolated_two_two_leftCenter : FinitelyIsolated 2 2 leftCenter := by
  apply finitelyIsolated_of_pure_spinLiftPhase_sq_ne_one (by decide) (by norm_num)
    mem_pure_product_pow_six
  rw [phase_pure_product_pow_six_left, neg_sq, I_sq]
  norm_num

/-- At order and radius two there is a lift that fixes the plane and is distinct from every
sign permutation. -/
theorem exists_pure_spinLift_not_signPerm_two_two :
    ∃ G : Perm SpinBundle, ((1 : Perm ℂ), G) ∈ spinLiftGroup 2 2 ∧
      ∀ S : Set ℂ, G ≠ signPerm S := by
  refine ⟨(P ^ 6).2, mem_pure_product_pow_six, fun S h ↦ ?_⟩
  have hphase := phase_pure_product_pow_six_left
  rw [h] at hphase
  have him := congrArg Complex.im hphase
  by_cases hc : leftCenter ∈ S <;> norm_num [spinLiftPhase, signPerm_apply, hc] at him

end TDCSG.Family

end
