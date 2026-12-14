/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinSelector

/-!
# One calibrated setting at known rotation order

The first-line phase belongs to a known finite group. A calibrated quadrature
chosen away from every reflection axis of that group separates all its elements.
-/

public noncomputable section

open Complex
open scoped ComplexConjugate InnerProductSpace
open TDCSG.Family TDCSG.Physics.Holography.LoopSelector
  TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.SpinSelector

variable {n : ℕ} {r : ℝ} {z : ℂ}

/-- A phase setting halfway between consecutive reflection axes of the roots
of unity of order `2 * n`. -/
@[expose] def finitePhase (n : ℕ) : ℂ := Family.phase (encode (4 * n) 1)

theorem norm_finitePhase (n : ℕ) : ‖finitePhase n‖ = 1 := norm_phase _

theorem finitePhase_pow (hn : n ≠ 0) : finitePhase n ^ (4 * n) = -1 := by
  rw [finitePhase, phase_encode _ one_pos, ← exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by decide) hn)), exp_neg_pi_mul_I]

private theorem eq_or_eq_conj_of_re_eq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hre : a.re = b.re) : a = b ∨ a = conj b := by
  have ha' := Complex.sq_norm a
  have hb' := Complex.sq_norm b
  rw [ha, Complex.normSq_apply, hre] at ha'
  rw [hb, Complex.normSq_apply] at hb'
  have hi : a.im ^ 2 = b.im ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
  · exact Or.inl (Complex.ext hre h)
  · exact Or.inr (Complex.ext (by simpa using hre) (by simpa using h))

/-- One appropriately phased real quadrature is injective on the possible
holonomies at known order. -/
theorem finitePhase_inj (hn : n ≠ 0) {a b : ℂ} (ha : a ^ (2 * n) = 1) (hb : b ^ (2 * n) = 1)
    (h : (finitePhase n * a).re = (finitePhase n * b).re) : a = b := by
  have hk : 2 * n ≠ 0 := Nat.mul_ne_zero two_ne_zero hn
  have hs : ‖finitePhase n * a‖ = 1 := by
    rw [norm_mul, norm_finitePhase, Complex.norm_eq_one_of_pow_eq_one ha hk, one_mul]
  have ht : ‖finitePhase n * b‖ = 1 := by
    rw [norm_mul, norm_finitePhase, Complex.norm_eq_one_of_pow_eq_one hb hk, one_mul]
  rcases eq_or_eq_conj_of_re_eq hs ht h with he | he
  · exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [norm_finitePhase]; norm_num)) he
  · have hm : finitePhase n * finitePhase n * (a * b) = 1 := by
      calc
        _ = (finitePhase n * a) * (finitePhase n * b) := by ring
        _ = conj (finitePhase n * b) * (finitePhase n * b) := by rw [he]
        _ = 1 := by rw [mul_comm, Complex.mul_conj', ht]; norm_num
    have hp := congrArg (fun c : ℂ ↦ c ^ (2 * n)) hm
    simp only [mul_pow, ha, hb, mul_one, one_pow] at hp
    rw [← mul_pow, ← pow_two, ← pow_mul, show 2 * (2 * n) = 4 * n by omega,
      finitePhase_pow hn] at hp
    exact (neg_ne_self.mpr one_ne_zero hp).elim

/-- For a literal closed word, one balanced-selector optimum at the calibrated
setting determines its phase among all literal closed words at that order. -/
theorem pathPhase_eq_of_one_optimum (hn : n ≠ 0) (hr : 0 < r) {u v : List Letter}
    (hu : applyWord n r u z = z) (hv : applyWord n r v z = z) {E : ℝ}
    (hEu : IsOptimum hn hr [] u z (finitePhase n) (1 / 2) E)
    (hEv : IsOptimum hn hr [] v z (finitePhase n) (1 / 2) E) :
    pathPhase n r u z = pathPhase n r v z := by
  have hnorm := norm_finitePhase n
  have hresponse (w : List Letter) (hw : applyWord n r w z = z) :
      quadrature (transport hn hr [] (ket z)) (transport hn hr w (ket z)) (finitePhase n) =
        (finitePhase n * pathPhase n r w z).re := by
    rw [quadrature, inner_transport, ite_eq_left (show applyWord n r [] z =
      applyWord n r w z from hw.symm), show pathPhase n r [] z = 1 from rfl, map_one, one_mul]
  have he := (hEu.unique (optimal_balanced hn hr [] u z hnorm)).symm.trans
    (hEv.unique (optimal_balanced hn hr [] v z hnorm))
  rw [hresponse u hu, hresponse v hv] at he
  have hbound (w : List Letter) : |(finitePhase n * pathPhase n r w z).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, hnorm, norm_pathPhase hn hr, mul_one]
  apply finitePhase_inj hn
    (spinLiftPhase_pow hn hr (wordLift n r u).property z)
    (spinLiftPhase_pow hn hr (wordLift n r v).property z)
  have h := inverse_lipschitz (by norm_num : (0 : ℝ) < 3) (hbound u) (hbound v)
  rwa [he, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h

end TDCSG.SpinSelector
