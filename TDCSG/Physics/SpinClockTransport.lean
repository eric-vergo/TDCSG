/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SpinGermBasic
public import TDCSG.Physics.SpinHolonomy

/-!
# The signed clock on an actual disk and on the fivefold suspension

An odd polygon admits a branch of its square roots on which every active
clockwise step acts by a minus sign. The fivefold suspension uses the same
interpolation at a different time scale, with its actual return cocycle.
-/

@[expose] public section

open TDCSG.Family TDCSG.Continuation TDCSG.Suspension
open ZMod Complex Metric Matrix
open scoped Real

namespace TDCSG.Physics.SpinClock

noncomputable section

variable {N : ℕ} [NeZero N] {r : ℝ} {z c : ℂ}

/-- Choose a lift of each radial direction, with the positive sign at zero. -/
def sheet (r : ℝ) (j : ZMod N) : ℂ := (-Family.phase (encode N r)) ^ (-j).val

/-- The point with counterclockwise label `j`, starting at `z`. -/
def vertex (c z : ℂ) (j : ZMod N) : ℂ := c + stdAddChar j * (z - c)

/-- The signed line in the first column of the moving affine frame. -/
def frame (c z : ℂ) (r : ℝ) (j : ZMod N) (a : ℂ) : SpinBundle :=
  (vertex c z j, ![sheet r j * a, 0])

theorem vertex_injective (hz : z ≠ c) :
    Function.Injective (vertex c z : ZMod N → ℂ) := by
  intro i j h
  exact injective_stdAddChar (mul_right_cancel₀ (sub_ne_zero.mpr hz) (add_left_cancel h))

theorem vertex_dist (c z : ℂ) (j : ZMod N) : dist (vertex c z j) c = dist z c := by
  simp [vertex, dist_eq_norm]

private theorem phase_sq (hr : 0 < r) :
    Family.phase (encode N r) ^ 2 = stdAddChar (-1 : ZMod N) := by
  rw [phase_encode N hr, ← exp_nat_mul, ← Int.cast_one (R := ZMod N), ← Int.cast_neg,
    stdAddChar_apply, toCircle_intCast]
  congr 1
  push_cast
  ring

theorem sheet_sq (hr : 0 < r) (j : ZMod N) : sheet r j ^ 2 = stdAddChar j := by
  rw [sheet, pow_right_comm, neg_sq, phase_sq hr, ThermalCover.phase_pow, natCast_zmod_val]
  simp

/-- The continuous half-angle multiplied by the edge sign closes precisely at odd order. -/
theorem closes_iff (N : ℕ) [NeZero N] (hr : 0 < r) :
    (-Family.phase (encode N r)) ^ N = 1 ↔ Odd N := by
  have hp : Family.phase (encode N r) ^ N = -1 := by
    rw [phase_encode N hr, ← exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (NeZero.ne _), exp_neg_pi_mul_I]
  rcases Nat.even_or_odd N with he | ho
  · rw [he.neg_pow, hp]
    norm_num [← Nat.not_even_iff_odd, he]
  · rw [ho.neg_pow, hp]
    simp [ho]

theorem sheet_step (ho : Odd N) (hr : 0 < r) (j : ZMod N) :
    sheet r (j - 1) = -Family.phase (encode N r) * sheet r j := by
  unfold sheet
  rw [← pow_succ']
  apply pow_eq_pow_of_modEq _ ((closes_iff N hr).mpr ho)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_one,
    natCast_zmod_val, natCast_zmod_val]
  ring

/-- Uniqueness once the initial frame is pinned. -/
theorem sheet_unique (ho : Odd N) (hr : 0 < r) (g : ZMod N → ℂ) (hg : g 0 = 1)
    (h : ∀ j, g (j - 1) = -Family.phase (encode N r) * g j) : g = sheet r := by
  have hn (n : ℕ) : g (-n) = sheet r (-(n : ZMod N)) := by
    induction n with
    | zero => simp [hg, sheet]
    | succ n ih =>
      rw [Nat.cast_succ, neg_add', h, ih, sheet_step ho hr]
  funext j
  simpa using hn (-j).val

/-- A pinned real sign frame with all negative edges exists precisely at odd order.
The square-root requirement ties the signs to the radial directions. -/
theorem exists_sheet_iff (N : ℕ) [NeZero N] (hr : 0 < r) :
    (∃ g : ZMod N → ℂ, g 0 = 1 ∧ (∀ j, g j ^ 2 = stdAddChar j) ∧
      ∀ j, g (j - 1) = -Family.phase (encode N r) * g j) ↔ Odd N := by
  constructor
  · rintro ⟨g, hg, _, hs⟩
    have hn (n : ℕ) : g (-(n : ZMod N)) = (-Family.phase (encode N r)) ^ n := by
      induction n with
      | zero => simp [hg]
      | succ n ih => rw [Nat.cast_succ, neg_add', hs, ih, pow_succ']
    apply (closes_iff N hr).mp
    rw [← hn, ZMod.natCast_self, neg_zero, hg]
  · intro ho
    exact ⟨sheet r, by simp [sheet], sheet_sq hr, sheet_step ho hr⟩

theorem step (ho : Odd N) (hr : 0 < r) (hz : z ∈ closedBall c r) (j : ZMod N) (a : ℂ) :
    spinBundlePerm c (encode N r) (frame c z r j a) = frame c z r (j - 1) (-a) := by
  have hv : vertex c z j ∈ closedBall c (‖encode N r‖ ^ 2) := by
    rwa [mem_closedBall, vertex_dist, norm_encode_sq N hr.le, ← mem_closedBall]
  rw [frame, frame, spinBundlePerm_apply, spinPerm_apply_of_mem hv, spinMatrix_of_mem hv]
  apply Prod.ext
  · simp only [vertex, phase_sq hr, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  · rw [sheet_step ho hr]
    funext i
    fin_cases i <;> simp [spinPhaseMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
    ring

/-- Signed transport in either direction, including the closed rim. -/
theorem transport (ho : Odd N) (hr : 0 < r) (hz : z ∈ closedBall c r)
    (n : ℤ) (j : ZMod N) (a : ℂ) :
    (spinBundlePerm c (encode N r) ^ n) (frame c z r j a) =
      frame c z r (j - (n : ZMod N)) ((-1 : ℂ) ^ n * a) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, _root_.zpow_add, zpow_one,
      Equiv.Perm.mul_apply, ih, step ho hr hz, Int.cast_add, Int.cast_one, add_comm (1 : ZMod N),
      ← sub_sub, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    simp
  | pred n ih =>
    apply (spinBundlePerm c (encode N r)).injective
    have e (g : Equiv.Perm SpinBundle) : g * g ^ (-(n : ℤ) - 1) = g ^ (-(n : ℤ)) := by
      conv_lhs => lhs; rw [← zpow_one g]
      rw [← _root_.zpow_add, add_sub_cancel]
    rw [← Equiv.Perm.mul_apply, e, ih, step ho hr hz, Int.cast_sub,
      Int.cast_one, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    congr 1 <;> ring

open Finset in
private theorem deviation_sum (ε : ℝ) (j : ZMod N) (t : ℂ) :
    SpinGerm.site ε t j - (N : ℂ)⁻¹ = (∑ k ∈ univ.erase (0 : ZMod N),
      stdAddChar (-(k * j)) * SpinGerm.mode ε t k) / N := by
  rw [sum_erase_eq_sub (mem_univ _), sub_div]
  simp [SpinGerm.site, dft_apply, SpinGerm.mode]

/-- At every starting time, a whole tick translates the centered profile and negates it. -/
theorem site_shift (ε : ℝ) (j : ZMod N) (t : ℂ) (n : ℤ) :
    SpinGerm.site ε (t + n) (j - (n : ZMod N)) - (N : ℂ)⁻¹ =
      (-1 : ℂ) ^ n * (SpinGerm.site ε t j - (N : ℂ)⁻¹) := by
  rw [deviation_sum, deviation_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (Finset.mem_erase.mp hk).1
  have hp : SpinGerm.phase N (t + n) = SpinGerm.phase N t * SpinGerm.phase N n := by
    rw [SpinGerm.phase, SpinGerm.phase, SpinGerm.phase, ← exp_add]
    congr 1
    ring
  rw [SpinGerm.mode_eq ε _ hk', SpinGerm.mode_eq ε _ hk', hp, mul_pow,
    SpinGerm.phase_int, ThermalCover.phase_pow, natCast_zmod_val,
    mul_add, exp_add, mul_comm ((π : ℂ) * I) (n : ℂ), exp_int_mul, exp_pi_mul_I]
  have he : stdAddChar (-(k * (j - (n : ZMod N)))) * stdAddChar (k * -(n : ZMod N)) =
      stdAddChar (-(k * j)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← he]
  ring

/-- Restore the scalar background after transporting every centered coefficient.
In particular, starting at time zero gives all signed integer samples. -/
theorem integer_sample (ho : Odd N) (hr : 0 < r) (hz : z ∈ closedBall c r)
    (n : ℤ) (j : ZMod N) (ε : ℝ) (t : ℂ) :
    (spinBundlePerm c (encode N r) ^ n)
        (frame c z r j (SpinGerm.site ε t j - (N : ℂ)⁻¹)) =
      frame c z r (j - (n : ZMod N))
        (SpinGerm.site ε (t + n) (j - (n : ZMod N)) - (N : ℂ)⁻¹) := by
  rw [transport ho hr hz, site_shift]

/-- The deviation alone is transported. -/
def profile (ε : ℝ) (j : ZMod N) (x : ℝ) : ℂ :=
  SpinGerm.site ε ((N : ℂ) * x) j - (N : ℂ)⁻¹

theorem profile_add (ho : Odd N) (ε : ℝ) (j : ZMod N) (x : ℝ) (m : ℤ) :
    profile ε j (x + m) = (-1 : ℂ) ^ m * profile ε j x := by
  have he := site_shift ε j (N * (x : ℂ)) (N * m)
  simpa only [profile, ofReal_add, ofReal_intCast, mul_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, sub_zero, _root_.zpow_mul,
    zpow_natCast, ho.neg_one_pow] using he

/-- No constant-sign convention on the section is needed. The actual first-line
matrix coefficient cancels exactly the wrapped part of the profile. -/
theorem return_profile (ho : Odd N) (ε : ℝ) (j : ZMod N) {x : ℝ}
    (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    liftedWord 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase x) k)
        (fiveChord.point (fiveChord.phase x)) 0 0 *
      profile ε j (Int.fract (x + k * alpha)) =
        profile ε j (x + k * (alpha - 1)) := by
  rw [five_lifted_path hx, Matrix.smul_apply, smul_eq_mul]
  change (fiveSign _ * 1) * _ = _
  rw [show x + k * (alpha - 1) = Int.fract (x + k * alpha) +
      ((⌊x + k * alpha⌋ - (k : ℤ) : ℤ) : ℝ) by
        rw [Int.fract, Int.cast_sub, Int.cast_natCast]; ring,
      profile_add ho, fiveSign, mul_one]
  rw [← neg_sub (k : ℤ) ⌊x + k * alpha⌋, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]

end

end TDCSG.Physics.SpinClock
