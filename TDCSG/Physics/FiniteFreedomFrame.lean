/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinWrapLaw
public import TDCSG.CriticalRadius.ProjectionHeightBasic
import Mathlib.GroupTheory.Perm.Support

/-!
# Signed blocks at one seed

Record the actual lift on the entire fibre. Even an arbitrarily high signed power
costs at most two units of cyclotomic size in the translation part.
-/

@[expose] public noncomputable section

open Equiv Metric TDCSG.Family TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling
open TDCSG.CriticalRadius

namespace TDCSG.Physics.SpinWrap

variable {m n : ℕ} {r : ℝ} {x : ℂ}

private theorem phase_pow (hP : m.lcm n ≠ 0) (a : Bool) (k : ℤ) :
    (halfPhase (order m n a) ^ k) ^ 2 = root (order m n a) ^ k ∧
    (root (order m n a) ^ k) ^ (m.lcm n) = 1 := by
  have hd : order m n a ∣ m.lcm n := by
    cases a
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
  have he : root (order m n a) ^ (m.lcm n) = 1 :=
    ((isPrimitiveRoot_factor (ne_zero_of_dvd_ne_zero hP hd)).pow_eq_one_iff_dvd _).mpr hd
  constructor
  · rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, halfPhase_sq]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, he, one_zpow]

private theorem idle_power (hr : 0 < r) {a : Bool} (hx : r < dist x (center a))
    (k : ℤ) (v : SpinFiber) : (gate m n r a ^ k).2 (frame x v) = frame x v := by
  have hnot : x ∉ closedBall (center a) r := mem_closedBall.not.mpr hx.not_ge
  rw [gate_zpow_snd]
  apply Perm.zpow_apply_eq_self_of_apply_eq_self
  simp only [gate, frame, spinLiftGenerator, spinBundlePerm_apply, spinPerm_encode _ _ hr.le]
  rw [diskPerm_apply, diskRotation_of_notMem hnot,
    spinMatrix_of_notMem (by rwa [norm_encode_sq _ hr.le]), Matrix.one_mulVec]

/-- One phase describes every input spinor. Its square is the local affine slope.
The bound on the translation holds at every embedding, without a height assumption
on the seed. A point outside the physical bound remains fixed. -/
theorem block_frame (hP : m.lcm n ≠ 0) (hr : 0 < r) (x : ℂ) (w : Word) :
    let y := (eval m n r w).1 x
    ∃ p : ℂ, (p ^ 2) ^ (m.lcm n) = 1 ∧
      CyclotomicSize (m.lcm n) (2 * w.length) (y - p ^ 2 * x) ∧
      (∀ v, (eval m n r w).2 (frame x v) = frame y (scale p v)) ∧
      (if ‖x‖ ≤ r + 1 then ‖y‖ ≤ r + 1 else y = x) := by
  induction w with
  | nil =>
    refine ⟨1, by simp, ?_, by simp, ?_⟩
    · simpa using CyclotomicSize.zero (m.lcm n)
    · split <;> simp_all
  | cons b w ih =>
    obtain ⟨a, k⟩ := b
    obtain ⟨p, hp, hb, hf, hy⟩ := ih
    let y := (eval m n r w).1 x
    let z := (eval m n r ((a, k) :: w)).1 x
    change CyclotomicSize _ _ (y - p ^ 2 * x) at hb
    have base (u : ℂ) (v : SpinFiber)
        (h : (gate m n r a ^ k).2 (frame y (scale p 0)) = frame u v) : z = u := by
      have he := congrArg Prod.fst (show (eval m n r ((a, k) :: w)).2 (frame x 0) =
          frame u v by rw [eval, Prod.snd_mul, Perm.mul_apply, hf]; exact h)
      rw [eval_fst] at he
      exact he
    by_cases ha : dist y (center a) ≤ r
    · obtain ⟨hs, hq⟩ := phase_pow hP a k
      have hz : z = rot m n a k y := base _ _ (power hr ha k _)
      dsimp only [z] at hz
      refine ⟨halfPhase (order m n a) ^ k * p, ?_, ?_, ?_, ?_⟩
      · rw [mul_pow, hs, mul_pow, hq, hp, mul_one]
      · have hc : CyclotomicSize (m.lcm n) 1 (center a) := by
          cases a
          · exact (CyclotomicSize.one _).neg
          · exact .one _
        have ht := hc.add ((CyclotomicSize.of_pow_eq_one hP hq).mul (hb.sub hc))
        rw [mul_pow, hs, hz, rot, List.length_cons, Nat.cast_add, Nat.cast_one]
        convert ht.mono (show 1 + 1 * (2 * (w.length : ℝ) + 1) ≤ 2 * (w.length + 1 : ℝ)
          by linarith) using 1
        ring
      · intro v
        rw [hz, eval, Prod.snd_mul, Perm.mul_apply, hf, power hr ha, scale_mul]
      · have hy' : ‖y‖ ≤ r + 1 := by
          simpa using (norm_sub_le (y - center a) (-center a)).trans
            (add_le_add (dist_eq_norm y _ ▸ ha) (by simp : ‖-center a‖ ≤ 1))
        have hx : ‖x‖ ≤ r + 1 := by
          by_contra h
          rw [ite_eq_right h] at hy
          exact h (hy ▸ hy')
        rw [ite_eq_left hx, hz]
        simpa [rot_dist] using (dist_triangle (rot m n a k y) (center a) 0).trans
          (add_le_add (by rwa [rot_dist]) (by simp : dist (center a) 0 ≤ 1))
    · have hz : z = y := base _ _ (idle_power hr (lt_of_not_ge ha) k _)
      dsimp only [z] at hz
      refine ⟨p, hp, ?_, ?_, ?_⟩
      · rw [hz, List.length_cons, Nat.cast_add, Nat.cast_one]
        exact hb.mono (by linarith)
      · intro v
        rw [hz, eval, Prod.snd_mul, Perm.mul_apply, hf, idle_power hr (lt_of_not_ge ha)]
      · rw [hz]
        exact hy

end TDCSG.Physics.SpinWrap
