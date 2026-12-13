/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MandatoryDetours
import TDCSG.Family.Separation

/-!
# Displacement itineraries determine critical offsets

A long block of any critical switch ray determines its phase to uniform precision. Indeed,
two well separated phases that keep the block active would put the midpoint in every disk
of the block at a uniformly subcritical radius. The displacements alone therefore recover
the starting offset, even if the comparison block carries no physical labels.
-/

@[expose] public section

open Metric
open scoped Real

namespace TDCSG.CriticalRadius

/-- All phases keeping a long enough block active are uniformly close to the critical
phase. The block length depends only on the order and the prescribed precision. -/
theorem exists_block_length_dist_phase_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ {p : ℂ} {a c : ℕ → ℂ}, IsSwitchRay n (criticalRadius n) p a c →
      ∀ (i : ℕ) (q : ℂ), (∀ k ≤ L, dist q (a (i + k)) ≤ criticalRadius n) → dist p q < ε := by
  let R := criticalRadius n
  by_cases hr : 0 < R
  · let s := √(R ^ 2 - ε ^ 2 / 4)
    have hs : s < criticalRadius n :=
      (Real.sqrt_lt' hr).mpr (sub_lt_self _ (by positivity))
    obtain ⟨L, hL⟩ := exists_uniform_bounded_gap_dist_gt hs
    refine ⟨L, fun {p a c} h i q hq ↦ ?_⟩
    by_contra! hpq
    let m := (p + q) / 2
    have hm : IsSwitchRay n (dist m p + R) m a c :=
      ⟨h.injective, h.center, fun j ↦ (dist_triangle _ p _).trans
        (add_le_add_right (h.active j) _), h.step⟩
    obtain ⟨k, hk, hgt⟩ := hL hm i
    have hmid : dist m (a (i + k)) ≤ √(R ^ 2 - dist p q ^ 2 / 4) :=
      Family.midpoint_mem_smaller_closedBall (h.active _) (hq k hk)
    exact hgt.not_ge (hmid.trans (Real.sqrt_le_sqrt (sub_le_sub_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hε.le hpq 2) (by norm_num)) _)))
  · refine ⟨0, fun {p a c} h i q hq ↦ ?_⟩
    have hp := h.active (i + 0)
    have hq' := hq 0 le_rfl
    exact (dist_triangle p (a (i + 0)) q).trans_lt (by
      rw [dist_comm _ q]
      change ¬ 0 < criticalRadius n at hr
      linarith)

/-- Any two sufficiently long active blocks with the same successive displacements have
close starting offsets. Only the first block needs to belong to an injective switch ray. -/
theorem exists_block_length_dist_offset_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ {p q : ℂ} {a c b : ℕ → ℂ}, IsSwitchRay n (criticalRadius n) p a c →
      ∀ i j : ℕ, (∀ k ≤ L, dist q (b (j + k)) ≤ criticalRadius n) →
        (∀ k < L, a (i + k + 1) - a (i + k) = b (j + k + 1) - b (j + k)) →
        dist (p - a i) (q - b j) < ε := by
  obtain ⟨L, hL⟩ := exists_block_length_dist_phase_lt n hε
  refine ⟨L, fun {p q a c b} h i j hq hstep ↦ ?_⟩
  let q' := q - b j + a i
  have he (k : ℕ) (hk : k ≤ L) : q' - a (i + k) = q - b (j + k) := by
    induction k with
    | zero => exact add_sub_cancel_right _ _
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      linear_combination ih (Nat.le_of_succ_le hk) - hstep k hk
  have hh : dist p q' < ε := hL h i q' fun k hk ↦ by
    rw [dist_eq_norm, he k hk, ← dist_eq_norm]
    exact hq k hk
  rwa [← dist_sub_right p q' (a i), show q' - a i = q - b j from add_sub_cancel_right _ _] at hh

/-- The entire one-sided sequence of displacements determines every critical offset. -/
theorem IsSwitchRay.offset_eq_of_displacements_eq {n : ℕ} {p q : ℂ} {a c b : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (hq : ∀ i, dist q (b i) ≤ criticalRadius n)
    (hstep : ∀ i, a (i + 1) - a i = b (i + 1) - b i) (i : ℕ) : p - a i = q - b i := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨_, hL⟩ := exists_block_length_dist_offset_lt n hε
  exact (hL h i i (fun k _ ↦ hq _) (fun k _ ↦ hstep _)).le

end TDCSG.CriticalRadius
