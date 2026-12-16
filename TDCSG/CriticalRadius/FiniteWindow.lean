/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FiniteWindowStrict
public import TDCSG.CriticalRadius.HalfWindow

/-!
# An algebraic endpoint for an enlarged half-turn window

A uniform orbit bound at one pair of radii implies a strict inequality
for a specified finite frame threshold. At a half turn this improves
the second chord, even with arbitrary right radius.
-/

@[expose] public section

open Set TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open scoped Real

namespace TDCSG.CriticalRadius.FiniteWindow

variable {m n k : ℕ} {h : ℝ}

/-- Below the limit one frame count bounds every smaller left radius and
every choice of the right radius. -/
theorem uniform_bound (hd : Orders m n) (hh : h < limit m n) :
    ∃ d : ℕ, ∀ s ≤ h, ∀ r x, (orbit m n s r x).encard ≤ d := by
  obtain ⟨k, hk⟩ := (lt_ciSup_iff (f := threshold m n)
    ⟨_, forall_mem_range.mpr (threshold_le_limit hd)⟩).mp hh
  exact ⟨m.lcm n + k, fun _ hs ↦ encard_orbit_le hd (hs.trans_lt hk)⟩

/-- A bound at the containing right radius forces a strictly higher threshold.
Only seeds in that disk need to be checked. -/
theorem lt_threshold_of_bound (hd : Orders m n) {B : ℕ}
    (hk : m.lcm n * B ≤ m.lcm n + k)
    (hb : ∀ x ∈ rightDisk (h + 2), (orbit m n h (h + 2) x).encard ≤ B) :
    h < threshold m n k := by
  by_contra! hh
  obtain ⟨x, hx⟩ := (isLeast_threshold hd k).1
  have hy : x ∈ seeds m n k h :=
    le_trans hx (encard_le_encard (frames_mono (Metric.closedBall_subset_closedBall hh)))
  have hm := seeds_subset hd.ne hy
  have hu := encard_frames_le hd.ne (Metric.closedBall x h) x
  rw [sites_eq_orbit hd.ne hm] at hu
  have he := le_trans hy (hu.trans (mul_le_mul_right (hb x hm) (m.lcm n : ℕ∞)))
  rw [← Nat.cast_mul, ENat.natCast_le_natCast] at he
  omega

/-- The containing radius gives a comparison even without a half turn. -/
theorem limit_bounds (hd : Orders m n) :
    firstRadius m n - 2 ≤ limit m n ∧ limit m n ≤ firstRadius m n := by
  refine ⟨?_, Works.limit_le hd hd.works⟩
  obtain ⟨x, hx⟩ := exists_infinite_orbit hd le_rfl
  have hi := infinite_GG_of_infinite_orbit (hx.mono
    (orbit_mono m n (show limit m n ≤ limit m n + 2 by linarith) le_rfl x))
  exact sub_le_iff_le_add.mpr ((infinite_group_iff hd.left hd.right).mp hi).2

theorem half_orders (hd : Admissible n n) : Orders 2 n := by
  refine ⟨le_rfl, le_trans (by decide : 2 ≤ 3) hd.right_le, ?_⟩
  simpa only [lcm_mem_iff, show 2 ∣ 4 by decide, show 2 ∣ 6 by decide, true_and, and_self]
    using hd.2.2

/-- A closed window endpoint certified by a search for `lcm * B + 1` frames,
where `B = n * (1 + 32 * n ^ 2)`. -/
noncomputable def endpoint (n : ℕ) : ℝ :=
  threshold 2 n (Nat.lcm 2 n * (n * (1 + 32 * n ^ 2) - 1))

theorem second_chord_lt_endpoint (hd : Admissible n n) :
    2 * Real.sin (2 * π / n) < endpoint n := by
  have hn : 5 ≤ n := by
    have he := hd.lcm
    rw [Nat.lcm_self] at he
    omega
  refine lt_threshold_of_bound (half_orders hd) (B := n * (1 + 32 * n ^ 2)) ?_
    (fun x _ ↦ HalfWindow.encard_orbit_le hn le_rfl _ x)
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem endpoint_lt_limit (hd : Admissible n n) : endpoint n < limit 2 n :=
  threshold_lt_limit (half_orders hd) _

theorem isAlgebraic_endpoint (hd : Admissible n n) : IsAlgebraic ℚ (endpoint n) :=
  isAlgebraic_threshold (half_orders hd) _

theorem finite_window (hd : Admissible n n) (hh : h ≤ endpoint n) (r : ℝ) :
    Finite (GG 2 n h r) := by
  obtain ⟨d, hb⟩ := uniform_bound (half_orders hd) (endpoint_lt_limit hd)
  exact finite_of_encard_orbit_le d (hb h hh r)

/-- The original orbit bound times the number of possible slopes suffices
throughout the open window. -/
theorem encard_orbit_le_of_lt_endpoint (hd : Admissible n n) (hh : h < endpoint n) (r : ℝ) (x : ℂ) :
    (orbit 2 n h r x).encard ≤ (Nat.lcm 2 n * (n * (1 + 32 * n ^ 2)) : ℕ) := by
  let B := n * (1 + 32 * n ^ 2)
  have hB : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by
    have hn : 0 < n := by have := hd.right_le; omega
    dsimp [B]
    positivity)
  have he : Nat.lcm 2 n + Nat.lcm 2 n * (B - 1) = Nat.lcm 2 n * B := by
    rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hB]
  rw [← he]
  exact encard_orbit_le (half_orders hd) hh r x

/-- Projection and the overlap lift bracket the optimal half-turn radius. -/
theorem half_bounds (hd : Admissible n n) :
    2 * firstRadius n n - 2 ≤ limit 2 n ∧
      limit 2 n ≤ 2 * √(firstRadius n n ^ 2 - 1) := by
  refine ⟨by rw [← (first_halfTurn hd).1]; exact (limit_bounds (half_orders hd)).1, ?_⟩
  have hF := one_lt_firstRadius hd
  have hs := Real.sq_sqrt (show 0 ≤ firstRadius n n ^ 2 - 1 by nlinarith)
  exact (group_iff (half_orders hd)).mp
    ⟨_, (halfTurn_groups n (s := firstRadius n n) (h := 2 * √(firstRadius n n ^ 2 - 1))
      (by positivity) (by nlinarith)).1.mpr (hasInfinite_closedUnion_iff.mp
        (hasInfinite_firstRadius hd))⟩

end TDCSG.CriticalRadius.FiniteWindow

end
