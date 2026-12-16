/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PricedEdge

/-!
# Collisions at a common arrival budget
-/

@[expose] public section

open Filter Metric TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Five.PricedEdge TDCSG.Five.EdgeTranscript
open scoped goldenRatio

namespace TDCSG.Scan.JointProbe

local notation "r₅" => (5 / 2 : ℝ)
local notation "R" => criticalRadius 5

private theorem small_shift {B : ℝ} (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∃ j : ℕ,
      φ ^ j ≤ A * n ∧ B * n * ‖chordScale j‖ < 1 := by
  let d := ‖2 * Cyc.embed pointE‖
  let M := B * d + 1
  have hd : 0 ≤ d := norm_nonneg _
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hp := Real.one_lt_goldenRatio
  refine ⟨M * φ, mul_pos (by linarith) (by linarith), fun n hn ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hM hn') hp
  refine ⟨j + 1, ?_, ?_⟩
  · rw [pow_succ, mul_right_comm M]
    gcongr
  have ht : φ ^ (j + 1) * (φ - 1) ^ (j + 1) = 1 := by
    rw [← mul_pow, show φ * (φ - 1) = 1 by nlinarith [Real.goldenRatio_sq], one_pow]
  rw [norm_chordScale]
  calc
    _ = B * d * n * (φ - 1) ^ (j + 1) := by unfold d; ring
    _ < φ ^ (j + 1) * (φ - 1) ^ (j + 1) := by
      exact mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_right
        (show B * d < M by unfold M; linarith) (by positivity)).trans hj')
        (pow_pos (by linarith) _)
    _ = _ := ht

private theorem lift_depth {L M : ℕ} {x : ℂ} (h : x ∈ depthImage r₅ L) (hle : L ≤ M) :
    x ∈ depthImage r₅ M := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, hw.trans hle, he⟩

private theorem bounded_shifts {x : ℂ} {ρ A : ℝ} (hp : ‖x‖ < ρ) (hr : ρ < r₅ - R)
    (hx : x ∈ orbit 5 5 r₅ r₅ 0) (_hA : 0 < A) :
    ∃ C : ℕ, ∀ n j : ℕ, 0 < n → φ ^ j ≤ A * n → ‖x + chordScale j‖ ≤ ρ →
      x + chordScale j ∈ orbit 5 5 r₅ r₅ 0 →
      x ∈ depthImage r₅ (C * n) ∧ x + chordScale j ∈ depthImage r₅ (C * n) := by
  obtain ⟨K, -, hk⟩ := shifted_zeroCost_scale_upper ((norm_nonneg _).trans_lt hp) hr hx
  obtain ⟨M, hM⟩ := exists_nat_gt (‖starInternal x‖ + longChord * (2 * A) + 2)
  refine ⟨max (zeroCost hx) (K * M), fun n j hn hj hfit ho ↦
    ⟨lift_depth (mem_depthImage_zeroCost hx) ((le_max_left ..).trans
      (Nat.le_mul_of_pos_right _ hn)), lift_depth (mem_depthImage_zeroCost ho) ?_⟩⟩
  refine (hk j ho hfit).trans (le_trans ?_ (Nat.mul_le_mul_right n (le_max_right ..)))
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := longChord_pos
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ ‖starInternal x‖ + longChord * (2 * φ ^ j) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hj hc.le
  have h₂ := mul_le_mul_of_nonneg_left hn' (norm_nonneg (starInternal x))
  have h₃ := mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg n)
  exact_mod_cast (show (⌈‖starInternal x‖ + longChord * (2 * φ ^ j)⌉₊ : ℝ) + 1 ≤
    (M : ℝ) * n by linarith)

/-- Every prescribed reading depth misses a pair of distinct arrivals within
a common quadratic budget, one of which is the seed itself. -/
theorem common_budget_collision :
    ∃ C : ℕ, ∀ N : ℕ, ∃ y ∈ depthImage r₅ (C * (N + 1) ^ 2),
      y ≠ 0 ∧ Same 5 r₅ N 0 y := by
  obtain ⟨ρ, hp, hr⟩ := exists_between (sub_pos.mpr criticalRadius_lt_five_halves)
  obtain ⟨A, hA, hs⟩ := small_shift (show 0 < max 550 (1 / ρ) by positivity)
  have hz : (0 : ℂ) ∈ Central r₅ :=
    ⟨mem_orbit_self .., mem_ball_self (hp.trans hr)⟩
  obtain ⟨C, hc⟩ := bounded_shifts (by simpa using hp : ‖(0 : ℂ)‖ < ρ) hr hz.1 hA
  refine ⟨C, fun N ↦ ?_⟩
  let n := (N + 1) ^ 2
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨j, hj, he⟩ := hs n hn
  have hb : 550 * (n : ℝ) * ‖chordScale j‖ < 1 :=
    lt_of_le_of_lt (by gcongr; exact le_max_left ..) he
  have hh : ‖chordScale j‖ < ρ := by
    rw [← div_lt_one hp, div_eq_inv_mul, ← one_div]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa only [mul_one] using (show 1 / ρ * 1 * ‖chordScale j‖ < 1 from
      lt_of_le_of_lt (by gcongr; exact le_max_right ..) he)
  have ho : chordScale j ∈ orbit 5 5 r₅ r₅ 0 := by
    apply (mem_orbit_zero_iff_cyclotomic (hh.trans hr)).mpr
    refine ⟨0, ((φ : ℂ) - 1) ^ j, pow_mem ?_ _, ?_⟩
    · rw [← zeta_add_zeta_pow_four]
      exact add_mem (Algebra.subset_adjoin (Set.mem_singleton _))
        (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
    simp [chordScale]
    ring
  refine ⟨chordScale j, ?_, chordScale_ne_zero j, ?_⟩
  · simpa only [zero_add] using (hc n j hn hj (by simpa using hh.le) (by simpa using ho)).2
  · apply same_of_depthImage (show (0 : ℂ) ∈ depthImage r₅ 0 from ⟨[], le_rfl, rfl⟩)
    simpa [n] using hb

/-- A true placed side and a false side have the same displacement and the
same active transport. Both endpoint pairs fit a common quadratic budget
while agreeing on every word up to the prescribed depth. The placement and
the word of transport are fixed before the depth is given. -/
theorem placed_control (m : ℕ) :
    ∃ (k C : ℕ) (a b : ℂ) (w : List Letter),
      (∃ x y, PenroseEdge m x y ∧ chordScale k * x = a ∧ chordScale k * y = b) ∧
      a ≠ b ∧ WordValid 5 r₅ w a a ∧ applyWord 5 r₅ w a = b ∧
      ∀ N : ℕ, ∃ h : ℂ, h ≠ 0 ∧
        Collision r₅ N ((chordScale k * ·) '' penroseSide m) a b h ∧
        WordValid 5 r₅ w (a + h) (a + h) ∧ applyWord 5 r₅ w (a + h) = b + h ∧
        ∀ x ∈ [a, b, a + h, b + h], x ∈ depthImage r₅ (C * (N + 1) ^ 2) := by
  obtain ⟨_, z, i, _, -, -, -, hp, he⟩ := exists_placed_edge m
  obtain ⟨k, ha, hb, w, -, -, hne, hv, hw, ht⟩ := he.exists
  let a := chordScale k * z
  let b := chordScale k * (z + dir i)
  let L := max (zeroCost ha.1) (zeroCost hb.1)
  have h₀ : max ‖a‖ ‖b‖ < r₅ - R :=
    max_lt (by simpa [a, mem_ball] using ha.2) (by simpa [b, mem_ball] using hb.2)
  obtain ⟨ρ, hpρ, hρ⟩ := exists_between h₀
  let δ := min (ρ - max ‖a‖ ‖b‖) (‖chordScale k‖ / 4)
  have hd : 0 < δ := lt_min (sub_pos.mpr hpρ)
    (div_pos (norm_pos_iff.mpr (chordScale_ne_zero k)) (by norm_num))
  obtain ⟨A, hA, hs⟩ := small_shift (show 0 < max 550 (1 / δ) by positivity)
  obtain ⟨Ca, hCa⟩ := bounded_shifts ((le_max_left ..).trans_lt hpρ) hρ ha.1 hA
  obtain ⟨Cb, hCb⟩ := bounded_shifts ((le_max_right ..).trans_lt hpρ) hρ hb.1 hA
  let M := L + w.length + 1
  refine ⟨k, max Ca Cb * M ^ 2, a, b, w, ⟨_, _, hp, rfl, rfl⟩, hne, hv, hw, fun N ↦ ?_⟩
  let n := (M + N) ^ 2
  have hM : 0 < M := Nat.succ_pos _
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨j, hj, he⟩ := hs n hn
  have hh : ‖chordScale j‖ < δ := by
    rw [← div_lt_one hd, div_eq_inv_mul, ← one_div]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa only [mul_one] using (show 1 / δ * 1 * ‖chordScale j‖ < 1 from
      lt_of_le_of_lt (by gcongr; exact le_max_right ..) he)
  have hsmall := hh.trans_le (min_le_left ..)
  have hbits : 550 * ((L : ℝ) + (max N w.length : ℕ) + 1) ^ 2 * ‖chordScale j‖ < 1 := by
    apply lt_of_le_of_lt _ he
    unfold n M
    push_cast
    gcongr ?_ * ?_ ^ 2 * _
    · exact le_max_left ..
    · rcases le_total (N : ℝ) w.length with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
  obtain ⟨hc, hv', hw'⟩ := ht j N (by change _ < r₅ - R - max ‖a‖ ‖b‖; linarith)
    (hh.trans_le (min_le_right ..)) hbits
  have hfit {x : ℂ} (hx : ‖x‖ ≤ max ‖a‖ ‖b‖) : ‖x + chordScale j‖ ≤ ρ :=
    (norm_add_le ..).trans (by linarith)
  obtain ⟨ha₁, ha₂⟩ := hCa n j hn hj (hfit (le_max_left ..)) hc.1.1.1
  obtain ⟨hb₁, hb₂⟩ := hCb n j hn hj (hfit (le_max_right ..)) hc.2.1.1.1
  have hbudget {K : ℕ} (hK : K ≤ max Ca Cb) :
      K * n ≤ max Ca Cb * M ^ 2 * (N + 1) ^ 2 := by
    rw [Nat.mul_assoc, ← mul_pow]
    unfold n
    gcongr
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_left N hM
    omega
  refine ⟨_, chordScale_ne_zero j, ⟨hc.1, hc.2.1,
    fun q hq ↦ hc.2.2.1 q (hq.trans (le_max_left ..)),
    fun q hq ↦ hc.2.2.2 q (hq.trans (le_max_left ..))⟩, hv', hw', ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨lift_depth ha₁ (hbudget (le_max_left ..)), lift_depth hb₁ (hbudget (le_max_right ..)),
    lift_depth ha₂ (hbudget (le_max_left ..)), lift_depth hb₂ (hbudget (le_max_right ..))⟩

end TDCSG.Scan.JointProbe

end
