/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing.SharedCost
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Costs for a tuned pair, a target grid and two limiting tests

Run `lake env lean scripts/smoothing/SharedCost.lean`.
-/

open scoped Real
open TDCSG.Smoothing
open TDCSG.Smoothing.SharedCost

namespace SharedCostChecks

noncomputable section

def left : Profile := ⟨1, 2, 1, 1, by norm_num, by decide, by norm_num⟩
def right : Profile := ⟨-1, 3, 1, -1, by norm_num, by decide, by norm_num⟩

def tol (m : ℕ) : ℝ := 1 / (2 * m + 1 : ℝ)
def radius (m : ℕ) : ℝ := Real.sqrt (1 + Real.log (1 + 2 * tol m))
def seed (m : ℕ) (i : Bool) : ℂ := if i then radius m else 1
def goal (i : Bool) : ℂ := if i then -1 else 1
def steer (m : ℕ) := List.replicate (4 * (m + 1)) false

theorem seed_bounds (m : ℕ) : 1 < radius m ∧ radius m - 1 < tol m ∧ radius m < 2 := by
  have ht : 0 < tol m := by unfold tol; positivity
  have hu : tol m ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hl := Real.log_pos (show 1 < 1 + 2 * tol m by linarith)
  have hv : radius m < 1 + tol m := by
    apply (Real.sqrt_lt' (by positivity : 0 < 1 + tol m)).mpr
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * tol m by positivity),
      pow_pos ht 2]
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith), by linarith, by linarith⟩

private theorem seed_dist (m : ℕ) :
    dist (radius m : ℂ) 1 = radius m - 1 := by
  rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (seed_bounds m).1)]

private theorem left_run (j : ℕ) (z : ℂ) :
    forwardWord left.turn right.turn (List.replicate j false) z =
      phase (j * left.turn ‖z‖) * z := by
  have h : forwardWord left.turn right.turn (List.replicate j false) z =
      (twist 0 left.turn)^[j] z := by
    induction j generalizing z with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, forwardWord, ih, Function.iterate_succ_apply]
  rw [h, iterate_twist]
  simp

/-- The inner seed completes an integer number of turns while the outer seed lags
by exactly half a turn. Both targets are fixed as the separation tends to zero. -/
theorem steer_hits (m : ℕ) : Hits left right (seed m) goal (tol m) (steer m) := by
  have ht : 0 < tol m := by unfold tol; positivity
  have hi (n : ℕ) : phase n = 1 := phase_eq_one_iff.mpr ⟨n, by simp⟩
  have hhalf : phase (1 / 2) = -1 := by
    rw [phase, Circle.coe_exp, show 2 * π * (1 / 2) = π by ring, Complex.exp_pi_mul_I]
  intro i
  cases i
  · have he : (↑(4 * (m + 1) : ℕ) : ℝ) * left.turn 1 = ↑(m + 1 : ℕ) := by
      norm_num [Profile.turn, left, logisticTurns]
      ring
    simp only [seed, goal, Bool.false_eq_true, ite_false, steer, left_run, norm_one, he, hi,
      mul_one, dist_self]
    exact ht
  · have hp := Real.log_pos (show 1 < 1 + 2 * tol m by linarith)
    have hr : radius m ^ 2 = 1 + Real.log (1 + 2 * tol m) :=
      Real.sq_sqrt (by positivity)
    have he : (↑(4 * (m + 1) : ℕ) : ℝ) * left.turn (radius m) = (m : ℝ) + 1 / 2 := by
      simp [Profile.turn, left, logisticTurns, hr, Real.exp_log (show 0 < 1 + 2 * tol m by
        positivity)]
      unfold tol
      field_simp
      ring
    have hr' : 0 < radius m := zero_lt_one.trans (seed_bounds m).1
    simp only [seed, goal, ite_true, steer, left_run, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr', he, phase_add, hi, hhalf, one_mul, neg_one_mul, dist_neg_neg, seed_dist]
    exact (seed_bounds m).2.1

private theorem goal_dist : dist (goal true) (goal false) = 2 := by
  norm_num [goal, dist_eq_norm, show (-1 : ℂ) - 1 = -2 by norm_num]

private theorem cost {m : ℕ} {u : List Bool} {K : ℝ}
    (h : Hits left right (seed m) goal (tol m) u)
    (hK : Distortion (forwardWord left.turn right.turn u) K) : 4 * (m : ℝ) < K := by
  have he := (h.pair_of_distortion hK true false).1
  rw [goal_dist, show dist (seed m true) (seed m false) = radius m - 1 from seed_dist m] at he
  have hh : 2 < (K + 2) * tol m := by
    linarith [mul_lt_mul_of_pos_left (seed_bounds m).2.1 hK.1]
  unfold tol at hh
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)] at hh
  linarith

/-- Any pure left run for this family needs linearly many letters. -/
theorem left_cost {m j : ℕ}
    (h : Hits left right (seed m) goal (tol m) (List.replicate j false)) : m ≤ j := by
  have hk := runs_distortion left right [(false, j)]
  simp only [spell, List.flatMap_cons, List.flatMap_nil, List.append_nil, runGain,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Bool.false_eq_true,
    ite_false] at hk
  have hh := cost h hk
  have he : left.shear = π := by norm_num [Profile.shear, left]
  rw [he] at hh
  by_contra! hj
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast (show j + 1 ≤ m from hj)
  have := mul_le_mul_of_nonneg_left Real.pi_le_four (Nat.cast_nonneg (α := ℝ) j)
  linarith

/-- Arbitrary words admit a logarithmic lower bound, and an explicit left run
gives a linear upper bound. -/
theorem shortest_bounds (m d : ℕ) (hd : 5 ^ d ≤ 4 * m) :
    ∃ u, Shortest left right (seed m) goal (tol m) u ∧
      d < u.length ∧ u.length ≤ 4 * (m + 1) := by
  have hz : Function.Injective (seed m) := by
    apply Bool.injective_iff.mpr
    intro he
    have he' := congrArg Complex.re he
    simp [seed] at he'
    linarith [(seed_bounds m).1]
  obtain ⟨u, hu⟩ := exists_shortest left right hz goal
    (by unfold tol; positivity : 0 < tol m)
  refine ⟨u, hu, ?_, by simpa [steer] using hu.2 _ (steer_hits m)⟩
  have hg : gain left right ≤ 5 := by
    unfold gain
    have hl : left.shear = π := by norm_num [Profile.shear, left]
    have hr : right.shear = 2 * π / 3 := by norm_num [Profile.shear, right]; ring
    rw [hl, hr]
    exact add_le_of_le_sub_left (max_le (by linarith [Real.pi_le_four])
      (by linarith [Real.pi_le_four]))
  have he := cost hu.1 (word_distortion left right u)
  by_contra! hle
  have hp : 1 < gain left right := one_lt_gain left right
  exact he.not_ge ((pow_le_pow_right₀ hp.le hle).trans
    ((pow_le_pow_left₀ (zero_le_one.trans hp.le) hg d).trans (by exact_mod_cast hd)))

/-- The empty word already matches every input to itself. -/
theorem empty_optimal {ι : Type*} (z : ι → ℂ) {ε : ℝ} (hε : 0 < ε) :
    Shortest left right z z ε [] := by
  refine ⟨fun i ↦ ?_, fun _ _ ↦ Nat.zero_le _⟩
  simpa [forwardWord] using hε

/-- Identical seeds cannot be sent to the two opposite points at unit tolerance. -/
theorem repeated_impossible (l : List Bool) : ¬Hits left right (fun _ ↦ 1) goal 1 l := by
  intro h
  have hh := (h.pair true false).1
  norm_num [goal_dist] at hh

/-- Three fixed inputs, including both centers, and a grid of 256 destinations. -/
theorem grid_three :
    ∃ (x : Fin 3 → Fin 16 × Fin 16) (u : List Bool),
      Shortest left right (fun i ↦ (i.val : ℂ)) (grid 16 ∘ x) (1 / 32) u ∧
        24 ≤ u.length := by
  have hz : Function.Injective (fun i : Fin 3 ↦ (i.val : ℂ)) :=
    Nat.cast_injective.comp Fin.val_injective
  simpa using exists_long_grid left right hz 4 (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num)

/-- Even on the closed unit segment, no bound uniform in the distinct inputs
works at tolerance one half for the fixed target pair `(0, 2)`. -/
theorem unit_segment (a b : Profile) (N : ℕ) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ l, Shortest a b (fun i : Bool ↦ if i then δ else 0)
      (fun i ↦ if i then 2 else 0) (1 / 2) l ∧ N < l.length := by
  let δ := 1 / gain a b ^ N
  have hg := one_lt_gain a b
  have hp : 0 < gain a b ^ N := pow_pos (zero_lt_one.trans hg) _
  have hd : 0 < δ := one_div_pos.mpr hp
  let z : Bool → ℂ := fun i ↦ if i then δ else 0
  let y : Bool → ℂ := fun i ↦ if i then 2 else 0
  have hz : Function.Injective z := by
    apply Bool.injective_iff.mpr
    intro he
    have he' := congrArg Complex.re he
    exact hd.ne (by simpa [z] using he')
  obtain ⟨l, hl⟩ := exists_shortest a b hz y (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨δ, ⟨hd, (div_le_one hp).mpr (one_le_pow₀ hg.le)⟩, l, hl, ?_⟩
  have h := (hl.1.pair true false).1
  have he : dist (z true) (z false) = δ := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  rw [he, show dist (y true) (y false) = 2 by norm_num [y]] at h
  by_contra! hle
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg.le hle) hd.le
  rw [show gain a b ^ N * δ = 1 from mul_div_cancel₀ _ hp.ne'] at hu
  linarith

/-- For the fixed seeds `(1, -1)`, bringing both points close to zero requires
arbitrarily long words as the tolerance shrinks. -/
theorem collapse (a b : Profile) (N : ℕ) :
    ∃ l, Shortest a b goal (fun _ ↦ 0) (1 / gain a b ^ N) l ∧ N < l.length := by
  have hg := one_lt_gain a b
  have hp : 0 < gain a b ^ N := pow_pos (zero_lt_one.trans hg) _
  have hz : Function.Injective goal := by
    apply Bool.injective_iff.mpr
    norm_num [goal]
  obtain ⟨l, hl⟩ := exists_shortest a b hz (fun _ ↦ 0) (one_div_pos.mpr hp)
  refine ⟨l, hl, ?_⟩
  have h := (hl.1.pair true false).2
  rw [goal_dist, dist_self, zero_add] at h
  by_contra! hle
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg.le hle) (one_div_pos.mpr hp).le
  rw [mul_div_cancel₀ _ hp.ne'] at hu
  linarith

end

end SharedCostChecks
