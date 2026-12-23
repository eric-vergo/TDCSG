/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent tests of mask sharpness, common twist words and mixed chord records -/

namespace CostChordReview

open TDCSG TDCSG.Walls.MaskThree TDCSG.Smoothing TDCSG.Smoothing.SharedCost
open TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Supercritical
open TDCSG.Physics.SpinMask TDCSG.Walls.MixedSpelling TDCSG.CriticalRadius.Sturmian.MixedChord

/-- The same finite signal defeats a proposed quadratic estimate and satisfies
the cubic estimate for the fixed mask on 0, 1, 3. -/
theorem quadratic_failure {K : ℝ} (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖2 * c z - 3 * c (z - 1) + c (z - 3)‖ ≤ ε) ∧
      0 < ε ∧ K * ε < ‖c 0‖ ^ 2 ∧ 3 * ‖c 0‖ ^ 3 ≤ 4802 * ε := by
  obtain ⟨c, ε, hf, hc, hm, he, hl⟩ := skipped_lower (p := 2) (by decide) hK
  have hu := dominant (a := 1) (b := 0) (d := 3) (u := -3) (v := 2) (w := 1)
    (by norm_num) (by norm_num) hc hm (by norm_num) (ε := ε) (fun z ↦ by
      rw [sub_zero, show -3 * c (z - 1) + 2 * c z + 1 * c (z - 3) =
        2 * c z - 3 * c (z - 1) + c (z - 3) by ring]
      exact he z) 0
  norm_num at hu
  refine ⟨c, ε, hf, hc, hm, he, ?_, hl, hu⟩
  have hε := (norm_nonneg _).trans (he 0)
  have hn : ‖c 0‖ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hl
    exact (mul_nonneg hK.le hε).not_gt hl
  linarith [pow_pos ((norm_nonneg _).lt_of_ne hn.symm) 3]

/-- A bound on Lean's totalized sum alone admits an infinite constant signal. -/
theorem unsummable_kernel :
    ∃ c : ℂ → ℂ, ¬ Summable c ∧ (∑' z, ‖c z‖) = 0 ∧ c 0 ≠ 0 ∧
      ∀ z, 2 * c z - 3 * c (z - 1) + c (z - 3) = 0 := by
  refine ⟨fun _ ↦ 1, ?_, ?_, one_ne_zero, fun _ ↦ by norm_num⟩
  · simp [summable_const_iff]
  · simp [tsum_const]

/-- Grouping identical letters never worsens the letterwise estimate, even with
empty runs or repeated adjacent labels. -/
theorem run_gain_le (a b : Profile) (l : List (Bool × ℕ)) :
    runGain a b l ≤ gain a b ^ (spell l).length := by
  induction l with
  | nil => simp [runGain, spell]
  | cons p l ih =>
    have hp := (if p.1 then b else a).shear_pos
    have hle : 1 + (if p.1 then b else a).shear ≤ gain a b := by
      unfold gain
      gcongr
      split
      · exact le_max_right _ _
      · exact le_max_left _ _
    have hs := one_add_mul_le_pow (by linarith : -2 ≤ (if p.1 then b else a).shear) p.2
    rw [show spell (p :: l) = List.replicate p.2 p.1 ++ spell l from rfl,
      List.length_append, List.length_replicate, pow_add]
    exact mul_le_mul (hs.trans (pow_le_pow_left₀ (by positivity) hle _)) ih
      (runs_distortion a b l).1.le (pow_nonneg (zero_le_one.trans (one_lt_gain a b).le) _)

/-- A shortest approximate exchange of the two centers exists. Even two runs
of arbitrary lengths fail at the strict tolerance one. -/
theorem exchange (a b : Profile) :
    let z : Bool → ℂ := fun i ↦ if i then 1 else 0
    ∃ l, Shortest a b z (z ∘ Bool.not) 1 l ∧ ∀ i j : ℕ, ∀ d : Bool,
      ¬ Hits a b z (z ∘ Bool.not) 1 (spell [(d, i), (!d, j)]) := by
  intro z
  have hz : Function.Injective z := Bool.injective_iff.mpr (by simp [z])
  obtain ⟨l, hl⟩ := exists_shortest a b hz (z ∘ Bool.not) zero_lt_one
  refine ⟨l, hl, fun i j d h ↦ ?_⟩
  have hr (u : Bool) (n : ℕ) (p : ℂ) :
      forwardWord a.turn b.turn (List.replicate n u) p =
        (twist (z u) (if u then b else a).turn)^[n] p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Function.iterate_succ_apply]
      cases u <;> exact ih _
  have hd := h d
  simp only [spell, List.flatMap_cons, List.flatMap_nil, List.append_nil, forwardWord_append,
    hr, iterate_twist, sub_self, mul_zero, add_zero, Function.comp_apply, dist_eq_norm,
    add_sub_cancel_left, norm_mul, norm_phase, one_mul] at hd
  cases d <;> simp [z] at hd

/-- The negative half turn at the left disk has the indicated global action. -/
theorem left_half (z : ℂ) : point 4 5 [(false, -2)] z = -2 - z := by
  have h : root 4 ^ (-2 : ℤ) = -1 := by
    rw [root, ← Complex.exp_int_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  simp only [point, rot, order, Bool.false_eq_true, ite_false, h, Physics.SpinMask.center,
    leftCenter]
  ring

/-- Moving a zero block across a negative block preserves the affine action
but changes the closed test at zero. -/
theorem zero_block :
    Active 4 5 1 [(false, -2), (true, 0)] 0 ∧ ¬ Active 4 5 1 [(true, 0), (false, -2)] 0 ∧
      point 4 5 [(false, -2), (true, 0)] = point 4 5 [(true, 0), (false, -2)] := by
  refine ⟨by simp [Active, point], ?_, ?_⟩
  · intro h
    have hd := h.2
    rw [left_half] at hd
    norm_num [dist_eq_norm, Physics.SpinMask.center, rightCenter,
      show (-2 : ℂ) - 1 = -3 by norm_num] at hd
  · funext z
    simp [point]

/-- At rational slope a singleton rotation menu follows a two-cycle on a rim.
It cannot supply a closed branch cover. -/
theorem rational_cycle :
    Record 4 5 1 {[(false, -2)]} (1 / 2) 0 0 (-4) ∧
      ¬ Covers 4 5 1 {[(false, -2)]} (1 / 2) 0 (-4) := by
  constructor
  · have he (k : ℕ) : site (-4) (1 / 2) 0 (2 * k) = 0 := by
      unfold site
      push_cast
      rw [show (0 : ℝ) + 2 * k * (1 / 2) = k by ring]
      simp
    have ho (k : ℕ) : site (-4) (1 / 2) 0 (2 * k + 1) = -2 := by
      unfold site
      push_cast
      rw [show (0 : ℝ) + (2 * k + 1) * (1 / 2) = 1 / 2 + k by ring, Int.fract_add_natCast,
        Int.fract_eq_self.mpr (by constructor <;> norm_num), Complex.real_smul]
      norm_num
    intro i
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [he, ho, left_half]
      simp [Active, point]
    · rw [ho, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, he, left_half]
      norm_num [Active, point, dist_eq_norm, Physics.SpinMask.center, leftCenter,
        show (-2 : ℂ) - -1 = -1 by norm_num]
  · intro hc
    obtain ⟨w, hw, ht, _⟩ := hc.1 0 (by constructor <;> norm_num)
    obtain rfl := Finset.mem_singleton.mp hw
    have he := ht 1
    rw [left_half, Complex.real_smul] at he
    norm_num at he

/-- The two translations require distinct words at the shared endpoint. -/
theorem distinct_seam {m n : ℕ} {W : Finset Word} {r a : ℝ} {c h : ℂ}
    (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0) (H : Covers m n r W a c h) :
    ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ Active m n r u (c + (1 - a) • h) ∧
      Active m n r v (c + (1 - a) • h) ∧ ∀ z, point m n u z - point m n v z = h := by
  obtain ⟨u, hu, eu, au⟩ := H.1 (1 - a) ⟨by linarith, le_rfl⟩
  obtain ⟨v, hv, ev, av⟩ := H.2 (1 - a) ⟨le_rfl, by linarith⟩
  have he (z : ℂ) : point m n u z - point m n v z = h := by
    rw [eu, ev, add_sub_add_left_eq_sub, ← sub_smul, sub_sub_cancel, one_smul]
  refine ⟨u, hu, v, hv, ?_, au, av, he⟩
  rintro rfl
  exact hh (by simpa using (he 0).symm)

/-- Under the transcendence hypothesis, each feasible menu has its own positive gap
above the first radius, uniform over the starting phase and base. -/
theorem menu_gap {m n : ℕ} {W : Finset Word} {r a x : ℝ} {c h : ℂ} (had : Admissible m n)
    (ht : ¬ IsAlgebraic ℚ (firstRadius m n)) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hh : h ≠ 0) (H : Record m n r W a x c h) :
    ∃ s, IsAlgebraic ℚ s ∧ firstRadius m n < s ∧ s ≤ r ∧
      (∃ b, ∀ y, Record m n s W a y b h) ∧
        ∀ t y z, Record m n t W a y z h → s ≤ t := by
  have hN : m.lcm n ≠ 0 := by have := had.lcm; omega
  obtain ⟨s, hs, b, hb, hmin⟩ := H.minimum hN ha hp ho hh
  have hle := (hasInfinite_iff_firstRadius_le had).mp (hasInfinite_closedUnion_iff.mpr
    (infinite_GG_of_infinite_orbit ((hb x).infinite_orbit hN ha hh)))
  exact ⟨s, hs, hle.lt_of_ne (fun he ↦ ht (he.symm ▸ hs)), hmin _ _ _ H, ⟨b, hb⟩, hmin⟩

#print axioms quadratic_failure
#print axioms unsummable_kernel
#print axioms run_gain_le
#print axioms exchange
#print axioms left_half
#print axioms zero_block
#print axioms rational_cycle
#print axioms distinct_seam
#print axioms menu_gap

end CostChordReview
