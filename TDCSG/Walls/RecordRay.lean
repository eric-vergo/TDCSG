/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.Record

/-!
# A straight exterior ray with a common source

The repeated positive block `a b^(n-1)` translates the left test along one ray.
One source point activates every finite prefix, while the visible cut centres
are unbounded. At order five the repeated block is a fivefold edge walk.
-/

@[expose] public section

open Metric Set TDCSG.Family

namespace TDCSG.Exterior

noncomputable section

/-- The positive block which acts globally as two opposite turns about distinct centres. -/
def rayBlock (n : ℕ) : List Letter := Letter.a :: List.replicate (n - 1) Letter.b

/-- Finite prefixes of the positive periodic word. -/
def rayWord (n k : ℕ) : List Letter := (List.replicate k (rayBlock n)).flatten

/-- Displacement of successive left tests in source coordinates. -/
def rayDelta (n : ℕ) : ℂ := 2 * (zeta n - 1)

theorem rayWord_succ (n k : ℕ) : rayWord n (k + 1) = rayWord n k ++ rayBlock n := by
  simp [rayWord, List.replicate_succ', List.flatten_append]

private theorem forward_power (n k : ℕ) :
    (Letter.factor n .b) ^ k = (zeta n)⁻¹ ^ k := by
  rw [show Letter.factor n .b = (zeta n)⁻¹ by simp [zeta, Letter.factor, Complex.exp_neg]]

private theorem zeta_ne_zero (n : ℕ) : zeta n ≠ 0 := Complex.exp_ne_zero _

private theorem forward_complement {n : ℕ} (hn : 0 < n) :
    (Letter.factor n .b) ^ (n - 1) = zeta n := by
  apply mul_right_cancel₀ (pow_ne_zero (n - 1) (zeta_ne_zero n))
  rw [forward_power, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero n)),
    ← pow_succ', Nat.sub_add_cancel hn, zeta_pow hn]

private theorem global_replicate (n k : ℕ) (l : Letter) (x : ℂ) :
    globalWord n (List.replicate k l) x = l.center + l.factor n ^ k * (x - l.center) := by
  induction k generalizing x with
  | zero => simp [globalWord]
  | succ k ih => rw [List.replicate_succ, globalWord, ih, Letter.glob, pow_succ]; ring

theorem global_rayBlock {n : ℕ} (hn : 0 < n) (x : ℂ) :
    globalWord n (rayBlock n) x = x - rayDelta n := by
  rw [rayBlock, globalWord, global_replicate, forward_complement hn, Letter.glob,
    Letter.center, Letter.center, leftCenter, rightCenter, rayDelta]
  have h : zeta n * Letter.factor n .a = 1 := by
    simp [zeta, Letter.factor, ← Complex.exp_add]
  linear_combination (x + 1) * h

theorem global_rayWord {n : ℕ} (hn : 0 < n) (k : ℕ) (x : ℂ) :
    globalWord n (rayWord n k) x = x - (k : ℂ) * rayDelta n := by
  induction k with
  | zero => simp [rayWord, globalWord]
  | succ k ih => rw [rayWord_succ, globalWord_append, global_rayBlock hn, ih, Nat.cast_succ]; ring

theorem pull_append_ray {n : ℕ} (hn : 0 < n) (p : List Letter) (k : ℕ) (l : Letter) :
    pull n (p ++ rayWord n k) l =
      globalWord n (p.reverse.map inverseLetter) (l.center + (k : ℂ) * rayDelta n) := by
  rw [pull, List.reverse_append, List.map_append, globalWord_append]
  congr 1
  have h := globalWord_reverse_inverse n (rayWord n k) (l.center + (k : ℂ) * rayDelta n)
  rw [global_rayWord hn, add_sub_cancel_right] at h
  exact h

theorem rayDelta_ne_zero {n : ℕ} (hn : 1 < n) : rayDelta n ≠ 0 :=
  mul_ne_zero (by norm_num) (sub_ne_zero.mpr (factor_ne_one hn .aInv))

theorem ray_unbounded {n : ℕ} (hn : 1 < n) (p : List Letter) :
    ∀ B : ℝ, ∃ k, B < ‖pull n (p ++ rayWord n k) .a‖ := by
  intro B
  let f := globalWord n (p.reverse.map inverseLetter)
  let c := Letter.center .a
  have hf := isometry_global n (p.reverse.map inverseLetter)
  have hd : 0 < ‖rayDelta n‖ := norm_pos_iff.mpr (rayDelta_ne_zero hn)
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + ‖f c‖) / ‖rayDelta n‖)
  refine ⟨k, ?_⟩
  rw [pull_append_ray (by omega)]
  have hdist : dist (f (c + (k : ℂ) * rayDelta n)) (f c) = (k : ℝ) * ‖rayDelta n‖ := by
    rw [hf.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  have ht := norm_sub_norm_le (f (c + (k : ℂ) * rayDelta n) - f c) (-f c)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, ← dist_eq_norm, hdist] at ht
  have hlt := (div_lt_iff₀ hd).mp hk
  change B < ‖f (c + (k : ℂ) * rayDelta n)‖
  linarith

/-- Test immediately preceding the right run, in the coordinates of the source. -/
theorem pull_ray_right (n k : ℕ) (hn : 0 < n) :
    pull n (rayWord n k ++ [Letter.a]) .b =
      (Letter.center .a + 2 * zeta n) + (k : ℂ) * rayDelta n := by
  rw [show [Letter.a] = List.replicate 1 Letter.a by rfl, pull_block]
  have hinv (y : ℂ) : globalWord n ((rayWord n k).reverse.map inverseLetter) y =
      y + (k : ℂ) * rayDelta n := by
    have h := globalWord_reverse_inverse n (rayWord n k) (y + (k : ℂ) * rayDelta n)
    rw [global_rayWord hn, add_sub_cancel_right] at h
    exact h
  rw [hinv, pow_one]
  change _ = _
  rw [show (inverseLetter .a).factor n = zeta n from rfl,
    Letter.center, Letter.center, leftCenter, rightCenter]
  ring

/-- The two families of parallel test centres in the repeated positive block. -/
theorem walls_rayWord {n : ℕ} (hn : 1 < n) (k : ℕ) :
    walls n (rayWord n k) =
      {c | ∃ j < k, c = Letter.center .a + (j : ℂ) * rayDelta n ∨
        c = Letter.center .a + 2 * zeta n + (j : ℂ) * rayDelta n} := by
  ext c
  induction k with
  | zero => simp [rayWord]
  | succ k ih =>
    have hl : pull n (rayWord n k) .a = Letter.center .a + (k : ℂ) * rayDelta n := by
      simpa only [List.nil_append, List.reverse_nil, List.map_nil, globalWord] using
        pull_append_ray (n := n) (by omega) [] k Letter.a
    rw [rayWord_succ, rayBlock, ← List.singleton_append, ← List.append_assoc,
      walls_block n _ _ (by omega), walls_snoc, hl, pull_ray_right _ _ (by omega)]
    simp only [mem_insert_iff, ih, mem_ofPred_eq, Nat.lt_succ_iff, le_iff_lt_or_eq,
      or_and_right, exists_or, exists_eq_left]
    aesop

/-- One source lies strictly outside every test disk in every finite block prefix. -/
theorem active_rayWord {n : ℕ} (hn : 1 < n) (r : ℝ) :
    ∃ x : ℂ, ∀ k, Active n r (rayWord n k) x := by
  let d := rayDelta n
  let a := Letter.center .a
  let b := a + 2 * zeta n
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (rayDelta_ne_zero hn)
  obtain ⟨K, hK⟩ := exists_nat_gt ((r + max ‖a‖ ‖b‖) / ‖d‖)
  have hK' := (div_lt_iff₀ hd).mp hK
  refine ⟨-((K : ℂ) * d), fun k ↦ active_iff.mpr fun c hc ↦ ?_⟩
  have hfar (y : ℂ) (hy : ‖y‖ ≤ max ‖a‖ ‖b‖) (j : ℕ) :
      r < dist (-((K : ℂ) * d)) (y + (j : ℂ) * d) := by
    rw [dist_eq_norm, show -((K : ℂ) * d) - (y + (j : ℂ) * d) =
      -(((K + j : ℕ) : ℂ) * d) - y by push_cast; ring]
    have ht := norm_sub_norm_le (-(((K + j : ℕ) : ℂ) * d)) y
    rw [norm_neg, norm_mul, Complex.norm_natCast, Nat.cast_add, add_mul] at ht
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd.le]
  rw [walls_rayWord hn] at hc
  obtain ⟨j, -, rfl | rfl⟩ := hc
  · exact hfar a (le_max_left ..) j
  · exact hfar b (le_max_right ..) j

/-- The infinite straight ray exposes infinitely many physical prefix jumps. -/
theorem infinite_ray_cuts {n : ℕ} {r : ℝ} (hn : 1 < n) (hr : 0 < r) :
    (Cuts n r (rayWord n)).Infinite := by
  apply infinite_cuts hn hr
  intro B
  obtain ⟨k, hk⟩ := ray_unbounded hn [] B
  rw [List.nil_append] at hk
  exact ⟨k + 1, pull n (rayWord n k) .a,
    ⟨_, .a, _, rayWord_succ n k, rfl⟩, hk⟩

/-- At order five the positive periodic ray programs a constant fivefold edge direction. -/
theorem ray_programs_five :
    Programs 5 (fun k ↦ -1 + (k : ℂ) * edge 5) (rayWord 5) := by
  have he : edge 5 = rayDelta 5 := by
    have hz : zeta 5 = Five.zeta := rfl
    have ht : Five.Rhomb.turn ^ 5 = -1 := by
      rw [Five.Rhomb.turn, neg_pow, ← pow_mul]
      norm_num
      rw [← hz, show (15 : ℕ) = 5 * 3 by decide, pow_mul, zeta_pow (by decide),
        one_pow]
    rw [edge, ht, rayDelta]
    ring
  refine ⟨rfl, fun k ↦ ?_, fun k ↦ ⟨1, 4, by decide, by decide, ?_⟩⟩
  · rw [he]
    simpa only [List.nil_append, List.reverse_nil, List.map_nil, globalWord, Letter.center,
      leftCenter] using pull_append_ray (n := 5) (by decide) [] k .a
  · simpa [extend, rayBlock, List.append_assoc] using rayWord_succ 5 k

end

end TDCSG.Exterior

end
