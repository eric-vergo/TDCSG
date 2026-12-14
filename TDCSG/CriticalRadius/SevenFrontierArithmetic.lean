/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.SevenLatticeLens
import TDCSG.CriticalRadius.SevenUpper

/-!
# Integer bounds for folded switches at order seven

A state is the signed seed plus an exact integer combination of the seven
directions. Only disk estimates use rounded directions. A uniform bound
covers the seed enclosure and all seven signed coefficients.
-/

@[expose] public section

open Complex TDCSG.CriticalRadius.FoldedWalk
open scoped ComplexConjugate

namespace TDCSG.Seven.Frontier

local notation "ζ" => zeta 7

/-- Denominator for the integer disk tests. -/
def scale : ℕ := 10000000

/-- Coordinates used only for outward estimates, in units of `1 / scale`. -/
def dir : ℕ → ℤ × ℤ
  | 0 => (10000000, 0)
  | 1 => (6234898, 7818315)
  | 2 => (-2225209, 9749279)
  | 3 => (-9009689, 4338837)
  | 4 => (-9009689, -4338837)
  | 5 => (-2225209, -9749279)
  | _ => (6234898, -7818315)

/-- Read a pair of integer coordinates as a complex number. -/
noncomputable def coord (a b : ℤ) : ℂ := a + b * I

theorem coord_sq (a b : ℤ) : ‖coord a b‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [coord, pow_two]

theorem coord_sub (a b c d : ℤ) : coord a b - coord c d = coord (a - c) (b - d) := by
  simp only [coord, Int.cast_sub]
  ring

private noncomputable def root (k : ℕ) : ℂ := coord (dir k).1 (dir k).2

open LatticeWalk in
private theorem root_error {k : ℕ} (hk : k < 7) : ‖(scale : ℂ) * ζ ^ k - root k‖ ≤ 4 := by
  have h6 : ζ ^ 6 = directionA := Coeffs.conj_zeta.symm.trans <| by
    rw [← directionB_eq_zeta, directionB_eq_conj, conj_conj]
  have h4 : ζ ^ 4 = directionC := by
    change ζ ^ 4 = directionA ^ 3
    rw [← h6, ← pow_mul, show 6 * 3 = 7 * 2 + 4 by decide,
      pow_add, pow_mul, zeta_pow_order (by decide), one_pow, one_mul]
  have h3 : ζ ^ 3 = conj directionC := by
    rw [← h4, map_pow, Coeffs.conj_zeta, ← pow_mul, show 6 * 4 = 7 * 3 + 3 by decide,
      pow_add, pow_mul, zeta_pow_order (by decide), one_pow, one_mul]
  have h5 : ζ ^ 5 = conj (ζ ^ 2) := by
    rw [map_pow, Coeffs.conj_zeta, ← pow_mul, show 6 * 2 = 7 + 5 by decide, pow_add,
      zeta_pow_order (by decide), one_mul]
  have h1r : (ζ).re = directionAReal := by rw [← directionB_eq_zeta, directionB_re]
  have h1i : (ζ).im = directionADepth := by rw [← directionB_eq_zeta, directionB_im]
  have hc := directionAReal_bounds
  have hs := directionADepth_bounds
  have hd := directionCRealMagnitude_bounds
  have ht := directionCDepth_bounds
  have h2r : -0.222521 < (ζ ^ 2).re ∧ (ζ ^ 2).re < -0.2225208 := by
    rw [← directionB_eq_zeta, pow_two, mul_re, directionB_re, directionB_im]
    constructor <;> nlinarith [directionA_unit_coords]
  have h2i : 0.9749277 < (ζ ^ 2).im ∧ (ζ ^ 2).im < 0.9749281 := by
    rw [← directionB_eq_zeta, pow_two, mul_im, directionB_re, directionB_im]
    constructor <;> nlinarith
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [show (4 : ℝ) = 2 + 2 by norm_num]
  apply add_le_add
  all_goals
    interval_cases k <;>
      simp only [root, dir, scale, coord, h6, h5, h4, h3, pow_zero, pow_one,
        sub_re, sub_im, add_re, add_im, mul_re, mul_im, natCast_re, natCast_im,
        intCast_re, intCast_im, I_re, I_im, conj_re, conj_im, zero_mul, sub_zero, add_zero,
        directionC_re, directionC_im, directionA_re, directionA_im, h1r, h1i] <;>
      norm_num <;> rw [abs_le] <;> constructor <;>
      linarith

/-- Seven base-64 digits with offset 32, and a sign for the seed. -/
structure Vertex where
  neg : Bool
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ

/-- Read a state from the low 43 bits of a row. -/
def decode (n : ℕ) : Vertex :=
  ⟨(n >>> 42) % 2 == 1, n % 64, (n >>> 6) % 64, (n >>> 12) % 64, (n >>> 18) % 64,
    (n >>> 24) % 64, (n >>> 30) % 64, (n >>> 36) % 64⟩

namespace Vertex

/-- The exact coefficients of the numerators in the seven directions. -/
def digit (v : Vertex) : ℕ → ℕ
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d
  | 4 => v.e
  | 5 => v.f
  | _ => v.g

/-- Evaluate the encoded affine function of the true seed. -/
noncomputable def eval (v : Vertex) (z : ℂ) : ℂ :=
  (if v.neg then -z else z) + ∑ k : Fin 7, ((v.digit k : ℂ) - 32) * ζ ^ (k : ℕ)

/-- First coordinate at the approximate seed. The offset cancels in the integer sums. -/
def X (v : Vertex) (x : ℕ) : ℤ :=
  ((v.a * 10000000 + (v.b + v.g) * 6234898 : ℕ) : ℤ) -
    (((v.c + v.f) * 2225209 + (v.d + v.e) * 9009689 : ℕ) : ℤ) +
    (if v.neg then -(x : ℤ) else x)

/-- Second coordinate at the approximate seed. -/
def Y (v : Vertex) (y : ℕ) : ℤ :=
  ((v.b * 7818315 + v.c * 9749279 + v.d * 4338837 : ℕ) : ℤ) -
    ((v.g * 7818315 + v.f * 9749279 + v.e * 4338837 : ℕ) : ℤ) +
    (if v.neg then -(y : ℤ) else y)

private theorem coord_eq (v : Vertex) (x y : ℕ) :
    coord (v.X x) (v.Y y) =
      (if v.neg then -coord x y else coord x y) +
        ∑ k : Fin 7, ((v.digit k : ℂ) - 32) * root k := by
  cases h : v.neg <;>
    norm_num [X, Y, coord, h, Fin.sum_univ_succ, digit, root, dir] <;> ring

private theorem digit_lt (q : ℕ) (i : Fin 7) : (decode q).digit i < 64 := by
  fin_cases i <;> exact Nat.mod_lt _ (by decide)

/-- Scaled error of one affine row, accounting for the seed and its seven coefficients. -/
theorem eval_error (q : ℕ) {z : ℂ} {x y δ : ℕ}
    (hz : ‖(scale : ℂ) * z - coord x y‖ ≤ δ) :
    ‖(scale : ℂ) * (decode q).eval z - coord ((decode q).X x) ((decode q).Y y)‖ ≤
      (δ : ℝ) + 896 := by
  let v := decode q
  have h₀ : ‖(scale : ℂ) * (if v.neg then -z else z) -
      (if v.neg then -coord x y else coord x y)‖ ≤ (δ : ℝ) := by
    cases v.neg
    · exact hz
    · simp only [ite_true, mul_neg, neg_sub_neg, norm_sub_rev (coord x y)]
      exact hz
  rw [coord_eq, eval, mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add h₀ ?_)
  apply le_trans (norm_sum_le _ _)
  have hsum : (∑ _i : Fin 7, (128 : ℝ)) = 896 := by norm_num
  rw [← hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let c := ((v.digit i : ℂ) - 32)
  have hc : ‖c‖ ≤ 32 := by
    have hd : (v.digit i : ℝ) < 64 := by exact_mod_cast digit_lt q i
    rw [show c = (((v.digit i : ℝ) - 32 : ℝ) : ℂ) by unfold c; push_cast; rfl,
      norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v.digit i)]
  change ‖(scale : ℂ) * (c * ζ ^ (i : ℕ)) - c * root i‖ ≤ 128
  rw [mul_left_comm, ← mul_sub, norm_mul]
  exact (mul_le_mul hc (root_error i.isLt) (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- Each legal successor passes the integer distance test. The allowance covers
the accumulated coordinate error of the state and one extra direction. -/
theorem near_of_step (q : ℕ) {z : ℂ} {x y δ r k : ℕ} (hk : k < 7)
    (hz : ‖(scale : ℂ) * z - coord x y‖ ≤ δ)
    (h : scale * ‖ζ ^ k - (decode q).eval z‖ ≤ (r : ℝ)) :
    ((decode q).X x - (dir k).1) ^ 2 + ((decode q).Y y - (dir k).2) ^ 2 ≤
      ((r + δ + 1000 : ℕ) : ℤ) ^ 2 := by
  let v := decode q
  have hstep : ‖(scale : ℂ) * v.eval z - (scale : ℂ) * ζ ^ k‖ ≤ (r : ℝ) := by
    rw [← mul_sub, norm_mul, Complex.norm_natCast, norm_sub_rev]
    exact h
  have hd := norm_sub_le_norm_sub_add_norm_sub (coord (v.X x) (v.Y y))
    ((scale : ℂ) * v.eval z) (root k)
  have he := norm_sub_le_norm_sub_add_norm_sub ((scale : ℂ) * v.eval z)
    ((scale : ℂ) * ζ ^ k) (root k)
  rw [norm_sub_rev (coord (v.X x) (v.Y y)) ((scale : ℂ) * v.eval z)] at hd
  have hb : ‖coord (v.X x) (v.Y y) - root k‖ ≤ ((r + δ + 1000 : ℕ) : ℝ) := by
    push_cast
    linarith only [hd, he, hstep, root_error hk, eval_error q hz]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [root, coord_sub, coord_sq] at hs
  exact_mod_cast hs

/-- Sum of two complementary digits along direction `k`. -/
def expected (k i : ℕ) : ℕ := if k == i then 65 else 64

/-- A switch negates the seed and complements the seven coefficients, adding
a unit in just the chosen direction. -/
def follows (v w : Vertex) (k : ℕ) : Bool :=
  (v.neg != w.neg) &&
    (v.a + w.a == expected k 0) && (v.b + w.b == expected k 1) &&
    (v.c + w.c == expected k 2) && (v.d + w.d == expected k 3) &&
    (v.e + w.e == expected k 4) && (v.f + w.f == expected k 5) && (v.g + w.g == expected k 6)

theorem eval_follows {v w : Vertex} {k : ℕ} (hk : k < 7) (h : v.follows w k = true) (z : ℂ) :
    w.eval z = ζ ^ k - v.eval z := by
  simp only [follows, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩ := h
  have hsum (i : Fin 7) : v.digit i + w.digit i = expected k i := by
    fin_cases i
    exacts [ha, hb, hc, hd, he, hf, hg]
  have hneg : (if w.neg then -z else z) + (if v.neg then -z else z) = 0 := by
    cases h₁ : v.neg <;> cases h₂ : w.neg <;> simp [h₁, h₂] at hs ⊢
  rw [eq_sub_iff_add_eq, eval, eval, add_add_add_comm, hneg, zero_add, ← Finset.sum_add_distrib]
  let j : Fin 7 := ⟨k, hk⟩
  conv_rhs => rw [show ζ ^ k = ∑ i : Fin 7, if j = i then ζ ^ (i : ℕ) else 0 by
    rw [Fintype.sum_ite_eq]]
  apply Finset.sum_congr rfl
  intro i _
  have hi := congrArg (Nat.cast : ℕ → ℂ) (hsum i)
  simp only [expected, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat] at hi
  rw [← add_mul]
  by_cases hki : k = (i : ℕ)
  · rw [ite_eq_left (show j = i from Fin.ext hki)]
    rw [ite_eq_left hki] at hi
    linear_combination (ζ ^ (i : ℕ)) * hi
  · rw [ite_eq_right (show j ≠ i from fun h ↦ hki (congrArg Fin.val h))]
    rw [ite_eq_right hki] at hi
    linear_combination (ζ ^ (i : ℕ)) * hi

end Vertex

end TDCSG.Seven.Frontier
