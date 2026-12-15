/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SlowResonanceBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform error bound for both directions of detuning
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.SlowResonance

open Int Finset Walls.PulseDuration

variable {w d : ℝ}

private theorem step (w x y d : ℝ) (n : ℕ) :
    mismatch w d (n+1) x y = mismatch w d n x y + block w (x+n*d) (y+n*d) d := by
  have ha (j : ℕ) : signal w x d 4 (n*8+j) = signal w (x+n*d) d 4 j := by
    unfold signal bit
    push_cast
    rw [show (x+(n*8+j)*(1+d/8))/4 = (x+n*d+j*(1+d/8))/4 + ↑(n*2 : ℕ) by push_cast; ring,
      fract_add_natCast]
  have hb (j : ℕ) : signal w y d 8 (n*8+j) = signal w (y+n*d) d 8 j := by
    unfold signal bit
    push_cast
    rw [show (y+(n*8+j)*(1+d/8))/8 = (y+n*d+j*(1+d/8))/8 + n by ring, fract_add_natCast]
  have hs (m : ℕ) (a b : ℕ → Bool) :
      (errors m a b : ℝ) = ∑ j ∈ range m, loss (a j) (b j) := by
    change (count m (fun i ↦ a i ≠ b i) : ℝ) = _
    rw [count_sum, Nat.cast_sum]
    exact sum_congr rfl fun j _ ↦ by simp [loss, Ne, ite_not]
  simp only [mismatch, hs, Nat.succ_mul, sum_range_add, ha, hb, block]

private theorem telescope (hw : 0 ≤ w) (hw' : w < 1 / 2) (hd : d ≠ 0)
    (n : ℕ) (x y : ℝ) :
    (ramp (8*w) (y+n*d) - ramp (8*w) y) / d ≤ mismatch w d n x y +
      direction d * (budget w (x+n*d) (y+n*d) - budget w x y) ∧
    mismatch w d n y y ≤ (ramp (8*w) (y+n*d) - ramp (8*w) y) / d +
      direction d * (budget w (y+n*d) (y+n*d) - budget w y y) := by
  induction n with
  | zero => simp [mismatch, errors]
  | succ n ih =>
    have h := block_bounds hw hw' (x+n*d) (y+n*d) d hd
    simp only [step, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    simp only [sub_div] at h ih ⊢
    constructor <;> linarith

private theorem budget_le (w x y d : ℝ) (n : ℕ) :
    direction d * (budget w (x+n*d) (y+n*d) - budget w x y) ≤ 8 * (n*|d| + 1) := by
  have h (a b : ℝ) : variation a (b+n*d) - variation a b < 2 * (n*d + 1) ∧
      2 * (n*d - 1) < variation a (b+n*d) - variation a b := by
    unfold variation
    constructor <;> linarith [floor_le b, lt_floor_add_one b, floor_le (b+n*d),
      lt_floor_add_one (b+n*d), floor_le (a-b), lt_floor_add_one (a-b),
      floor_le (a-(b+n*d)), lt_floor_add_one (a-(b+n*d))]
  have ha := h (4*w) x
  have hb := h (8*w) y
  unfold direction budget
  split_ifs with hd
  · rw [abs_of_nonneg hd]
    linarith
  rw [abs_of_neg (lt_of_not_ge hd)]
  linarith

/-- The minimum mismatch count within a uniform additive error. No irrationality,
minimum drift or separation from a closed endpoint is required. -/
theorem crossover (hw : 0 ≤ w) (hw' : w < 1 / 2) (hd : d ≠ 0) (n : ℕ) :
    let D := n * |d|
    let C := curve (8*w) D / |d|
    (∀ x y, C ≤ mismatch w d n x y + 8 * (D+1)) ∧
      ∃ y, mismatch w d n y y ≤ C + 8 * (D+1) := by
  dsimp only
  have h (x y : ℝ) := (telescope hw hw' hd n x y).1.trans
    (add_le_add le_rfl (budget_le w x y d n))
  have g (y : ℝ) := (telescope hw hw' hd n y y).2.trans
    (add_le_add le_rfl (budget_le w y y d n))
  rcases hd.lt_or_gt with hd | hd
  · rw [abs_of_neg hd] at h ⊢
    constructor
    · intro x y
      apply le_trans _ (h x y)
      conv_rhs => rw [← neg_div_neg_eq]
      apply div_le_div_of_nonneg_right _ (neg_nonneg.mpr hd.le)
      have h' := curve_le (8*w) (y+n*d) (n * -d)
      rw [mul_neg, add_neg_cancel_right] at h'
      rw [mul_neg, neg_sub]
      exact h'
    refine ⟨8*w-n*d, (g _).trans_eq ?_⟩
    rw [curve_eq, sub_add_cancel, mul_neg, ← sub_eq_add_neg, div_neg, ← neg_div, neg_sub]
    rw [abs_of_neg hd, mul_neg]
  rw [abs_of_pos hd] at h ⊢
  constructor
  · intro x y
    exact (div_le_div_of_nonneg_right (curve_le _ y _) hd.le).trans (h x y)
  exact ⟨8*w, by rw [curve_eq]; exact (g _).trans_eq (by rw [abs_of_pos hd])⟩

private theorem repeat_block (w x y : ℝ) (n : ℕ) :
    mismatch w 0 n x y = n * block w x y 0 := by
  induction n with
  | zero => simp [mismatch, errors]
  | succ n ih => simp [step, ih, add_mul]

/-- At exact resonance the minimum is attained with a common rise and equals
the floor of the long width per block, with no error term. -/
theorem resonance (hw : 0 ≤ w) (hw' : w < 1 / 2) (n : ℕ) :
    (∀ x y, n * (⌊8*w⌋ : ℝ) ≤ mismatch w 0 n x y) ∧
      ∃ y, mismatch w 0 n y y = n * (⌊8*w⌋ : ℝ) := by
  have h (x y : ℝ) : (⌊8*w⌋ : ℝ) ≤ block w x y 0 := by
    apply le_trans _ (frozen hw hw' x y).1
    unfold grid
    have e : ⌊8*w⌋ < ⌊y⌋ + ⌊8*w-y⌋ + 2 := by
      rw [floor_lt]
      push_cast
      linarith [lt_floor_add_one y, lt_floor_add_one (8*w-y)]
    exact_mod_cast show ⌊8*w⌋ ≤ ⌊y⌋ + ⌊8*w-y⌋ + 1 by omega
  simp_rw [repeat_block]
  refine ⟨fun x y ↦ mul_le_mul_of_nonneg_left (h x y) (Nat.cast_nonneg n), ?_⟩
  let y := (1 + fract (8*w)) / 2
  have hy : ⌊y⌋ = 0 := by
    rw [floor_eq_iff, Int.cast_zero]
    unfold y
    constructor <;> linarith [fract_nonneg (8*w), fract_lt_one (8*w)]
  have he : ⌊8*w-y⌋ = ⌊8*w⌋ - 1 := by
    rw [floor_eq_iff, Int.cast_sub, Int.cast_one]
    unfold y fract
    constructor <;> linarith [floor_le (8*w), lt_floor_add_one (8*w)]
  refine ⟨y, congrArg (fun a : ℝ ↦ (n:ℝ)*a) (le_antisymm ((frozen hw hw' y y).2.trans ?_)
    (h y y))⟩
  unfold grid
  rw [he, hy, Int.cast_zero, Int.cast_sub, Int.cast_one]
  linarith

end TDCSG.Smoothing.SlowResonance
