/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RecordHolonomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# A three-letter obstruction to pairwise optimal recovery

Transporting a pair of decoder columns directly or via an intermediate
letter can prescribe two different rotations. Even allowing leakage,
the alignment errors control the squared difference of these rotations.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.RecordHolonomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U V W : H × H} {p q t u v w : ℝ}

private def mass (U : H × H) := ‖U.1‖ ^ 2 + ‖U.2‖ ^ 2

private theorem mass_le (hU : Contractive U) : mass U ≤ 2 := by
  have hx := hU 1 0
  have hy := hU 0 1
  simp [mix] at hx hy
  unfold mass
  nlinarith [norm_nonneg U.1, norm_nonneg U.2]

private theorem mass_turn (U : H × H) (p q : ℝ) :
    mass (turn p q U) = (p ^ 2 + q ^ 2) * mass U := by
  simp only [mass, turn, mix, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

private theorem turn_sub (U V : H × H) (p q : ℝ) :
    turn p q U - turn p q V = turn p q (U - V) := by
  ext <;> simp only [turn, mix, Prod.fst_sub, Prod.snd_sub] <;> module

private theorem turn_diff (U : H × H) (p q v w : ℝ) :
    turn p q U - turn v w U = turn (p - v) (q - w) U := by
  ext <;> simp only [turn, mix, Prod.fst_sub, Prod.snd_sub] <;> module

private theorem turn_turn (U : H × H) (p q t u : ℝ) :
    turn t u (turn p q U) = turn (p * t - q * u) (p * u + q * t) U := by
  ext <;> simp only [turn, mix] <;> module

private theorem loss (U V : H × H) (hp : p ^ 2 + q ^ 2 = 1) :
    2 * miss p q U V = mass (turn p q U - V) + (2 - mass U) + (2 - mass V) := by
  have h : mass (turn p q U) = mass U := by rw [mass_turn, hp, one_mul]
  conv_rhs => arg 1; arg 2; rw [← h]
  simp only [mass, Prod.fst_sub, Prod.snd_sub, norm_sub_sq_real, turn, mix, miss, score,
    inner_add_left, real_inner_smul_left]
  ring

omit [InnerProductSpace ℝ H] in
private theorem norm_chain (a b c d : H) :
    ‖a - d‖ ^ 2 ≤ 3 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖d - c‖ ^ 2) := by
  have h := dist_triangle a c d
  have h' := dist_triangle a b c
  rw [dist_comm c d] at h
  simp only [dist_eq_norm] at h h'
  have h'' : ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖d - c‖ := by linarith
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h'' 2,
    sq_nonneg (‖a - b‖ - ‖b - c‖), sq_nonneg (‖a - b‖ - ‖d - c‖),
    sq_nonneg (‖b - c‖ - ‖d - c‖)]

omit [InnerProductSpace ℝ H] in
private theorem chain (A B C D : H × H) :
    mass (A - D) ≤ 3 * (mass (A - B) + mass (B - C) + mass (D - C)) := by
  simp only [mass, Prod.fst_sub, Prod.snd_sub]
  linarith only [norm_chain A.1 B.1 C.1 D.1, norm_chain A.2 B.2 C.2 D.2]

/-- A cycle mismatch forces a uniform alignment loss for all three contractions. -/
theorem triangle (hU : Contractive U) (hV : Contractive V) (hW : Contractive W)
    (hp : p ^ 2 + q ^ 2 = 1) (ht : t ^ 2 + u ^ 2 = 1) (hv : v ^ 2 + w ^ 2 = 1) :
    (p * t - q * u - v) ^ 2 + (p * u + q * t - w) ^ 2 ≤
      3 * (miss p q U V + miss t u V W + miss v w U W) := by
  have h := chain (turn t u (turn p q U)) (turn t u V) W (turn v w U)
  rw [turn_sub, mass_turn, ht, one_mul, turn_turn, turn_diff, mass_turn] at h
  have h₁ : (p * t - q * u) ^ 2 + (p * u + q * t) ^ 2 = 1 := by
    linear_combination (t ^ 2 + u ^ 2) * hp + ht
  have h₂ : (p * t - q * u - v) ^ 2 + (p * u + q * t - w) ^ 2 ≤ 6 := by
    linarith only [h₁, hv, sq_nonneg (p * t - q * u + v), sq_nonneg (p * u + q * t + w)]
  linarith only [h, mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr (mass_le hU)),
    mass_le hV, mass_le hW, loss U V hp, loss V W ht, loss U W hv]

/-- Probability rows (49,1)/50, (1,1)/2, (1,49)/50 with record overlap 7/18. -/
def threeFidelity (U V W : H × H) : ℝ :=
  (score (49 / 50) (49 / 900) (49 / 900) (1 / 50) U U +
    score (1 / 2) (7 / 36) (7 / 36) (1 / 2) V V +
    score (1 / 50) (49 / 900) (49 / 900) (49 / 50) W W +
    2 * (score (7 / 10) (49 / 180) (7 / 180) (1 / 10) U V +
      score (1 / 10) (49 / 180) (7 / 180) (7 / 10) V W +
      score (7 / 50) (343 / 900) (7 / 900) (7 / 50) U W)) / 9

/-- The three pairwise trace norms are 5/6, 5/6 and 7/15. Their fidelity
bound 109/135 overestimates every simultaneous decoder by a uniform amount. -/
theorem three_bound (hU : Contractive U) (hV : Contractive V) (hW : Contractive W) :
    threeFidelity U V W ≤ 109 / 135 - 154 / 455625 := by
  have hp : (24 / 25 : ℝ) ^ 2 + (7 / 25) ^ 2 = 1 := by norm_num
  have hv : (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num
  have h₁ := edge_deficit (a := 7 / 10) (b := 49 / 180) (d := 7 / 180) (e := 1 / 10)
    (r := 5 / 6) hU hV hp (by norm_num) (by norm_num) (by norm_num)
  have h₂ := edge_deficit (a := 1 / 10) (b := 49 / 180) (d := 7 / 180) (e := 7 / 10)
    (r := 5 / 6) hV hW hp (by norm_num) (by norm_num) (by norm_num)
  have h₃ := edge_deficit (a := 7 / 50) (b := 343 / 900) (d := 7 / 900) (e := 7 / 50)
    (r := 7 / 15) hU hW hv (by norm_num) (by norm_num) (by norm_num)
  have h₄ := diagonal_le (a := 49 / 50) (b := 49 / 900) (e := 1 / 50) hU
    (by norm_num) (by norm_num)
  have h₅ := diagonal_le (a := 1 / 2) (b := 7 / 36) (e := 1 / 2) hV
    (by norm_num) (by norm_num)
  have h₆ := diagonal_le (a := 1 / 50) (b := 49 / 900) (e := 49 / 50) hW
    (by norm_num) (by norm_num)
  unfold threeFidelity
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, triangle hU hV hW hp hp hv,
    miss_nonneg hU hV hp, miss_nonneg hV hW hp]

end TDCSG.Physics.RecordHolonomy
