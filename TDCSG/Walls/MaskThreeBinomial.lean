/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # A uniform binomial atom bound -/

namespace TDCSG.Walls.MaskThree

open Finset

noncomputable section

/-- The weight of paths with `j` steps of the first kind and `k` of the second. -/
@[expose] public def binomialWeight (p q : ℝ) (j k : ℕ) : ℝ :=
  (↑((j + k).choose j) : ℝ) * p ^ j * q ^ k

public theorem binomialWeight_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (j k : ℕ) :
    0 ≤ binomialWeight p q j k := by unfold binomialWeight; positivity

public theorem binomialWeight_swap (p q : ℝ) (j k : ℕ) :
    binomialWeight p q j k = binomialWeight q p k j := by
  have h := Nat.choose_symm (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left] at h
  rw [binomialWeight, binomialWeight, ← Nat.add_comm j k, h]
  ring

private def scale (n : ℕ) : ℝ := n / Real.exp 1

private theorem scale_pos {n : ℕ} (hn : n ≠ 0) : 0 < scale n := by
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (Real.exp_pos _)

private theorem factorial_scaled (n : ℕ) (hn : n ≠ 0) :
    √(2 * (n : ℝ)) * scale n ^ n ≤ (n.factorial : ℝ) ∧
      (n.factorial : ℝ) ≤ 3 * (√(2 * (n : ℝ)) * scale n ^ n) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hd : 0 < √(2 * (n : ℝ)) * scale n ^ n :=
    mul_pos (Real.sqrt_pos.2 (by positivity)) (pow_pos (scale_pos hn) _)
  have hl : 1 ≤ Stirling.stirlingSeq n :=
    (show (1 : ℝ) ≤ √Real.pi from Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])).trans
      (Stirling.sqrt_pi_le_stirlingSeq hn)
  have hu : Stirling.stirlingSeq n ≤ 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hs := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    rw [Function.comp_apply, Function.comp_apply, Stirling.stirlingSeq_one] at hs
    refine hs.trans ((div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 ?_)
    have h₂ : 1 ≤ √(2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [Real.exp_one_lt_three]
  change 1 ≤ (n.factorial : ℝ) / _ at hl
  change (n.factorial : ℝ) / _ ≤ 3 at hu
  exact ⟨by simpa using (le_div_iff₀ hd).mp hl, (div_le_iff₀ hd).mp hu⟩

private theorem scaled_pow_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    scale (j + k) ^ (j + k) * p ^ j * q ^ k ≤ scale j ^ j * scale k ^ k := by
  let n := j + k
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjw : 0 ≤ (j : ℝ) / n := by positivity
  have hkw : 0 ≤ (k : ℝ) / n := by positivity
  have hw : (j : ℝ) / n + (k : ℝ) / n = 1 := by rw [← add_div, ← Nat.cast_add, div_self hn.ne']
  let a := p * (n : ℝ) / j
  let b := q * (n : ℝ) / k
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have havg : (j : ℝ) / n * a + (k : ℝ) / n * b = p + q := by
    dsimp only [a, b]
    field_simp
  have ham := (Real.geom_mean_le_arith_mean2_weighted hjw hkw ha hb hw).trans
    (havg.trans_le hpq)
  have hpow := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) ham n
  rw [mul_pow, ← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hb, one_pow,
    div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne', Real.rpow_natCast,
    Real.rpow_natCast] at hpow
  have h₀ := mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (pow_nonneg (scale_pos hj).le j) (pow_nonneg (scale_pos hk).le k))
  rw [one_mul] at h₀
  convert h₀ using 1
  change scale n ^ (j + k) * p ^ j * q ^ k = a ^ j * b ^ k * (scale j ^ j * scale k ^ k)
  rw [pow_add, show scale n ^ j * scale n ^ k * p ^ j * q ^ k =
    (p * scale n) ^ j * (q * scale n) ^ k by ring,
    show a ^ j * b ^ k * (scale j ^ j * scale k ^ k) =
      (a * scale j) ^ j * (b * scale k) ^ k by ring]
  have h₁ : a * scale j = p * scale n := by dsimp [a, scale]; field_simp
  have h₂ : b * scale k = q * scale n := by dsimp [b, scale]; field_simp
  rw [h₁, h₂]

private theorem binomialWeight_mul_sqrt_le_of_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {j k : ℕ} (hjk : j ≤ k) :
    binomialWeight p q j k * √((j : ℝ) + 1) ≤ 6 := by
  by_cases hj : j = 0
  · subst j
    have hq₁ : q ≤ 1 := by linarith
    simpa [binomialWeight] using (pow_le_one₀ hq hq₁ (n := k)).trans (by norm_num : (1 : ℝ) ≤ 6)
  have hk : k ≠ 0 := by omega
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  let J := √(2 * (j : ℝ))
  let K := √(2 * (k : ℝ))
  let L := √(2 * ((j + k : ℕ) : ℝ))
  let W := binomialWeight p q j k
  have hW : 0 ≤ W := binomialWeight_nonneg hp hq _ _
  have hJ : 0 < J := by unfold J; positivity
  have hK : 0 < K := by unfold K; positivity
  have hD : 0 < scale j ^ j * scale k ^ k :=
    mul_pos (pow_pos (scale_pos hj) _) (pow_pos (scale_pos hk) _)
  have hchoose : (↑((j + k).choose j) : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) =
      ((j + k).factorial : ℝ) := by
    rw [Nat.add_comm j k, mul_right_comm]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  have hs : W * (J * K) ≤ 3 * L := by
    apply le_of_mul_le_mul_right _ hD
    calc
      W * (J * K) * (scale j ^ j * scale k ^ k) =
          W * ((J * scale j ^ j) * (K * scale k ^ k)) := by ring
      _ ≤ W * (j.factorial * k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (factorial_scaled j hj).1 (factorial_scaled k hk).1
          (mul_nonneg hK.le (pow_nonneg (scale_pos hk).le _)) (by positivity)) hW
      _ = ((j + k).factorial : ℝ) * (p ^ j * q ^ k) := by
        unfold W binomialWeight
        linear_combination hchoose * p ^ j * q ^ k
      _ ≤ 3 * L * (scale (j + k) ^ (j + k) * p ^ j * q ^ k) := by
        convert mul_le_mul_of_nonneg_right (factorial_scaled (j + k) (by omega)).2
          (show 0 ≤ p ^ j * q ^ k by positivity) using 1
        simp only [L]
        ring
      _ ≤ 3 * L * (scale j ^ j * scale k ^ k) :=
        mul_le_mul_of_nonneg_left (scaled_pow_le hp hq hpq hj hk) (by unfold L; positivity)
  have hgeom : L * √((j : ℝ) + 1) ≤ 2 * (J * K) := by
    change √(2 * ((j + k : ℕ) : ℝ)) * √((j : ℝ) + 1) ≤
      2 * (√(2 * (j : ℝ)) * √(2 * (k : ℝ)))
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * ((j + k : ℕ) : ℝ)),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * (j : ℝ)), Nat.cast_add]
    have h : √(4 * (2 * (j : ℝ) * (2 * (k : ℝ)))) = 2 * √(2 * (j : ℝ) * (2 * (k : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← h]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show (0 : ℝ) ≤ j + 1 by positivity),
      mul_nonneg (sub_nonneg.mpr hj') (show (0 : ℝ) ≤ k by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos hJ hK)
  calc
    W * √((j : ℝ) + 1) * (J * K) = W * (J * K) * √((j : ℝ) + 1) := by ring
    _ ≤ 3 * L * √((j : ℝ) + 1) := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ ≤ 6 * (J * K) := by linarith only [hgeom]

/-- A binomial atom decays at least as the inverse square root of the smaller step count,
uniformly in the two step probabilities, including zero probabilities. -/
public theorem binomialWeight_mul_sqrt_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (j k : ℕ) : binomialWeight p q j k * √((min j k : ℝ) + 1) ≤ 6 := by
  rcases le_total j k with h | h
  · rw [min_eq_left (Nat.cast_le.mpr h : (j : ℝ) ≤ k)]
    exact binomialWeight_mul_sqrt_le_of_le hp hq hpq h
  · rw [min_eq_right (Nat.cast_le.mpr h : (k : ℝ) ≤ j), binomialWeight_swap]
    exact binomialWeight_mul_sqrt_le_of_le hq hp (by linarith) h

end

end TDCSG.Walls.MaskThree
