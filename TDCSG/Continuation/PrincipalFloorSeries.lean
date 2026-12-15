/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ExceptionalReading

/-!
# Comparing the powers of two with the odd indices

After a positive rescaling, the difference is one minus a sum of blocks of positive
powers. This gives the sign on the entire open interval of weights.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.PrincipalFloor

open Finset

variable {x y : ℝ}

/-- The limiting series when every odd prime is excluded. -/
def dyadic (x : ℝ) : ℝ := ∑' j : ℕ, x ^ (2 ^ j : ℕ)

theorem hasSum_dyadic (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ x ^ (2 ^ j : ℕ)) (dyadic x) :=
  ((hasSum_geometric_of_lt_one hx.1.le hx.2).summable.comp_injective
    (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective).hasSum

/-- The block starting at `n = 2^(k+2)` ends at `2*n-3`. -/
def block (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (2 ^ (k + 2) : ℕ) * ∑ i ∈ range (2 ^ (k + 2) - 2 : ℕ), x ^ i

private theorem block_eq (x : ℝ) (k : ℕ) :
    block x k * (x ^ 2 * (1 - x)) = x ^ 2 * x ^ (2 ^ (k + 2) : ℕ) - x ^ (2 ^ (k + 3) : ℕ) := by
  let n : ℕ := 2 ^ (k + 2)
  have hn : 2 ≤ n := le_trans (by decide : 2 ≤ 4)
    (Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega))
  have he : n + 2 + (n - 2) = 2 ^ (k + 3) := by
    rw [pow_succ]
    change _ = n * 2
    omega
  change x ^ n * _ * _ = _ - _
  rw [mul_mul_mul_comm, geom_sum_mul_neg, mul_sub, mul_one, ← pow_add, ← pow_add, he,
    mul_comm (x ^ 2), ← pow_add]

private theorem hasSum_block (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (block x) (1 - (1 + x) * (dyadic x - x / (1 - x ^ 2)) / x ^ 2) := by
  have h := hasSum_dyadic hx
  have h₂ := (hasSum_nat_add_iff' 2).mpr h
  have h₃ := (hasSum_nat_add_iff' 3).mpr h
  have hx₀ : x ≠ 0 := hx.1.ne'
  have hx₁ : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hx₂ : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide : 2 ≠ 0)).ne'
  have hs := (((h₂.mul_left (x ^ 2)).sub h₃).div_const (x ^ 2 * (1 - x)))
  norm_num [sum_range_succ] at hs
  convert hs.congr_fun (g := block x) (fun k ↦ ((eq_div_iff
    (mul_ne_zero (pow_ne_zero 2 hx₀) hx₁)).mpr (block_eq x k))) using 1
  field_simp
  ring

/-- Positive rescaling gives a strictly decreasing comparison on the entire unit interval. -/
theorem strictAntiOn_comparison :
    StrictAntiOn (fun x : ℝ ↦ (1 + x) * (dyadic x - x / (1 - x ^ 2)) / x ^ 2)
      (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h (k : ℕ) : block x k < block y k := by
    have h₀ : (4 : ℕ) ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
    exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxy hx.1.le (by omega))
      (geom_sum_pos hx.1.le (by omega))).trans_le
        (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ pow_le_pow_left₀ hx.1.le hxy.le i)
          (pow_nonneg hy.1.le _))
  exact (sub_lt_sub_iff_left 1).mp
    (hasSum_lt (fun k ↦ (h k).le) (h 0) (hasSum_block hx) (hasSum_block hy))

theorem dyadic_bounds (hx : x ∈ Set.Ioo (0 : ℝ) 1) (K : ℕ) :
    let s := ∑ i ∈ range K, x ^ (2 ^ i : ℕ)
    s ≤ dyadic x ∧ dyadic x ≤ s + x ^ (2 ^ K : ℕ) / (1 - x) := by
  refine ⟨(hasSum_dyadic hx).summable.sum_le_tsum _ (fun i _ ↦ pow_nonneg hx.1.le _), ?_⟩
  rw [add_comm, ← sub_le_iff_le_add, div_eq_mul_inv]
  refine hasSum_le ?_ ((hasSum_nat_add_iff' K).mpr (hasSum_dyadic hx))
    ((hasSum_geometric_of_lt_one hx.1.le hx.2).mul_left _)
  intro i
  rw [← pow_add]
  apply pow_le_pow_of_le_one hx.1.le hx.2.le
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, pow_succ]
    have hp : 0 < (2 : ℕ) ^ (i + K) := by positivity
    omega

/-- The crossing is bracketed by two adjacent millionths. -/
theorem exists_threshold :
    ∃ x ∈ Set.Ioo (758651 / 1000000 : ℝ) (758652 / 1000000),
      dyadic x = x / (1 - x ^ 2) := by
  let a : ℝ := 758651 / 1000000
  let b : ℝ := 758652 / 1000000
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [a]
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [b]
  have hc : ContinuousOn dyadic (Set.Icc a b) := by
    refine continuousOn_tsum (f := fun i : ℕ ↦ fun x : ℝ ↦ x ^ (2 ^ i : ℕ))
      (fun i ↦ by fun_prop) (hasSum_dyadic hb).summable ?_
    intro i x hx
    have h₀ := ha.1.le.trans hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ _)]
    exact pow_le_pow_left₀ h₀ hx.2 _
  have hd : ContinuousOn (fun x : ℝ ↦ x / (1 - x ^ 2)) (Set.Icc a b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact sub_ne_zero.mpr
      (pow_lt_one₀ (ha.1.le.trans hx.1) (hx.2.trans_lt hb.2) (by decide : 2 ≠ 0)).ne'
  have h₁ : a / (1 - a ^ 2) < dyadic a := by
    refine lt_of_lt_of_le ?_ (dyadic_bounds ha 6).1
    norm_num [sum_range_succ, a]
  have h₂ : dyadic b < b / (1 - b ^ 2) := by
    refine lt_of_le_of_lt (dyadic_bounds hb 6).2 ?_
    norm_num [sum_range_succ, b]
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' (show a ≤ b by norm_num [a, b])
    (hc.sub hd) (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨sub_neg.mpr h₂, sub_pos.mpr h₁⟩)
  exact ⟨x, hx, sub_eq_zero.mp he⟩

/-- The positive weight at which the dyadic and odd series agree. -/
def threshold : ℝ := exists_threshold.choose

theorem bounds : threshold ∈ Set.Ioo (758651 / 1000000 : ℝ) (758652 / 1000000) :=
  exists_threshold.choose_spec.1

theorem threshold_mem : threshold ∈ Set.Ioo (0 : ℝ) 1 :=
  Set.Ioo_subset_Ioo (by norm_num) (by norm_num) bounds

theorem threshold_eq : dyadic threshold = threshold / (1 - threshold ^ 2) :=
  exists_threshold.choose_spec.2

theorem below (hx : x ∈ Set.Ioo (0 : ℝ) threshold) : x / (1 - x ^ 2) < dyadic x := by
  have h := strictAntiOn_comparison ⟨hx.1, hx.2.trans threshold_mem.2⟩ threshold_mem hx.2
  simp only [threshold_eq, sub_self, mul_zero, zero_div] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by linarith [hx.1] : 0 < 1 + x)).mp
    ((div_pos_iff_of_pos_right (pow_pos hx.1 2)).mp h))

theorem above (hx : x ∈ Set.Ioo threshold 1) : dyadic x < x / (1 - x ^ 2) := by
  have h₀ := threshold_mem.1.trans hx.1
  have h := strictAntiOn_comparison threshold_mem ⟨h₀, hx.2⟩ hx.1
  simp only [threshold_eq, sub_self, mul_zero, zero_div] at h
  by_contra! he
  exact h.not_ge (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr he)) (sq_nonneg _))

theorem dyadic_eq_iff (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    dyadic x = x / (1 - x ^ 2) ↔ x = threshold := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact threshold_eq⟩
  rcases lt_trichotomy x threshold with hl | he | hu
  · exact ((below ⟨hx.1, hl⟩).ne' h).elim
  · exact he
  · exact ((above ⟨hu, hx.2⟩).ne h).elim

end TDCSG.Continuation.PrincipalFloor
