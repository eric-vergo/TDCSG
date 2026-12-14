/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Profiles
public import TDCSG.Smoothing.Separation

/-!
# Pair separation for logistic and cubic profiles

Each generator can choose its own radial coordinate, sign, order, radius and width.
The cubic profile applies the polynomial `3 x ^ 2 - 2 x ^ 3` to the logistic activation.
-/

@[expose] public section

open Set

namespace TDCSG.Smoothing

variable {φ ψ : ℝ → ℝ} {s t R T h k : ℝ} {m n : ℕ} {p q : ℂ}

/-- The cubic activation on the unit interval. -/
def cubicActivation (x : ℝ) : ℝ := 3 * x ^ 2 - 2 * x ^ 3

theorem strictMonoOn_cubicActivation : StrictMonoOn cubicActivation (Icc 0 1) := by
  intro x hx y hy hxy
  have hx' := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hy' := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  have h : 0 < 3 * (x * (1 - x)) + 3 * (y * (1 - y)) + (y - x) ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr hxy))
  apply sub_pos.mp
  unfold cubicActivation
  convert mul_pos (sub_pos.mpr hxy) h using 1
  ring

/-- Signed twists using the cubic activation of the logistic coordinate. -/
noncomputable def cubicLogisticTurns (φ : ℝ → ℝ) (s : ℝ) (n : ℕ) (R h r : ℝ) : ℝ :=
  s / n * cubicActivation (logisticTurns φ 1 1 R h r)

private theorem logistic_mem_Ioo (φ : ℝ → ℝ) (R h r : ℝ) :
    logisticTurns φ 1 1 R h r ∈ Ioo (0 : ℝ) 1 := by
  simp only [logisticTurns, Nat.cast_one, one_mul]
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact lt_add_of_pos_right _ (Real.exp_pos _)

theorem continuous_cubicLogisticTurns (hφ : Continuous φ) (s : ℝ) (n : ℕ) (R h : ℝ) :
    Continuous (cubicLogisticTurns φ s n R h) := by
  have hc := continuous_logisticTurns hφ (one_ne_zero : (1 : ℕ) ≠ 0) 1 R h
  unfold cubicLogisticTurns cubicActivation
  exact continuous_const.mul ((continuous_const.mul (hc.pow 2)).sub
    (continuous_const.mul (hc.pow 3)))

theorem injOn_cubicLogisticTurns (hφ : InjOn φ (Ioi 0)) (hs : s ≠ 0)
    (hn : n ≠ 0) (hh : h ≠ 0) : InjOn (cubicLogisticTurns φ s n R h) (Ioi 0) := by
  intro x hx y hy hxy
  have hmem (r : ℝ) := Ioo_subset_Icc_self (logistic_mem_Ioo φ R h r)
  apply injOn_logisticTurns (R := R) hφ one_ne_zero (one_ne_zero : (1 : ℕ) ≠ 0) hh hx hy
  exact strictMonoOn_cubicActivation.injOn (hmem x) (hmem y)
    (mul_left_cancel₀ (div_ne_zero hs (Nat.cast_ne_zero.mpr hn)) hxy)

theorem smallTurns_cubicLogisticTurns (hs : |s| = 1) (hn : 2 ≤ n)
    (R h : ℝ) : SmallTurns (cubicLogisticTurns φ s n R h) := by
  intro r _
  have hmem := logistic_mem_Ioo φ R h r
  have hm := Ioo_subset_Icc_self hmem
  have hp := strictMonoOn_cubicActivation (left_mem_Icc.mpr zero_le_one) hm hmem.1
  have ht := strictMonoOn_cubicActivation hm (right_mem_Icc.mpr zero_le_one) hmem.2
  rw [show cubicActivation 0 = 0 by norm_num [cubicActivation]] at hp
  rw [show cubicActivation 1 = 1 by norm_num [cubicActivation]] at ht
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [cubicLogisticTurns, abs_mul, abs_div, hs, abs_of_pos hn', abs_of_pos hp]
  refine ⟨by positivity, ?_⟩
  exact (mul_lt_of_lt_one_right (by positivity) ht).trans_le (one_div_le_one_div_of_le
    (by norm_num) htwo)

private theorem ne_zero_of_abs_eq_one (hs : |s| = 1) : s ≠ 0 :=
  abs_pos.mp (hs.symm ▸ zero_lt_one)

/-- Cubic logistic twists have dense forward orbits, including from either centre. -/
theorem dense_forwardOrbit_cubicLogisticTurns (p : ℂ)
    (hcφ : Continuous φ) (hcψ : Continuous ψ) (hiφ : InjOn φ (Ioi 0)) (hiψ : InjOn ψ (Ioi 0))
    (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k) :
    Dense (forwardOrbit (cubicLogisticTurns φ s m R h) (cubicLogisticTurns ψ t n T k) p) :=
  dense_forwardOrbit p (continuous_cubicLogisticTurns hcφ s m R h)
    (continuous_cubicLogisticTurns hcψ t n T k)
    (injOn_cubicLogisticTurns hiφ (ne_zero_of_abs_eq_one hs) (by omega) hh.ne')
    (injOn_cubicLogisticTurns hiψ (ne_zero_of_abs_eq_one ht) (by omega) hk.ne')
    (smallTurns_cubicLogisticTurns hs hm R h) (smallTurns_cubicLogisticTurns ht hn T k)

/-- Signed logistic twists separate every pair under common forward words. -/
theorem exists_separating_forwardWord_logisticTurns
    (hcφ : Continuous φ) (hcψ : Continuous ψ) (hiφ : InjOn φ (Ioi 0)) (hiψ : InjOn ψ (Ioi 0))
    (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k)
    (hpq : p ≠ q) (B : ℝ) :
    ∃ l, B < dist (forwardWord (logisticTurns φ s m R h) (logisticTurns ψ t n T k) l p)
      (forwardWord (logisticTurns φ s m R h) (logisticTurns ψ t n T k) l q) :=
  exists_separating_forwardWord (continuous_logisticTurns hcφ (by omega) s R h)
    (continuous_logisticTurns hcψ (by omega) t T k)
    (injOn_logisticTurns hiφ (ne_zero_of_abs_eq_one hs) (by omega) hh.ne')
    (injOn_logisticTurns hiψ (ne_zero_of_abs_eq_one ht) (by omega) hk.ne')
    (smallTurns_logisticTurns hs hm R h) (smallTurns_logisticTurns ht hn T k) hpq B

/-- Signed cubic logistic twists separate every pair under common forward words. -/
theorem exists_separating_forwardWord_cubicLogisticTurns
    (hcφ : Continuous φ) (hcψ : Continuous ψ) (hiφ : InjOn φ (Ioi 0)) (hiψ : InjOn ψ (Ioi 0))
    (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k)
    (hpq : p ≠ q) (B : ℝ) :
    ∃ l, B < dist (forwardWord (cubicLogisticTurns φ s m R h)
        (cubicLogisticTurns ψ t n T k) l p)
      (forwardWord (cubicLogisticTurns φ s m R h) (cubicLogisticTurns ψ t n T k) l q) :=
  exists_separating_forwardWord (continuous_cubicLogisticTurns hcφ s m R h)
    (continuous_cubicLogisticTurns hcψ t n T k)
    (injOn_cubicLogisticTurns hiφ (ne_zero_of_abs_eq_one hs) (by omega) hh.ne')
    (injOn_cubicLogisticTurns hiψ (ne_zero_of_abs_eq_one ht) (by omega) hk.ne')
    (smallTurns_cubicLogisticTurns hs hm R h) (smallTurns_cubicLogisticTurns ht hn T k) hpq B

end TDCSG.Smoothing
