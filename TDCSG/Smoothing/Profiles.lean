/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.Minimality

/-!
# Signed logistic profiles

The logistic transition can be applied to the radius or the squared radius.
The two twists may use different signs, orders, radii, and transition widths.
-/

@[expose] public section

open Set

namespace TDCSG.Smoothing

/-- Logistic activation of a signed `1 / n` turn in the radial coordinate `φ`. -/
noncomputable def logisticTurns (φ : ℝ → ℝ) (s : ℝ) (n : ℕ) (R h r : ℝ) : ℝ :=
  s / ((n : ℝ) * (1 + Real.exp ((φ r - φ R) / h)))

theorem continuous_logisticTurns {φ : ℝ → ℝ} {n : ℕ} (hφ : Continuous φ) (hn : n ≠ 0)
    (s R h : ℝ) : Continuous (logisticTurns φ s n R h) := by
  unfold logisticTurns
  refine continuous_const.div (continuous_const.mul (continuous_const.add
    (Real.continuous_exp.comp ((hφ.sub continuous_const).div_const h)))) fun r ↦ ?_
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (by positivity)

theorem injOn_logisticTurns {φ : ℝ → ℝ} {s R h : ℝ} {n : ℕ} (hφ : InjOn φ (Ioi 0))
    (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0) : InjOn (logisticTurns φ s n R h) (Ioi 0) := by
  intro a ha b hb hab
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hden (r : ℝ) : (n : ℝ) * (1 + Real.exp ((φ r - φ R) / h)) ≠ 0 :=
    mul_ne_zero hn' (by positivity)
  have he := (div_eq_div_iff (hden a) (hden b)).mp hab
  apply hφ ha hb
  exact sub_left_inj.mp ((div_left_inj₀ hh).mp (Real.exp_injective
    (add_left_cancel (mul_left_cancel₀ hn' (mul_left_cancel₀ hs he).symm))))

theorem smallTurns_logisticTurns {φ : ℝ → ℝ} {s : ℝ} {n : ℕ} (hs : |s| = 1) (hn : 2 ≤ n)
    (R h : ℝ) : SmallTurns (logisticTurns φ s n R h) := by
  intro r _
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by positivity
  have hlt : (2 : ℝ) < n * (1 + Real.exp ((φ r - φ R) / h)) :=
    htwo.trans_lt <| by
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left (lt_add_of_pos_right 1 (Real.exp_pos _)) hn'
  have hpos := zero_lt_two.trans hlt
  rw [logisticTurns, abs_div, hs, abs_of_pos hpos]
  exact ⟨by positivity, (div_lt_iff₀ hpos).mpr (by linarith)⟩

/-- Signed logistic twists have dense forward orbits in continuous injective radial coordinates. -/
theorem dense_forwardOrbit_logisticTurns {φ ψ : ℝ → ℝ} {s t R T h k : ℝ} {m n : ℕ}
    (p : ℂ) (hcφ : Continuous φ) (hcψ : Continuous ψ) (hiφ : InjOn φ (Ioi 0))
    (hiψ : InjOn ψ (Ioi 0)) (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hh : 0 < h) (hk : 0 < k) :
    Dense (forwardOrbit (logisticTurns φ s m R h) (logisticTurns ψ t n T k) p) := by
  have hmn : m ≠ 0 := by omega
  have hnn : n ≠ 0 := by omega
  have hsn : s ≠ 0 := abs_pos.mp (by rw [hs]; exact zero_lt_one)
  have htn : t ≠ 0 := abs_pos.mp (by rw [ht]; exact zero_lt_one)
  exact dense_forwardOrbit p (continuous_logisticTurns hcφ hmn s R h)
    (continuous_logisticTurns hcψ hnn t T k) (injOn_logisticTurns hiφ hsn hmn hh.ne')
    (injOn_logisticTurns hiψ htn hnn hk.ne') (smallTurns_logisticTurns hs hm R h)
    (smallTurns_logisticTurns ht hn T k)

/-- Signed logistic twists of squared radius have dense forward orbits. -/
theorem dense_forwardOrbit_logistic_sq_radius {s t R T h k : ℝ} {m n : ℕ} (p : ℂ)
    (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k) :
    Dense (forwardOrbit (logisticTurns (· ^ 2) s m R h) (logisticTurns (· ^ 2) t n T k) p) := by
  have hi : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi 0) := by
    intro a ha b hb hab
    exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp hab
  exact dense_forwardOrbit_logisticTurns p (continuous_id.pow 2) (continuous_id.pow 2)
    hi hi hs ht hm hn hh hk

/-- Signed logistic twists of radius with independent parameters have dense forward orbits. -/
theorem dense_forwardOrbit_logistic_radius {s t R T h k : ℝ} {m n : ℕ} (p : ℂ)
    (hs : |s| = 1) (ht : |t| = 1) (hm : 2 ≤ m) (hn : 2 ≤ n) (hh : 0 < h) (hk : 0 < k) :
    Dense (forwardOrbit (logisticTurns id s m R h) (logisticTurns id t n T k) p) :=
  dense_forwardOrbit_logisticTurns p continuous_id continuous_id Function.injective_id.injOn
    Function.injective_id.injOn hs ht hm hn hh hk

end TDCSG.Smoothing
