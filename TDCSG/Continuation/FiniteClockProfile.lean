/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Calibrating a single cut

The hyperbolic profile has value one at zero and tends to zero at infinity.
Two calibrated readings at a positive argument and its double recover the
two frequencies, including a zero numerator frequency.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace TDCSG.Continuation.FiniteClock

noncomputable section

/-- The real single-cut profile, with denominator frequency `A` and
reflected numerator frequency `B`. -/
def profile (A B x : ℝ) : ℝ := cosh (B * x) / cosh (A * x)

variable {A B C D p : ℝ}

/-- Normalize both coshes by the leading exponential of the denominator. -/
theorem profile_eq (A B x : ℝ) :
    profile A B x = (exp ((B - A) * x) + exp ((-B - A) * x)) /
      (1 + exp ((-2 * A) * x)) := by
  rw [profile, cosh_eq, cosh_eq, show -2 * A = -A - A by ring]
  simp only [sub_mul, neg_mul, exp_sub]
  field_simp

theorem tendsto_profile (hb : 0 ≤ B) (ha : B < A) :
    Tendsto (profile A B) atTop (𝓝 0) := by
  have vanish (r : ℝ) (hr : r < 0) : Tendsto (fun x ↦ exp (r * x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul, neg_neg] using
      tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (neg_pos.mpr hr))
  have h := ((vanish (B - A) (by linarith)).add (vanish (-B - A) (by linarith))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (vanish (-2 * A) (by linarith))) (by norm_num)
  simp only [zero_add, zero_div] at h
  rw [funext (profile_eq A B)]
  exact h

private theorem double (A x : ℝ) : cosh (A * (2 * x)) = 2 * cosh (A * x) ^ 2 - 1 := by
  rw [mul_left_comm, cosh_two_mul]
  linarith [cosh_sq_sub_sinh_sq (A * x)]

/-- Explicit double-angle inverse. The denominator is positive even at the midpoint. -/
theorem denominator_sq (hb : 0 ≤ B) (ha : B < A) (hp : 0 < p) :
    let r := profile A B p
    let s := profile A B (2 * p)
    0 < r ^ 2 - s ∧ cosh (A * p) ^ 2 = (1 - s) / (2 * (r ^ 2 - s)) := by
  intro r s
  have hs : s < 1 := by
    apply (div_lt_one (cosh_pos _)).mpr
    exact cosh_strictMonoOn (mul_nonneg hb (by positivity))
      (mul_nonneg (hb.trans ha.le) (by positivity)) (mul_lt_mul_of_pos_right ha (by positivity))
  have hr : r * cosh (A * p) = cosh (B * p) := div_mul_cancel₀ _ (cosh_pos _).ne'
  have he : s * cosh (A * (2 * p)) = cosh (B * (2 * p)) :=
    div_mul_cancel₀ _ (cosh_pos _).ne'
  rw [double, double, ← hr] at he
  have h : 2 * (r ^ 2 - s) * cosh (A * p) ^ 2 = 1 - s := by linarith
  have hpos : 0 < r ^ 2 - s := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (show 2 * (r ^ 2 - s) ≤ 0 by linarith)
      (sq_nonneg (cosh (A * p)))]
  exact ⟨hpos, (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans h)⟩

/-- The two calibrated readings recover both parameters. -/
theorem calibrated (hb : 0 ≤ B) (ha : B < A) (hd : 0 ≤ D) (hc : D < C) (hp : 0 < p)
    (h₁ : profile A B p = profile C D p) (h₂ : profile A B (2 * p) = profile C D (2 * p)) :
    A = C ∧ B = D := by
  have hsq : cosh (A * p) ^ 2 = cosh (C * p) ^ 2 := by
    rw [(denominator_sq hb ha hp).2, (denominator_sq hd hc hp).2, h₁, h₂]
  have hx : cosh (A * p) = cosh (C * p) :=
    (sq_eq_sq₀ (cosh_pos _).le (cosh_pos _).le).mp hsq
  have inj {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : cosh (u * p) = cosh (v * p)) : u = v :=
    mul_right_cancel₀ hp.ne' (cosh_strictMonoOn.injOn
      (mul_nonneg hu hp.le) (mul_nonneg hv hp.le) h)
  rw [profile, profile, hx, div_left_inj₀ (cosh_pos _).ne'] at h₁
  exact ⟨inj (hb.trans ha.le) (hd.trans hc.le) hx, inj hb hd h₁⟩

/-- Equality at every argument determines both calibrations and both frequencies.
Only one gain must be assumed nonzero. -/
theorem identify {u g v h : ℝ} (hb : 0 ≤ B) (ha : B < A) (hd : 0 ≤ D) (hc : D < C)
    (hg : g ≠ 0) (he : ∀ x, u + g * profile A B x = v + h * profile C D x) :
    u = v ∧ g = h ∧ A = C ∧ B = D := by
  have hoff : u = v := by
    have ht := tendsto_nhds_unique
      (((tendsto_profile hb ha).const_mul g).const_add u)
      ((((tendsto_profile hd hc).const_mul h).const_add v).congr (fun x ↦ (he x).symm))
    simpa using ht
  subst v
  have hgain : g = h := by simpa [profile] using he 0
  subst h
  have he' (x) := mul_left_cancel₀ hg (add_left_cancel (he x))
  exact ⟨rfl, rfl, calibrated hb ha hd hc zero_lt_one (he' _) (he' _)⟩

end

end TDCSG.Continuation.FiniteClock
