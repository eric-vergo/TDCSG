/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalTensorOptimal

/-!
# Real disk markings, quarter turns and arithmetic coefficients
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

variable {m : ℕ} {p : ℂ[X]} {R a b u : ℝ}

/-- Arithmetic coefficients of the alternating periodic table. -/
def entry (p : ℂ[X]) (m n : ℕ) : ℂ := (-1) ^ (n / m) * p.coeff (n % m)

/-- The output is the convergent series with the prescribed first
block and alternating copies of it. -/
theorem hasSum_target (hp : p.natDegree < m) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ entry p m n * x ^ n) (target p m x) := by
  have hm := Nat.zero_lt_of_lt hp
  let : NeZero m := ⟨hm.ne'⟩
  have h : ‖-(x ^ m)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx hm.ne'
  have hg := hasSum_geometric_of_norm_lt_one h
  have hp' : HasSum (fun i : Fin m ↦ p.coeff i * x ^ (i : ℕ)) (p.eval x) := by
    rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
    exact hasSum_fintype _
  have hs := hg.mul hp' (summable_mul_of_summable_norm hg.summable.norm hp'.summable.norm)
  rw [sub_neg_eq_add, mul_comm, ← div_eq_mul_inv] at hs
  apply ((Nat.divModEquiv m).hasSum_iff.mpr hs).congr_fun
  intro n
  simp only [Function.comp_apply, Nat.divModEquiv_apply, Fin.val_ofNat, entry]
  rw [show -(x ^ m) = -1 * x ^ m by simp, mul_pow, ← pow_mul]
  rw [show x ^ n = x ^ (m * (n / m)) * x ^ (n % m) by rw [← pow_add, Nat.div_add_mod]]
  ring

/-- An odd-period normalized row, such as a nonprincipal character
at an odd prime, cannot be an alternating block of this type. -/
theorem no_odd_period {N : ℕ} (hm : 0 < m) (hN : Odd N) (hp : entry p m 1 ≠ 0)
    (c : ℕ → ℂ) (hc : Function.Periodic c N) :
    ¬ ∀ n : ℕ, 0 < n → entry p m n = c n := by
  intro h
  have he : entry p m (1 + N * m) = entry p m 1 := by
    rw [h _ (by positivity), h 1 one_pos]
    simpa [mul_comm] using hc.nat_mul m 1
  have hs : entry p m (1 + N * m) = -entry p m 1 := by
    rw [entry, entry, Nat.add_mul_div_right _ _ hm, Nat.add_mul_mod_self_right, pow_add,
      hN.neg_one_pow]
    ring
  exact hp (by linear_combination ((1 : ℂ) / 2) * (hs - he))

/-- The meromorphic expression along a chosen ray, with signed
amplitude divided out. -/
def ray (R a : ℝ) (z : ℂ) : ℂ := fermi (Complex.exp (-a * (z ^ 2 - (R : ℂ) ^ 2)))

/-- Complementary odds scale at a quarter turn. -/
def gain (R a : ℝ) : ℝ := Real.exp (-2 * R ^ 2 * a)

theorem gain_mem (hR : 0 < R) (ha : 0 < a) : gain R a ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by
    have : 0 < R ^ 2 * a := by positivity
    linarith)⟩

theorem ray_real (R a r : ℝ) :
    ray R a r = (Smoothing.logisticTurns (· ^ 2) 1 1 R a⁻¹ r : ℂ) := by
  rw [← fermi_logistic, ray, Complex.ofReal_exp]
  push_cast
  rw [div_inv_eq_mul, neg_mul, mul_comm]

/-- The same exterior point supplies both normalized positive readings.
Replace `d` by `-d` for the other centre. -/
theorem physical (c e : ℂ) (he : ‖e‖ = 1) (d R a u : ℝ)
    (h : d ^ 2 / 4 ≤ R ^ 2) (hu : 0 < u) :
    let r := dist (mark c e d R u) (c + e * (d / 2))
    R < r ∧ probe a 1 u = (Smoothing.logisticTurns (· ^ 2) 1 1 R a⁻¹ r : ℂ) := by
  intro r
  refine ⟨(ThermalCover.exterior c e he d R u h hu).1, ?_⟩
  have hr : r ^ 2 = R ^ 2 + u := mark_dist c e he d R u h hu
  rw [← fermi_logistic, hr, add_sub_cancel_left, div_inv_eq_mul]
  simp [probe, mul_comm]

/-- Rotating the ray coordinate through a quarter turn reverses the
sign of the squared coordinate. This is an extension of the ray
formula. The real distance is unchanged by rotation. -/
theorem quarter_ray (R a r : ℝ) :
    1 - ray R a (Complex.I * r) = probe a (gain R a) (r ^ 2 - R ^ 2) := by
  let v := a * (r ^ 2 + R ^ 2)
  have he : - (a : ℂ) * ((Complex.I * (r : ℂ)) ^ 2 - (R : ℂ) ^ 2) = v := by
    rw [mul_pow, Complex.I_sq]
    unfold v
    push_cast
    ring
  have he' : gain R a * Real.exp (-a * (r ^ 2 - R ^ 2)) = Real.exp (-v) := by
    rw [gain, ← Real.exp_add]
    unfold v
    congr 1
    ring
  rw [ray, he, probe, he', Real.exp_neg, ← Complex.ofReal_exp, fermi, fermi]
  norm_cast
  have : 0 < Real.exp v := Real.exp_pos _
  field_simp
  ring

/-- Both reverse readings of real disks, at any positive rates in
increasing order. The plain comparison is `plain_optimal`. -/
theorem disk_optimal {l d : ℕ} (h : Positive p (2 * l)) (hl : 0 < l)
    (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) (hd : d ≤ l + 1) :
    Bank a b (gain R a) (gain R b) d (signal p (2 * l)) ↔
      a = 1 ∧ b = (2 * l : ℕ) ∧ d = l + 1 :=
  quarter_optimal h hl ha hab (gain_mem hR ha)
    ⟨(gain_mem hR (ha.trans_le hab)).1.le, (gain_mem hR (ha.trans_le hab)).2⟩ hd

end

end TDCSG.Continuation.ThermalTensor
