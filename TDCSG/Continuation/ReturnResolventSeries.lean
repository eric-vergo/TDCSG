/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReturnResolvent
public import TDCSG.Continuation.PeriodicSeries
public import Mathlib.Analysis.Matrix.Normed

/-!
# From the finite return series to a periodic Dirichlet germ

The geometric matrix series counts marked records, while the periodic
series is read in the new variable. The Dirichlet series uses the
coefficients of the latter.
-/

@[expose] public section

open Matrix Finset Filter Topology TDCSG.Physics.RadialScan TDCSG.Physics.DyadicReturn
open scoped Matrix.Norms.Operator

namespace TDCSG.Continuation.ReturnResolvent

open PeriodicSeries

noncomputable section

variable {n a m : ℕ} {w v : ℂ}

/-- The geometric series for the actual weighted, closed, side-decorated records. -/
theorem hasSum_reading (n a : ℕ) (h : ‖parameter w • edge ℂ n ^ 2‖ < 1) :
    HasSum (fun p : ℕ ↦ recordMoment (cutWeight n a) (2 * p) * parameter w ^ p)
      ((reading n a w - 1) / 4) := by
  have hm := hasSum_geom_series_inverse _ h
  rw [← Matrix.nonsing_inv_eq_ringInverse] at hm
  have hs := hasSum_sum (s := univ) (fun i _ ↦ (Pi.hasSum.mp hm.matrix_diag i).mul_left
    (cutWeight n a i : ℂ))
  rw [reading, add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
  apply hs.congr_fun
  intro p
  rw [recordMoment_eq_sum, sum_mul]
  simp only [smul_pow, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, pow_mul]
  apply sum_congr rfl
  intro i _
  ring

/-- The rational function is the germ at `w = 1` of the even return series. -/
theorem eventually_hasSum_kernel (ha : a ≤ n + 1) :
    ∀ᶠ w : ℂ in 𝓝 1,
      HasSum (fun p : ℕ ↦ recordMoment (cutWeight n a) (2 * p) * parameter w ^ p)
        ((kernel (n + 1) a (w ^ 2) - 1) / 4) := by
  have hp : ContinuousAt parameter (1 : ℂ) := by
    unfold parameter
    fun_prop (disch := norm_num)
  have hn : ContinuousAt (fun w : ℂ ↦ ‖parameter w • edge ℂ n ^ 2‖) 1 := by fun_prop
  have hd : ContinuousAt (fun w : ℂ ↦ 1 + (w ^ 2) ^ (n + 1)) 1 := by fun_prop
  filter_upwards [hn.eventually (gt_mem_nhds (a := (1 : ℝ)) (by simp [parameter])),
    hd.eventually_ne (y := (0 : ℂ)) (by norm_num),
    (continuousAt_id (x := (1 : ℂ))).eventually_ne (by norm_num : (1 : ℂ) ≠ -1)]
    with w hw h₁ h₃
  change w ≠ -1 at h₃
  rw [← reading_eq ha (w := w) (by simpa using sub_ne_zero.mpr h₃) h₁]
  exact hasSum_reading n a hw

/-- The Cayley substitution gives the return series in its half-step variable. -/
theorem eventually_hasSum_even (ha : a ≤ n + 1) :
    ∀ᶠ z : ℂ in 𝓝 0,
      HasSum (fun p : ℕ ↦ recordMoment (cutWeight n a) (2 * p) * z ^ (2 * p))
        ((kernel (n + 1) a (((1 + Complex.I * z) / (1 - Complex.I * z)) ^ 2) - 1) / 4) := by
  let f (z : ℂ) := (1 + Complex.I * z) / (1 - Complex.I * z)
  have hf : Tendsto f (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt f 0 := by unfold f; fun_prop (disch := simp)
    simpa [f] using h.tendsto
  have hd : ContinuousAt (fun z : ℂ ↦ 1 - Complex.I * z) 0 := by fun_prop
  filter_upwards [hf.eventually (eventually_hasSum_kernel ha),
    hd.eventually_ne (y := 0) (by simp)] with z hz h
  have hp : parameter (f z) = z ^ 2 := by
    have h₁ : f z + 1 = 2 / (1 - Complex.I * z) := by unfold f; field_simp; ring
    have h₂ : (f z - 1) / (f z + 1) = Complex.I * z := by rw [h₁]; unfold f; field_simp; ring
    rw [parameter, h₂, mul_pow, Complex.I_sq, neg_one_mul, neg_neg]
  simp only [hp, ← pow_mul] at hz
  exact hz

theorem one_sub_pow_ne_zero {k : ℕ} (hk : k ≠ 0) (hv : ‖v‖ < 1) :
    1 - v ^ k ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h : ‖v ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hv hk
  rw [← he, norm_one] at h
  exact lt_irrefl _ h

/-- The ordinary generating function of a periodic coefficient table. -/
theorem hasSum_table {c : ℕ → ℂ} (hm : 0 < m) (hc : Function.Periodic c m)
    (hv : ‖v‖ < 1) :
    HasSum (fun k : ℕ ↦ c k * v ^ k) ((∑ k ∈ range m, c k * v ^ k) / (1 - v ^ m)) := by
  obtain ⟨C, _, hC⟩ := periodic_bound hm hc
  have hs : Summable (fun k : ℕ ↦ c k * v ^ k) := by
    refine ((summable_geometric_of_lt_one (norm_nonneg v) hv).mul_left C).of_norm_bounded ?_
    intro k
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC k) (by positivity)
  have hd := one_sub_pow_ne_zero hm.ne' hv
  have hh := hs.sum_add_tsum_nat_add m
  simp only [hc _, pow_add, ← mul_assoc, tsum_mul_right] at hh
  convert hs.hasSum using 1
  rw [div_eq_iff hd]
  linear_combination hh

/-- The signs of the character of discriminant minus eight. -/
def modEight (k : ℕ) : ℂ :=
  if k % 8 = 1 ∨ k % 8 = 3 then 1 else if k % 8 = 5 ∨ k % 8 = 7 then -1 else 0

theorem modEight_periodic : Function.Periodic modEight 8 := by
  intro k
  simp [modEight]

@[simp] theorem modEight_one : modEight 1 = 1 := by norm_num [modEight]

theorem modEight_mul (i j : ℕ) : modEight (i * j) = modEight i * modEight j := by
  let b (k : ℕ) : ℤ :=
    if k % 8 = 1 ∨ k % 8 = 3 then 1 else if k % 8 = 5 ∨ k % 8 = 7 then -1 else 0
  have hb : ∀ r s : Fin 8, b (r.val * s.val) = b r.val * b s.val := by decide
  have h (k : ℕ) : modEight k = (b k : ℂ) := by
    unfold modEight b
    split_ifs <;> simp
  rw [h, h, h, ← Int.cast_mul]
  have ht := hb ⟨i % 8, Nat.mod_lt _ (by decide)⟩ ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  simpa only [b, ← Nat.mul_mod, Nat.mod_mod] using congrArg (Int.cast (R := ℂ)) ht

theorem modEight_mean : mean 8 modEight = 0 := by
  norm_num [mean, sum_range_succ, modEight]

theorem modEight_numerator (v : ℂ) :
    (∑ k ∈ range 8, modEight k * v ^ k) = (v + v ^ 3) * (1 - v ^ 4) := by
  norm_num [sum_range_succ, modEight]
  ring

/-- At the unshifted quarter cut the very same table gives the power series
of the finite inverse, the ordinary Dirichlet series and its terminal germ. -/
theorem quarter_cut {x y : ℂ} (γ : Path x y) (hx : 1 < x.re)
    (hv : ‖w ^ 2‖ < 1) :
    HasSum (fun k : ℕ ↦ modEight k * (w ^ 2) ^ k) (reading 3 1 w) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun k : ℕ ↦ modEight (k + 1) / ((k : ℂ) + 1) ^ s) (extension 8 modEight s)) ∧
    AnalyticPath.Lift γ (series 0 modEight) (extension 8 modEight) := by
  refine ⟨?_, fun _ ↦ hasSum_extension (by decide) modEight_periodic,
    lift_series (by decide) modEight_periodic hx (.inl modEight_mean)⟩
  have hd := one_sub_pow_ne_zero (k := 8) (by decide) hv
  have hfac : 1 - (w ^ 2) ^ 8 = (1 - (w ^ 2) ^ 4) * (1 + (w ^ 2) ^ 4) := by ring
  rw [hfac] at hd
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hd
  have hp : w + 1 ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h] at hv
    norm_num at hv
  have hs := hasSum_table (by decide) modEight_periodic hv
  rw [modEight_numerator, hfac, mul_comm _ (1 - (w ^ 2) ^ 4), mul_div_mul_left _ _ h₁] at hs
  rw [reading_eq (by decide) hp h₂]
  simpa [kernel] using hs

end

end TDCSG.Continuation.ReturnResolvent
