/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerBasic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Convergence of polynomial sums along a power orbit
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Filter Polynomial
open scoped Topology

variable {A : Type*} [NormedField A] [Algebra ℚ A] {b : ℕ} {r : ℚ[X]}

/-- The sum of polynomial samples at successive iterates of the power map. -/
def weighted (b : ℕ) (r : ℚ[X]) (t : A) : A :=
  ∑' j : ℕ, aeval (t ^ b ^ j) r

/-- An orbit starting in the open real unit interval stays there. -/
theorem powerOrbit_mem {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hb : 2 ≤ b) (k : ℕ) :
    t ^ b ^ k ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨pow_pos ht.1 _, pow_lt_one₀ ht.1.le ht.2 (pow_ne_zero _ (by omega))⟩

/-- The power orbit tends to zero in the open real unit interval. -/
theorem tendsto_powerOrbit {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hb : 2 ≤ b) :
    Tendsto (fun k : ℕ ↦ t ^ b ^ k) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by omega))

/-- Evaluating the partial-sum polynomial gives the finite prefix of the series. -/
theorem aeval_partialSum (b : ℕ) (r : ℚ[X]) (L : ℕ) (t : A) :
    aeval t (partialSum b r L) = ∑ j ∈ Finset.range L, aeval (t ^ b ^ j) r := by
  simp only [partialSum, map_sum, aeval_comp, map_pow, aeval_X]

variable [ProperSpace A]

/-- A single geometric majorant works on every closed ball of radius at most one. -/
theorem exists_sample_bound (hb : 2 ≤ b) (hr : r.coeff 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ρ : ℝ⦄, ρ ≤ 1 → ∀ ⦃t : A⦄, ‖t‖ ≤ ρ → ∀ j : ℕ,
      ‖aeval (t ^ b ^ j) r‖ ≤ C * ρ ^ (j + 1) := by
  obtain ⟨s, hs⟩ := X_dvd_iff.mpr hr
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : A) 1).exists_bound_of_continuousOn
    s.continuous_aeval.continuousOn
  refine ⟨|M| + 1, by positivity, fun ρ hρ t ht j ↦ ?_⟩
  have hρ₀ := (norm_nonneg t).trans ht
  have hp : ‖t ^ b ^ j‖ ≤ ρ ^ b ^ j :=
    (norm_pow_le t _).trans (pow_le_pow_left₀ (norm_nonneg _) ht _)
  have hball : t ^ b ^ j ∈ Metric.closedBall (0 : A) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hp.trans (pow_le_one₀ hρ₀ hρ)
  calc
    ‖aeval (t ^ b ^ j) r‖ ≤ ‖t ^ b ^ j‖ * ‖aeval (t ^ b ^ j) s‖ := by
      rw [hs, map_mul, aeval_X]
      exact norm_mul_le _ _
    _ ≤ ρ ^ b ^ j * (|M| + 1) :=
      mul_le_mul hp ((hM _ hball).trans (by linarith [le_abs_self M]))
        (norm_nonneg _) (pow_nonneg hρ₀ _)
    _ ≤ (|M| + 1) * ρ ^ (j + 1) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ₀ hρ (Nat.lt_pow_self (show 1 < b by omega))) (by positivity)

private theorem hasSum_majorant {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (C : ℝ) :
    HasSum (fun j : ℕ ↦ C * ρ ^ (j + 1)) (C * (ρ / (1 - ρ))) := by
  simpa only [pow_succ', div_eq_mul_inv] using
    ((hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left ρ).mul_left C

/-- The series converges absolutely in the open unit ball. -/
theorem summable_norm_weighted (hb : 2 ≤ b) (hr : r.coeff 0 = 0) {t : A} (ht : ‖t‖ < 1) :
    Summable (fun j : ℕ ↦ ‖aeval (t ^ b ^ j) r‖) := by
  obtain ⟨C, _, hC⟩ := exists_sample_bound (A := A) hb hr
  exact (hasSum_majorant (norm_nonneg t) ht C).summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (hC ht.le le_rfl)

/-- The series sums to the value of `weighted` in the open unit ball. -/
theorem hasSum_weighted (hb : 2 ≤ b) (hr : r.coeff 0 = 0) {t : A} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℕ ↦ aeval (t ^ b ^ j) r) (weighted b r t) :=
  (summable_norm_weighted hb hr ht).of_norm.hasSum

/-- On the half unit ball the value is bounded by a fixed multiple of the norm. -/
theorem exists_norm_weighted_le (hb : 2 ≤ b) (hr : r.coeff 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃t : A⦄, ‖t‖ ≤ 1 / 2 →
      ‖weighted b r t‖ ≤ C * ‖t‖ := by
  obtain ⟨C, hC₀, hC⟩ := exists_sample_bound (A := A) hb hr
  refine ⟨2 * C, by positivity, fun t ht ↦ ?_⟩
  have h₁ : ‖t‖ < 1 := ht.trans_lt (by norm_num)
  have hg := hasSum_majorant (norm_nonneg t) h₁ C
  have hs := summable_norm_weighted hb hr h₁
  calc
    ‖weighted b r t‖ ≤ ∑' j : ℕ, ‖aeval (t ^ b ^ j) r‖ := norm_tsum_le_tsum_norm hs
    _ ≤ C * (‖t‖ / (1 - ‖t‖)) := hg.tsum_eq ▸ hs.tsum_le_tsum (hC h₁.le le_rfl) hg.summable
    _ ≤ 2 * C * ‖t‖ := by
      rw [mul_comm (2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr h₁)).mpr ?_) hC₀.le
      nlinarith [mul_nonneg (norm_nonneg t) (show 0 ≤ 1 / 2 - ‖t‖ by linarith)]

/-- Removing a finite prefix is equivalent to starting at the corresponding orbit point. -/
theorem trail_weighted (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    trail b r t (weighted b r t) k = weighted b r (t ^ b ^ k) := by
  have hnorm : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → ‖u‖ < 1 := by
    intro u hu
    rw [Real.norm_of_nonneg hu.1.le]
    exact hu.2
  have hs : HasSum (fun j : ℕ ↦ aeval (t ^ b ^ (j + k)) r)
      (trail b r t (weighted b r t) k) :=
    (hasSum_nat_add_iff' (f := fun j : ℕ ↦ aeval (t ^ b ^ j) r) k).mpr
      (hasSum_weighted hb hr (hnorm ht))
  have htail := hasSum_weighted hb hr (hnorm (powerOrbit_mem ht hb k))
  refine hs.unique (htail.congr_fun fun j ↦ ?_)
  rw [Nat.add_comm j k, pow_add, pow_mul]

end TDCSG.Continuation.Mahler
