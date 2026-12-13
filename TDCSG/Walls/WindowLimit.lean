/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import TDCSG.Walls.SwitchMinimum
public import TDCSG.Walls.WindowGauge

/-!
# Stabilization of the switch inequality

For each weight-zero label a, the inequality L(T^k a) ≤ 2 ⌊p F_{k+2}/q⌋ eventually
agrees with q labelGauge a ≤ 2 p (2 + (φ − 1)), including on the boundary.
-/

@[expose] public section

open Filter
open scoped goldenRatio Topology

namespace TDCSG.Five.Label

/-- An integral affine inequality cannot change truth value at an irrational point. -/
private theorem affine_stable (u v : ℤ) :
    ∀ᶠ t : ℝ in 𝓝 (φ - 1), t * u ≤ v ↔ (φ - 1) * u ≤ v := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : (φ - 1) * (u : ℝ) ≠ v := by
    intro h
    apply Real.goldenRatio_irrational.ne_rat ((v : ℚ) / u + 1)
    push_cast
    exact sub_eq_iff_eq_add.mp ((eq_div_iff (by exact_mod_cast hu : (u : ℝ) ≠ 0)).mpr h)
  have hc : Tendsto (fun t : ℝ ↦ t * u) (𝓝 (φ - 1)) (𝓝 ((φ - 1) * u)) :=
    tendsto_id.mul_const _
  rcases hn.lt_or_gt with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with t ht
    exact iff_of_true (le_of_lt ht) h.le
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht
    exact iff_of_false (not_le.mpr ht) (not_le.mpr h)

private def sign (b : Bool) : ℤ := if b then 1 else -1

private theorem abs_sum_le_iff (x : Fin 5 → ℝ) (r : ℝ) :
    ∑ j, |x j| ≤ r ↔ ∀ s : Fin 5 → Bool, ∑ j, (sign (s j) : ℝ) * x j ≤ r := by
  constructor
  · intro h s
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) h
    cases s i <;> simp [sign, le_abs_self, neg_le_abs]
  · intro h
    convert h (fun j ↦ decide (0 ≤ x j)) using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 ≤ x j
    · simp [sign, hj, abs_of_nonneg]
    · simp [sign, hj, abs_of_neg (lt_of_not_ge hj)]

private theorem gauge_stable (p q : ℕ) (hq : 0 < q) (a : Label) :
    ∀ᶠ t : ℝ in 𝓝 (φ - 1),
      (q : ℝ) * (∑ j, |t * (a j : ℝ) - (goldenStep a j : ℝ)|) ≤ 2 * p * (2 + t) ↔
        (q : ℝ) * labelGauge a ≤ 2 * p * (2 + (φ - 1)) := by
  let u (s : Fin 5 → Bool) := (q : ℤ) * (∑ j, sign (s j) * a j) - 2 * p
  let v (s : Fin 5 → Bool) := (q : ℤ) * (∑ j, sign (s j) * goldenStep a j) + 4 * p
  have he (t : ℝ) :
      (q : ℝ) * (∑ j, |t * (a j : ℝ) - (goldenStep a j : ℝ)|) ≤ 2 * p * (2 + t) ↔
        ∀ s : Fin 5 → Bool, t * u s ≤ v s := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    rw [← le_div_iff₀' hq', abs_sum_le_iff]
    apply forall_congr'
    intro s
    rw [le_div_iff₀' hq']
    simp only [u, v, Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_ofNat, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_left_comm t]
    constructor <;> intro h <;> linarith
  have hs : ∀ᶠ t : ℝ in 𝓝 (φ - 1), ∀ s, t * u s ≤ v s ↔ (φ - 1) * u s ≤ v s :=
    eventually_all.mpr fun s ↦ affine_stable _ _
  filter_upwards [hs] with t ht
  exact (he t).trans ((forall_congr' ht).trans (he _).symm)

/-- Iterating the golden step expresses each coordinate using consecutive Fibonacci numbers. -/
theorem goldenStep_iterate_succ_apply (k : ℕ) {a : Label} (hw : weight a = 0) (j : Fin 5) :
    goldenStep^[k + 1] a j = (-1 : ℤ) ^ (k + 1) *
      (Nat.fib k * a j - Nat.fib (k + 1) * goldenStep a j) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have h := congrFun (goldenStep_add_goldenStep hw) j
    rw [map_add, Pi.add_apply, goldenStep_apply (goldenStep a)] at h
    rw [Function.iterate_succ_apply', goldenStep_apply, ih, ih, pow_succ _ (k + 1),
      Nat.fib_add_two, Nat.cast_add]
    rw [goldenStep_apply a j] at h ⊢
    linear_combination -(-1 : ℤ) ^ (k + 1) * Nat.fib (k + 1) * h

private theorem length_at_ratio (k : ℕ) {a : Label} (hw : weight a = 0) :
    (switchLength (goldenStep^[k + 1] a) : ℝ) =
      (Nat.fib (k + 1) : ℝ) *
        ∑ j, |(Nat.fib k : ℝ) / Nat.fib (k + 1) * (a j : ℝ) - (goldenStep a j : ℝ)| := by
  have hf : 0 < (Nat.fib (k + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  rw [switchLength, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [goldenStep_iterate_succ_apply k hw, Int.natAbs_mul, Int.natAbs_pow]
  simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  rw [← abs_of_pos hf, ← abs_mul, abs_of_pos hf, mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hf.ne']
  rw [Nat.cast_natAbs]
  norm_cast

theorem weight_goldenStep_iterate (k : ℕ) {a : Label} (hw : weight a = 0) :
    weight (goldenStep^[k] a) = 0 := by
  induction k with
  | zero => exact hw
  | succ k ih => rw [Function.iterate_succ_apply', weight_goldenStep, ih, add_zero]

/-- A weight-zero label has even switch length. -/
theorem switchLength_even {a : Label} (hw : weight a = 0) : Even (switchLength a) := by
  have hs : Even (∑ i, ((a i).natAbs - a i : ℤ)) := by
    apply Finset.even_sum
    intro i _
    rw [Int.even_iff]
    omega
  rw [Finset.sum_sub_distrib, ← weight_apply a, hw, sub_zero, ← Nat.cast_sum] at hs
  exact_mod_cast hs

theorem switchLength_le_floor_iff (m q : ℕ) (hq : 0 < q) {a : Label} (hw : weight a = 0) :
    switchLength a ≤ 2 * (m / q) ↔ q * switchLength a ≤ 2 * m := by
  obtain ⟨n, hn⟩ := switchLength_even hw
  rw [hn, ← two_mul, Nat.mul_le_mul_left_iff (by decide : 0 < 2), Nat.le_div_iff_mul_le hq,
    mul_left_comm q, Nat.mul_le_mul_left_iff (by decide : 0 < 2), mul_comm n]

/-- Every fixed label settles on the correct side of the closed limiting window. -/
theorem eventually_rational_switchLength_iff (p q : ℕ) (hq : 0 < q) {a : Label}
    (hw : weight a = 0) :
    ∀ᶠ k : ℕ in atTop, switchLength (goldenStep^[k] a) ≤ 2 * (p * Nat.fib (k + 2) / q) ↔
      (q : ℝ) * labelGauge a ≤ 2 * p * (2 + (φ - 1)) := by
  have ht := tendsto_fib_div_fib_succ_atTop
  rw [show -ψ = φ - 1 by linarith [Real.goldenRatio_add_goldenConj]] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gauge_stable p q hq a))
  refine eventually_atTop.mpr ⟨N + 1, ?_⟩
  rintro (_ | k) hk
  · omega
  have hf : 0 < (Nat.fib (k + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have he : (2 : ℝ) * (p * (Nat.fib (k + 1 + 2) : ℝ)) =
      (Nat.fib (k + 1) : ℝ) * (2 * p * (2 + (Nat.fib k : ℝ) / Nat.fib (k + 1))) := by
    rw [Nat.fib_add_two, Nat.fib_add_two, Nat.cast_add, Nat.cast_add]
    field_simp
    ring
  rw [switchLength_le_floor_iff _ _ hq (weight_goldenStep_iterate _ hw), ← hN k (by omega),
    ← mul_le_mul_iff_right₀ hf, mul_left_comm _ (q : ℝ), ← length_at_ratio k hw, ← he]
  norm_cast

theorem eventually_switchLength_iff {a : Label} (hw : weight a = 0) :
    ∀ᶠ k : ℕ in atTop, switchLength (goldenStep^[k] a) ≤ 2 * Nat.fib (k + 2) ↔
      labelGauge a ≤ 2 * (2 + (φ - 1)) := by
  simpa using eventually_rational_switchLength_iff 1 1 (by decide) hw

end TDCSG.Five.Label

end
