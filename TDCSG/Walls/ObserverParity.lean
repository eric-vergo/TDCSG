/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Observer

/-!
# Parity stability for offset labels

A fixed offset from an iterated weight-zero label gives a switch inequality whose
truth eventually depends only on the parity of the stage.
-/

@[expose] public section

open Filter
open scoped goldenRatio Topology

namespace TDCSG.Five.Label

/-- A fixed constant can decide an integral Fibonacci inequality only when the
two growing coefficients vanish, or before the sign stabilizes. -/
theorem eventually_affine_fib_iff (u v w : ℤ) (h : ℕ) :
    ∀ᶠ k : ℕ in atTop, Nat.fib k * u + Nat.fib (k + 1) * v + w ≤ 0 ↔
      Nat.fib (k + h) * u + Nat.fib (k + h + 1) * v + w ≤ 0 := by
  by_cases hz : u = 0 ∧ v = 0
  · simp [hz.1, hz.2]
  have hn : (u : ℝ) + φ * v ≠ 0 := by
    intro he
    by_cases hv : v = 0
    · exact hz ⟨by simpa [hv] using he, hv⟩
    apply Real.goldenRatio_irrational.ne_rat (-(u : ℚ) / v)
    push_cast
    exact (eq_div_iff (by exact_mod_cast hv : (v : ℝ) ≠ 0)).mpr (by linarith)
  have hf : Tendsto (fun k ↦ (Nat.fib k : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp (show Tendsto Nat.fib atTop atTop from ?_)
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (max n 5)] with k hk
    exact (le_max_left n 5).trans (hk.trans (Nat.le_fib_self ((le_max_right _ _).trans hk)))
  let f (k : ℕ) := (u : ℝ) + (Nat.fib (k + 1) : ℝ) / Nat.fib k * v + (w : ℝ) / Nat.fib k
  have ht : Tendsto f atTop (𝓝 (u + φ * (v : ℝ))) := by
    simpa only [add_zero] using
      ((tendsto_fib_succ_div_fib_atTop.mul_const (v : ℝ)).const_add (u : ℝ)).add
        ((tendsto_const_nhds (x := (w : ℝ))).div_atTop hf)
  have hs : ∀ᶠ k in atTop, f k ≤ 0 ↔ (u : ℝ) + φ * v ≤ 0 := by
    rcases hn.lt_or_gt with h | h
    · filter_upwards [ht.eventually (gt_mem_nhds h)] with k hk
      exact iff_of_true (le_of_lt hk) h.le
    · filter_upwards [ht.eventually (lt_mem_nhds h)] with k hk
      exact iff_of_false (not_le.mpr hk) (not_le.mpr h)
  have he (k : ℕ) (hk : 0 < k) :
      Nat.fib k * u + Nat.fib (k + 1) * v + w ≤ 0 ↔ f k ≤ 0 := by
    have hd : 0 < (Nat.fib k : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hk
    rw [← mul_le_mul_iff_right₀ hd, mul_zero, show (Nat.fib k : ℝ) * f k =
      Nat.fib k * (u : ℝ) + Nat.fib (k + 1) * (v : ℝ) + (w : ℝ) by unfold f; field_simp]
    norm_cast
  filter_upwards [hs, (tendsto_add_atTop_nat h).eventually hs, eventually_gt_atTop 0]
    with k hk hl hk'
  exact (he k hk').trans (hk.trans (hl.symm.trans (he _ (by omega)).symm))

private def signedUnit (b : Bool) : ℤ := if b then 1 else -1

private def signedSum (s : Fin 5 → Bool) (x : Label) : ℤ :=
  ∑ i, signedUnit (s i) * x i

private theorem length_iff_signed (x : Label) (q r : ℕ) :
    q * switchLength x ≤ r ↔ ∀ s, (q : ℤ) * signedSum s x ≤ r := by
  rw [← Int.ofNat_le, Nat.cast_mul, switchLength, Nat.cast_sum]
  simp only [Int.natCast_natAbs]
  constructor
  · intro h s
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (Int.natCast_nonneg q)) h
    cases s i <;> simp [signedUnit, le_abs_self, neg_le_abs]
  · intro h
    convert h (fun i ↦ decide (0 ≤ x i)) using 2
    congr 1
    funext i
    by_cases hi : 0 ≤ x i
    · simp [signedUnit, hi, abs_of_nonneg]
    · simp [signedUnit, hi, abs_of_neg (lt_of_not_ge hi)]

private theorem signedSum_iterate (b : Label) {a : Label} (hw : weight a = 0)
    (s : Fin 5 → Bool) (k : ℕ) :
    signedSum s (goldenStep^[k + 1] a + b) = (-1 : ℤ) ^ (k + 1) *
      (Nat.fib k * signedSum s a - Nat.fib (k + 1) * signedSum s (goldenStep a)) +
        signedSum s b := by
  simp only [signedSum, Pi.add_apply, goldenStep_iterate_succ_apply k hw, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem eventually_signed_offset (p q h : ℕ) (hh : Even h) (b : Label)
    {a : Label} (hw : weight a = 0) (s : Fin 5 → Bool) :
    ∀ᶠ k : ℕ in atTop,
      (q : ℤ) * signedSum s (goldenStep^[k + 1] a + b) ≤ ↑(2 * p * Nat.fib (k + 1 + 2)) ↔
      (q : ℤ) * signedSum s (goldenStep^[k + h + 1] a + b) ≤
        ↑(2 * p * Nat.fib (k + h + 1 + 2)) := by
  let u (e : ℤ) := (q : ℤ) * e * signedSum s a - 2 * p
  let v (e : ℤ) := -(q : ℤ) * e * signedSum s (goldenStep a) - 4 * p
  let w := (q : ℤ) * signedSum s b
  have he (k : ℕ) :
      (q : ℤ) * signedSum s (goldenStep^[k + 1] a + b) ≤ ↑(2 * p * Nat.fib (k + 1 + 2)) ↔
      Nat.fib k * u ((-1) ^ (k + 1)) + Nat.fib (k + 1) * v ((-1) ^ (k + 1)) + w ≤ 0 := by
    rw [signedSum_iterate b hw, Nat.fib_add_two, show k + 1 + 1 = k + 2 by omega,
      Nat.fib_add_two, ← sub_nonpos]
    push_cast
    unfold u v w
    ring_nf
  filter_upwards [eventually_affine_fib_iff (u 1) (v 1) w h,
    eventually_affine_fib_iff (u (-1)) (v (-1)) w h] with k hpos hneg
  have hpow : (-1 : ℤ) ^ (k + h + 1) = (-1) ^ (k + 1) := by
    rw [show k + h + 1 = k + 1 + h by omega, pow_add, hh.neg_one_pow, mul_one]
  rw [he, he, hpow]
  rcases Nat.even_or_odd (k + 1) with h | h
  · rw [h.neg_one_pow]
    exact hpos
  · rw [h.neg_one_pow]
    exact hneg

/-- A fixed offset preserves eventual agreement across every even shift. -/
theorem eventually_offset_length_iff (p q h : ℕ) (hh : Even h) (b : Label)
    {a : Label} (hw : weight a = 0) :
    ∀ᶠ k : ℕ in atTop, q * switchLength (goldenStep^[k] a + b) ≤ 2 * p * Nat.fib (k + 2) ↔
      q * switchLength (goldenStep^[k + h] a + b) ≤ 2 * p * Nat.fib (k + h + 2) := by
  have hs := eventually_all.mpr (eventually_signed_offset p q h hh b hw)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Nat.succ_eq_add_one, show k + 1 + h = k + h + 1 by omega,
    length_iff_signed, length_iff_signed]
  exact forall_congr' (hN k (by omega))

end TDCSG.Five.Label

end
