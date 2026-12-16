/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterGrid

/-!
# A dyadic approximate inverse with finite propagation
-/

@[expose] public section

namespace TDCSG.Walls.TriangleFilter

open Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {P Q : Poly} {r s : ℕ}

theorem Inside.mono (hp : Inside P r) (h : r ≤ s) : Inside P s := by
  intro i hi
  have := hp hi
  simp only [box, mem_product, mem_Icc] at this ⊢
  omega

theorem Inside.mul (hp : Inside P r) (hq : Inside Q s) : Inside (P * Q) (r + s) := by
  intro i hi
  rw [Finsupp.mem_support_iff, coeff_mul_apply_left, Finsupp.sum] at hi
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero hi
  have h := hp hj
  have h' := hq (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj'))
  simp only [box, mem_product, mem_Icc, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    at h h' ⊢
  omega

theorem Inside.add (hp : Inside P r) (hq : Inside Q r) : Inside (P + Q) r := by
  intro i hi
  by_contra hn
  exact Finsupp.mem_support_iff.mp hi (by
    simp [Finsupp.notMem_support_iff.mp (mt (@hp i) hn),
      Finsupp.notMem_support_iff.mp (mt (@hq i) hn)])

theorem Inside.sub (hp : Inside P r) (hq : Inside Q r) : Inside (P - Q) r := by
  intro i hi
  by_contra hn
  exact Finsupp.mem_support_iff.mp hi (by
    simp [Finsupp.notMem_support_iff.mp (mt (@hp i) hn),
      Finsupp.notMem_support_iff.mp (mt (@hq i) hn)])

theorem inside_one (r : ℕ) : Inside 1 r := by
  intro i hi
  simp at hi
  simp [hi, box]

theorem inside_single {i : Index} {z : ℂ} (hi : i ∈ box r) : Inside (single i z) r := by
  intro j hj
  by_cases h : i = j
  · exact h ▸ hi
  simp [Finsupp.mem_support_iff, h] at hj

theorem Inside.pow (hp : Inside P r) (m : ℕ) : Inside (P ^ m) (r * m) := by
  induction m with
  | zero => simpa using inside_one 0
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

/-- Doubling step for the low-pass factor. -/
def low (P Q : Poly) : ℕ → Poly
  | 0 => 1
  | k + 1 => low P Q k * (1 - single 0 (((2 ^ k : ℕ) : ℂ) ^ 2) * Q * P * low P Q k)

def remainder (P Q : Poly) (k : ℕ) := low P Q k ^ 2

/-- Inverse increment at scale `2^k`. -/
def increment (P Q : Poly) (k : ℕ) :=
  let A := single (0 : Index) (((2 ^ k : ℕ) : ℂ) ^ 2) * Q
  A * low P Q k ^ 3 * (1 + 1 - A * P * low P Q k)

theorem step (P Q : Poly) (k : ℕ) :
    remainder P Q k - remainder P Q (k + 1) = increment P Q k * P := by
  simp only [remainder, low, increment]
  ring

theorem low_inside (hp : Inside P 1) (hq : Inside Q 1) (k : ℕ) :
    Inside (low P Q k) (2 * 2 ^ k - 2) := by
  induction k with
  | zero => exact inside_one _
  | succ k ih =>
    rw [low]
    have hh : Inside (single (0 : Index) (((2 ^ k : ℕ) : ℂ) ^ 2)) 0 :=
      inside_single (by simp [box, Prod.ext_iff])
    refine (ih.mul ((inside_one _).sub (((hh.mul hq).mul hp).mul ih))).mono ?_
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

theorem remainder_inside (hp : Inside P 1) (hq : Inside Q 1) (k : ℕ) :
    Inside (remainder P Q k) (4 * 2 ^ k) :=
  ((low_inside hp hq k).pow 2).mono (by omega)

theorem increment_inside (hp : Inside P 1) (hq : Inside Q 1) (k : ℕ) :
    Inside (increment P Q k) (8 * 2 ^ k) := by
  have hh : Inside (single (0 : Index) (((2 ^ k : ℕ) : ℂ) ^ 2)) 0 :=
    inside_single (by simp [box, Prod.ext_iff])
  have ha := hh.mul hq
  have ht := low_inside hp hq k
  refine ((ha.mul (ht.pow 3)).mul
    (((inside_one _).add (inside_one _)).sub ((ha.mul hp).mul ht))).mono ?_
  have : 0 < 2 ^ k := by positivity
  omega

variable {X Y : ℂ} {hX : ‖X‖ = 1} {hY : ‖Y‖ = 1}

@[simp] theorem ev_single (i : Index) (z : ℂ) :
    ev X Y hX hY (single i z) = z * (X ^ i.1 * Y ^ i.2) := by
  simp [ev]

/-- The logistic recurrence bounds both the low-pass factor and
its product with the squared, magnified symbol. -/
theorem low_bounds (h : ‖ev X Y hX hY P‖ ≤ 1)
    (ha : ev X Y hX hY Q = conj (ev X Y hX hY P)) (k : ℕ) :
    ∃ t : ℝ, ev X Y hX hY (low P Q k) = t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖ev X Y hX hY P‖ ^ 2 * t ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨1, by simp [low], zero_le_one, le_rfl, ?_⟩
    simpa using pow_le_one₀ (norm_nonneg _) h (n := 2)
  | succ k ih =>
    obtain ⟨t, ht, ht₀, ht₁, hu⟩ := ih
    let u := ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖ev X Y hX hY P‖ ^ 2 * t
    have hu₀ : 0 ≤ u := by unfold u; positivity
    refine ⟨t * (1 - u), ?_, mul_nonneg ht₀ (sub_nonneg.mpr hu),
      (mul_le_of_le_one_right ht₀ (sub_le_self _ hu₀)).trans ht₁, ?_⟩
    · rw [low, map_mul, map_sub, map_one, map_mul, map_mul, map_mul, ht, ha, ev_single]
      simp only [u, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_pow,
        Complex.ofReal_natCast, Prod.fst_zero, Prod.snd_zero, zpow_zero]
      ring
    · rw [pow_succ (2 : ℕ) k, Nat.cast_mul, Nat.cast_ofNat]
      unfold u
      nlinarith only [sq_nonneg (2 * (((2 ^ k : ℕ) : ℝ) ^ 2 * ‖ev X Y hX hY P‖ ^ 2 * t) - 1)]

theorem increment_bound (h : ‖ev X Y hX hY P‖ ≤ 1)
    (ha : ev X Y hX hY Q = conj (ev X Y hX hY P)) (k : ℕ) :
    ‖ev X Y hX hY (increment P Q k)‖ ^ 2 ≤
      4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖ev X Y hX hY (remainder P Q k)‖ := by
  obtain ⟨t, ht, ht₀, ht₁, hu⟩ := low_bounds h ha k
  let u := ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖ev X Y hX hY P‖ ^ 2 * t
  have hu₀ : 0 ≤ u := by unfold u; positivity
  have hv : (2 - u) ^ 2 ≤ 4 := by
    change u ≤ 1 at hu
    nlinarith
  have hh : ev X Y hX hY (increment P Q k) =
      (((2 ^ k : ℕ) : ℂ) ^ 2) * conj (ev X Y hX hY P) * (t : ℂ) ^ 3 * ((2 - u : ℝ) : ℂ) := by
    simp only [increment, map_mul, map_sub, map_add, map_one, map_pow, ht, ha, ev_single, u,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, Complex.ofReal_pow, Complex.ofReal_natCast,
      Prod.fst_zero, Prod.snd_zero, zpow_zero]
    ring
  rw [hh, remainder, map_pow, ht]
  simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast, abs_of_nonneg ht₀, mul_pow, sq_abs]
  have ht' := pow_le_one₀ ht₀ ht₁ (n := 3)
  have hx := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (show 0 ≤ (2 - u) ^ 2 by positivity)
      ((mul_le_of_le_one_right hu₀ ht').trans hu))
    (show 0 ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * t ^ 2 by positivity)
  apply le_trans _ (show ((2 ^ k : ℕ) : ℝ) ^ 2 * t ^ 2 * (2 - u) ^ 2 ≤ _ by
    convert mul_le_mul_of_nonneg_left hv
      (show 0 ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * t ^ 2 by positivity) using 1
    ring)
  convert hx using 1
  unfold u
  ring

end

end TDCSG.Walls.TriangleFilter
