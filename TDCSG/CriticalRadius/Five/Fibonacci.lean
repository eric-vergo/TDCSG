/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Five.Levels

/-!
# Fibonacci blocks of good levels

For a denominator `q = Fₖ` the first `q` multiples of `φ` approximate a complete rational
grid modulo one. In units of a grid cell, all displacements have the same sign and size
strictly less than one. Round a target down for positive displacements and up for negative
ones. This places a multiple strictly within one cell of the target, even at a grid point.
-/

open scoped goldenRatio

namespace TDCSG.Five

/-- The first Fibonacci number above a real threshold of at least one is at most twice it. -/
private theorem exists_fib_gt {a : ℝ} (ha : 1 ≤ a) :
    ∃ k : ℕ, 3 ≤ k ∧ a < Nat.fib k ∧ (Nat.fib k : ℝ) ≤ 2 * a := by
  have hex : ∃ n : ℕ, a < Nat.fib n := by
    obtain ⟨n, hn⟩ := exists_nat_gt a
    refine ⟨n + 5, hn.trans_le ?_⟩
    exact_mod_cast (show n ≤ Nat.fib (n + 5) from
      le_trans (by omega : n ≤ n + 5) (Nat.le_fib_self (by omega)))
  let k := Nat.find hex
  have hk : a < Nat.fib k := Nat.find_spec hex
  have hk3 : 3 ≤ k := by
    by_contra! h
    have hle : Nat.fib k ≤ 1 := Nat.fib_mono (show k ≤ 2 by omega)
    exact (ha.trans_lt hk).not_ge (by exact_mod_cast hle)
  refine ⟨k, hk3, hk, ?_⟩
  have hprev : (Nat.fib (k - 1) : ℝ) ≤ a :=
    le_of_not_gt (Nat.find_min hex (show k - 1 < k by omega))
  have hstep : Nat.fib k ≤ 2 * Nat.fib (k - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    rw [hm, add_comm 2, Nat.fib_add_two, two_mul]
    exact Nat.add_le_add_right Nat.fib_le_fib_succ _
  exact (show (Nat.fib k : ℝ) ≤ 2 * Nat.fib (k - 1) by exact_mod_cast hstep).trans
    (by linarith)

/-- The error in the numerator of a Fibonacci approximation, scaled by its denominator. -/
private theorem fib_error (k : ℕ) (hk : 0 < Nat.fib k) :
    (Nat.fib k : ℝ) * |Nat.fib k * φ - Nat.fib (k + 1)| < 1 := by
  have hpow : (Nat.fib k : ℝ) < φ ^ k := by
    rw [← Real.fib_succ_sub_goldenConj_mul_fib]
    have hle : (Nat.fib k : ℝ) ≤ Nat.fib (k + 1) := by exact_mod_cast Nat.fib_le_fib_succ
    exact lt_of_le_of_lt hle (lt_sub_iff_add_lt.mpr
      (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos Real.goldenConj_neg (by exact_mod_cast hk))))
  rw [mul_comm _ φ, abs_sub_comm, Real.fib_succ_sub_goldenRatio_mul_fib, abs_pow,
    abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio, inv_pow, ← div_eq_mul_inv]
  exact (div_lt_one (pow_pos Real.goldenRatio_pos _)).mpr hpow

/-- Every grid residue is attained among the first `q` multiples of a coprime numerator. -/
private theorem grid_residue {p q : ℕ} (hq : 0 < q) (hp : p.Coprime q) (m : ℤ) :
    ∃ i : ℕ, i < q ∧ ∃ t : ℤ, (i : ℤ) * p = m + q * t := by
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hp.gcd_eq_one, Nat.cast_one] at h
  let a := m * Nat.gcdA p q
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have hpos := Int.emod_nonneg a hq'.ne'
  have hlt := Int.emod_lt_of_pos a hq'
  refine ⟨(a % q).toNat, by omega, -(m * Nat.gcdB p q + p * (a / q)), ?_⟩
  rw [Int.toNat_of_nonneg hpos]
  dsimp [a]
  linear_combination -m * h + (p : ℤ) * Int.emod_add_mul_ediv (m * Nat.gcdA p q) q

/-- A phase times the denominator lies within one grid cell of a multiple, modulo `q`. -/
private theorem fib_grid {k : ℕ} (hk : 0 < Nat.fib k) (y : ℝ) :
    ∃ i : ℕ, i < Nat.fib k ∧ ∃ t : ℤ, |Nat.fib k * (i * φ - t) - y| < 1 := by
  let e : ℝ := Nat.fib k * φ - Nat.fib (k + 1)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ d : ℝ, 0 ≤ d → |d * e| < 1 →
      |d * e + m - y| < 1 := by
    rcases le_total e 0 with he | he
    · refine ⟨⌈y⌉, fun d hd h ↦ ?_⟩
      have hle := mul_nonpos_of_nonneg_of_nonpos hd he
      rw [abs_lt] at h ⊢
      constructor <;> linarith [Int.le_ceil y, Int.ceil_lt_add_one y]
    · refine ⟨⌊y⌋, fun d hd h ↦ ?_⟩
      have hle := mul_nonneg hd he
      rw [abs_lt] at h ⊢
      constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]
  obtain ⟨i, hi, t, ht⟩ := grid_residue hk (Nat.fib_coprime_fib_succ k).symm m
  have ht' : (i : ℝ) * Nat.fib (k + 1) = m + (Nat.fib k : ℝ) * t := by exact_mod_cast ht
  refine ⟨i, hi, t, ?_⟩
  rw [show (Nat.fib k : ℝ) * (i * φ - t) - y = i * e + m - y by
    dsimp [e]
    linear_combination ht']
  apply hm _ (Nat.cast_nonneg _)
  · rw [abs_mul, Nat.abs_cast]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le)
      (abs_nonneg _)) (fib_error k hk)

/-- A block longer than `L / η` meets the open interval of radius `η` about a half-period. -/
private theorem fib_phase {k : ℕ} {L η : ℝ} (hk : 0 < Nat.fib k) (hL : 0 < L)
    (hsize : L < (Nat.fib k : ℝ) * η) (b : ℝ) :
    ∃ i : ℕ, i < Nat.fib k ∧ ∀ p : ℤ, L / 2 - η < |L * φ * i + b + L * p| := by
  let q : ℝ := Nat.fib k
  have hq : 0 < q := by dsimp [q]; exact_mod_cast hk
  obtain ⟨i, hi, t, ht⟩ := fib_grid hk (q * (1 / 2 - b / L))
  have hdist : |L * φ * i + b - L * t - L / 2| < η := by
    apply lt_of_mul_lt_mul_left _ hq.le
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq]
    rw [show q * (L * φ * i + b - L * t - L / 2) =
        L * (q * (i * φ - t) - q * (1 / 2 - b / L)) by field_simp; ring,
      abs_mul, abs_of_pos hL]
    exact lt_trans (mul_lt_of_lt_one_right hL ht) hsize
  rw [abs_lt] at hdist
  refine ⟨i, hi, fun p ↦ ?_⟩
  rw [lt_abs]
  by_cases h : 0 ≤ t + p
  · left
    have h' : (0 : ℝ) ≤ t + (p : ℝ) := by exact_mod_cast h
    linarith [mul_nonneg hL.le h']
  · right
    have h' : (t : ℝ) + p ≤ -1 := by exact_mod_cast (show t + p ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left h' hL.le]

/-- For every nonnegative subcritical radius a single positive Fibonacci number, at most
`16√5 / (3 + φ - r²)`, bounds the block length needed to meet a good level, uniformly in
the window centre, coordinate and starting integer. -/
public theorem exists_fib_isGoodLevel {r : ℝ} (hr : 0 ≤ r) (hc : r < √(3 + φ)) :
    ∃ k : ℕ, 3 ≤ k ∧ 0 < Nat.fib k ∧
      (Nat.fib k : ℝ) ≤ 16 * √5 / (3 + φ - r ^ 2) ∧
      ∀ (x : ℂ) (j : Fin 5) (z : ℤ), ∃ i : ℕ, i < Nat.fib k ∧ IsGoodLevel r x j (z + i) := by
  let L := φ - 1 / 2
  let η := (3 + φ - r ^ 2) / 16
  have hL : 0 < L := by dsimp [L]; linarith [Real.one_lt_goldenRatio]
  have hη : 0 < η := div_pos (sub_pos.mpr ((Real.lt_sqrt hr).mp hc)) (by norm_num)
  have ha : 1 ≤ L / η := by
    rw [le_div_iff₀ hη]
    dsimp [L, η]
    linarith [Real.one_lt_goldenRatio, sq_nonneg r]
  obtain ⟨k, hk, hsize, hbound⟩ := exists_fib_gt ha
  have hpos := Nat.fib_pos.mpr (show 0 < k by omega)
  refine ⟨k, hk, hpos, hbound.trans_eq ?_, fun x j z ↦ ?_⟩
  · dsimp [L, η, Real.goldenRatio]
    rw [div_div_eq_mul_div]
    ring
  · obtain ⟨i, hi, h⟩ := fib_phase hpos hL ((div_lt_iff₀ hη).mp hsize)
      ((1 + φ / 2) * z + (1 / 2 - (x * (starRingEnd ℂ) (dir j)).re))
    have hrot : L * φ = 1 + φ / 2 := by
      dsimp [L]
      linear_combination Real.goldenRatio_sq
    refine ⟨i, hi, fun p ↦ ?_⟩
    specialize h p
    rw [hrot, add_comm (_ * (i : ℝ))] at h
    rw [Int.cast_add, Int.cast_natCast, mul_add, add_assoc _ (_ * (i : ℝ)), add_comm (_ * (i : ℝ)),
      ← add_assoc]
    exact h

end TDCSG.Five
