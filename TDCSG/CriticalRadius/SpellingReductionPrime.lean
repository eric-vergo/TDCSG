/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SpellingReduction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Residues read directly from prime-power frames

Evaluate a frame at the opposite centre and divide the displacement by
the signed centre separation and the elementary root difference. Polynomial evaluation at one
then recovers the total on the chosen disk modulo the prime.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.SpellingReduction

open Physics.SpinMask Walls.MixedSpelling

variable {m n p : ℕ} {w u v : Word} {d : ℂ}

open Polynomial

theorem order_dvd (m n : ℕ) (b : Bool) : order m n b ∣ m.lcm n := by
  cases b
  · exact Nat.dvd_lcm_left _ _
  · exact Nat.dvd_lcm_right _ _

private theorem displacement (hN : m.lcm n ≠ 0) (b : Bool) (w : Word) :
    ∃ P : ℤ[X], point m n w (center (!b)) =
      center (!b) + (center (!b) - center b) * (root (order m n b) - 1) *
        aeval (root (m.lcm n)) P ∧
      (order m n b : ℤ) ∣ turns w b - P.eval 1 := by
  have hr : IsPrimitiveRoot (root (m.lcm n)) (m.lcm n) := isPrimitiveRoot_factor hN
  let : NeZero (m.lcm n) := ⟨hN⟩
  induction w with
  | nil => exact ⟨0, by simp [point], by simp [turns]⟩
  | cons a w ih =>
    obtain ⟨a, k⟩ := a
    obtain ⟨P, he, hq⟩ := ih
    have ha := ne_zero_of_dvd_ne_zero hN (order_dvd m n a)
    have h : IsPrimitiveRoot (root (order m n a)) (order m n a) := isPrimitiveRoot_factor ha
    let : NeZero (order m n a) := ⟨ha⟩
    have hz : (root (order m n a) ^ k) ^ order m n a = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow]
    obtain ⟨j, _, hj⟩ := h.eq_pow_of_pow_eq_one hz
    obtain ⟨i, _, hi⟩ := hr.eq_pow_of_pow_eq_one ((h.pow_eq_one_iff_dvd _).mpr (order_dvd m n a))
    have hd : (order m n a : ℤ) ∣ k - (j : ℤ) :=
      (root_eq_iff ha _ _).mp (by rw [zpow_natCast, hj])
    by_cases hab : a = b
    · subst a
      refine ⟨(X ^ i) ^ j * P + ∑ l ∈ Finset.range j, (X ^ i) ^ l, ?_, ?_⟩
      · have g := geom_sum_mul (root (order m n b)) j
        simp only [point, rot, he, ← hj, map_add, map_mul, map_pow, aeval_X, map_sum, hi]
        linear_combination -(center (!b) - center b) * g
      · simp only [turns, ↓reduceIte, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
          eval_finsetSum, Finset.sum_const, Finset.card_range, Int.nsmul_eq_mul, mul_one]
        convert dvd_add hd hq using 1
        ring
    · refine ⟨(X ^ i) ^ j * P, ?_, by simpa [turns, hab] using hq⟩
      have hc : center a = center (!b) := by cases b <;> cases a <;> simp_all
      simp only [point, rot, he, ← hj, map_mul, map_pow, aeval_X, hi, hc]
      ring

theorem prime_dvd_order {j k : ℕ} (hp : p.Prime) (hj : 1 < j) (hd : j ∣ p ^ (k + 1)) :
    p ∣ j := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact dvd_pow_self _ (by rintro rfl; simp at hj)

/-- At a common prime-power lcm, the opposite centre alone determines
the selected total modulo the prime, even for unequal orders. -/
theorem prime_power_residue {k : ℕ} (hp : p.Prime) (hN : m.lcm n = p ^ (k + 1))
    (b : Bool) (hb : 1 < order m n b)
    (he : point m n u (center (!b)) = point m n v (center (!b))) :
    (p : ℤ) ∣ turns u b - turns v b := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : m.lcm n ≠ 0 := by rw [hN]; exact pow_ne_zero _ hp.ne_zero
  have hr : IsPrimitiveRoot (root (m.lcm n)) (m.lcm n) := isPrimitiveRoot_factor hn
  have hs : IsPrimitiveRoot (root (order m n b)) (order m n b) :=
    isPrimitiveRoot_factor (by omega)
  have hd : (p : ℤ) ∣ (order m n b : ℤ) := by
    exact_mod_cast prime_dvd_order hp hb (hN ▸ order_dvd m n b : order m n b ∣ p ^ (k + 1))
  obtain ⟨P, hP, h₁⟩ := displacement hn b u
  obtain ⟨Q, hQ, h₂⟩ := displacement hn b v
  rw [hP, hQ] at he
  have hc : center (!b) - center b ≠ 0 := by
    cases b <;> norm_num [center, leftCenter, rightCenter]
  have ha := mul_left_cancel₀ (mul_ne_zero hc (sub_ne_zero.mpr (hs.ne_one hb))) (add_left_cancel he)
  have hmin : cyclotomic (m.lcm n) ℤ ∣ P - Q := by
    rw [cyclotomic_eq_minpoly hr (by omega)]
    exact minpoly.isIntegrallyClosed_dvd (hr.isIntegral (by omega)) (by rw [map_sub, ha, sub_self])
  have hdiv : (cyclotomic (m.lcm n) ℤ).eval 1 ∣ (P - Q).eval 1 :=
    _root_.map_dvd (evalRingHom 1) hmin
  rw [hN, eval_one_cyclotomic_prime_pow, eval_sub] at hdiv
  convert dvd_sub (dvd_add (hd.trans h₁) hdiv) (hd.trans h₂) using 1
  ring

/-- The right centre determines the left total modulo the prime at equal orders. -/
theorem prime_power_left {k : ℕ} (hp : p.Prime) (hn : n = p ^ (k + 1))
    (he : point n n u 1 = point n n v 1) :
    (p : ℤ) ∣ turns u false - turns v false := by
  have ho : 1 < n := by rw [hn]; exact one_lt_pow₀ hp.one_lt (by omega)
  exact prime_power_residue hp ((Nat.lcm_self n).trans hn) false ho he

private theorem quotient_pow {a b : ℤ} (hm : m ≠ 0) (hd : p ∣ m)
    (he : (p : ℤ) ∣ a - b) : (root m ^ a / root m ^ b) ^ (m / p) = 1 := by
  obtain ⟨t, ht⟩ := he
  have hr : IsPrimitiveRoot (root m) m := isPrimitiveRoot_factor hm
  rw [← zpow_sub₀ (root_ne _), ht, ← zpow_natCast, ← zpow_mul, mul_right_comm,
    ← Nat.cast_mul, Nat.mul_div_cancel' hd, zpow_mul, zpow_natCast, hr.pow_eq_one, one_zpow]

/-- A common prime-power lcm reduces the residue multiplicity by the prime. -/
theorem ratio_prime_power {k : ℕ} (hm : 1 < m) (hn : 1 < n) (hp : p.Prime)
    (hN : m.lcm n = p ^ (k + 1)) (e : point m n u = point m n v) :
    (root m ^ turns u false / root m ^ turns v false) ^ (m.gcd n / p) = 1 := by
  have h₁ := prime_dvd_order hp hm (hN ▸ Nat.dvd_lcm_left m n : m ∣ p ^ (k + 1))
  have h₂ := prime_dvd_order hp hn (hN ▸ Nat.dvd_lcm_right m n : n ∣ p ^ (k + 1))
  rw [← Nat.gcd_div h₁ h₂, pow_gcd_eq_one]
  constructor
  · exact quotient_pow (by omega) h₁ (prime_power_residue hp hN false hm (congrFun e _))
  · rw [residue_ratio e]
    exact quotient_pow (by omega) h₂ (prime_power_residue hp hN true hn (congrFun e.symm _))

/-- Equal prime orders need only the affine frame, including at seven. -/
theorem prime_residues (hp : p.Prime) (he : point p p u = point p p v) (b : Bool) :
    (p : ℤ) ∣ turns u b - turns v b := by
  have h := prime_power_left (k := 0) hp (pow_one p).symm (congrFun he 1)
  simpa [order] using both_residues hp.ne_zero hp.ne_zero he h b

/-- A shortest nonzero translation at prime order never revisits a frame. -/
theorem Shortest.length_lt_prime (hs : Shortest p p w) (hp : p.Prime)
    (hd : d ≠ 0) (hw : ∀ z, point p p w z = z + d) :
    w.length < (frames p p w).ncard := by
  have ratio {u v : Word} (e : point p p u = point p p v) :
      (root p ^ turns u false / root p ^ turns v false) ^ (1 : ℕ) = 1 := by
    rw [pow_one, div_eq_one_iff_eq (zpow_ne_zero _ (root_ne _))]
    exact (root_eq_iff hp.ne_zero _ _).mpr (prime_residues hp e false)
  simpa using hs.length_lt_of_order hp.ne_zero hp.ne_zero hd hw one_ne_zero ratio

end TDCSG.CriticalRadius.Sturmian.SpellingReduction
