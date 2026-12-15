/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerStride
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Separating the classes of Mahler heads for a perfect power base
-/

@[expose] public section

open Polynomial Set

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride

variable {a h D d k m : ℕ} {M : Finset (ℕ × ℕ)} {p : ℚ[X]}

/-- The first members of the classes, indexed by the smaller base. -/
def classHeads (a D : ℕ) := {m ∈ Finset.Ioc 0 D | ¬ a ∣ m}

theorem card_classHeads (a D : ℕ) : (classHeads a D).card = D - D / a := by
  have he := Finset.card_filter_add_card_filter_not (s := Finset.Ioc 0 D) (fun m ↦ a ∣ m)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc] at he
  unfold classHeads
  omega

/-- The coefficients are the `h` chain totals in one class, in order. -/
def classPoly (a h : ℕ) (p : ℚ[X]) (m : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range h, C (chainCoeff (a ^ h) p (m * a ^ i)) * X ^ i

theorem coeff_classPoly (a h : ℕ) (p : ℚ[X]) (m i : ℕ) :
    (classPoly a h p m).coeff i =
      if i < h then chainCoeff (a ^ h) p (m * a ^ i) else 0 := by
  simp [classPoly]

theorem power_base (ha : 2 ≤ a) (hh : 0 < h) : 2 ≤ a ^ h :=
  one_lt_pow₀ (show 1 < a from ha) hh.ne'

theorem mem_classHeads (ha : 2 ≤ a) {n : ℕ} (hn : ¬ a ^ h ∣ n) (hnD : n ≤ D) :
    ∃ m ∈ classHeads a D, ∃ i < h, m * a ^ i = n := by
  have hn0 : n ≠ 0 := fun he ↦ hn (he ▸ dvd_zero _)
  obtain ⟨i, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 a (by omega)
  refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero
    (fun e ↦ hm (e ▸ dvd_zero _)), ?_⟩, hm⟩, i, ?_, (mul_comm _ _).trans he.symm⟩
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨a ^ i, by rw [mul_comm, ← he]⟩).trans hnD
  · exact lt_of_not_ge fun hi ↦ hn (Nat.pow_dvd_of_le_of_pow_dvd hi ⟨m, he⟩)

private theorem cancel_class (ha : 2 ≤ a) {m n i j : ℕ} (hn : ¬ a ∣ n) (hij : i ≤ j)
    (he : m * a ^ j = n * a ^ i) : m = n ∧ j = i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, pow_add, ← mul_assoc, Nat.mul_left_inj (by positivity : a ^ i ≠ 0)] at he
  cases l with
  | zero => simpa using he
  | succ l =>
    exfalso
    apply hn
    rw [← he, pow_succ, ← mul_assoc]
    exact dvd_mul_left _ _

/-- Group the chain heads by the smaller base. -/
theorem dirichlet_grouped (ha : 2 ≤ a) (hh : 0 < h) (hp : p.coeff 0 = 0)
    (hD : p.natDegree ≤ D) (z : ℤ) :
    dirichlet p (mode (a ^ h) z) =
      ∑ m ∈ classHeads a D, aeval (term a (mode (a ^ h) z)) (classPoly a h p m) *
        term m (mode (a ^ h) z) := by
  let S := classHeads a D ×ˢ Finset.range h
  let f : ℕ × ℕ → ℕ := fun x ↦ x.1 * a ^ x.2
  have hb := power_base ha hh
  have hi : InjOn f S := by
    rintro ⟨m, i⟩ hm ⟨n, j⟩ hn he
    have hm' := (Finset.mem_filter.mp (Finset.mem_product.mp hm).1).2
    have hn' := (Finset.mem_filter.mp (Finset.mem_product.mp hn).1).2
    rcases le_total j i with hij | hij
    · exact Prod.ext (cancel_class ha hn' hij he).1 (cancel_class ha hn' hij he).2
    · exact (Prod.ext (cancel_class ha hm' hij he.symm).1
        (cancel_class ha hm' hij he.symm).2).symm
  have hs : ∀ n ∈ S.image f, ¬ a ^ h ∣ n := by
    intro n hn
    obtain ⟨⟨m, i⟩, hmi, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hm, hi⟩ := Finset.mem_product.mp hmi
    rw [Finset.mem_range] at hi
    rintro ⟨r, hr⟩
    exact hi.ne (cancel_class ha (Finset.mem_filter.mp hm).2 hi.le
      ((mul_comm r _).trans hr.symm)).2.symm
  have hsub : (residual (a ^ h) p).support ⊆ S.image f := by
    intro n hn
    have hn' := not_dvd_of_mem_residual hb hp hn
    have hnD : n ≤ D := by
      by_contra! he
      exact mem_support_iff.mp hn ((coeff_residual hb hn').trans
        (chainCoeff_eq_zero_of_lt hb (hD.trans_lt he)))
    obtain ⟨m, hm, i, hi, he⟩ := mem_classHeads ha hn' hnD
    exact Finset.mem_image.mpr ⟨(m, i), Finset.mem_product.mpr
      ⟨hm, Finset.mem_range.mpr hi⟩, he⟩
  rw [dirichlet_mode_eq_sum hb hp hs hsub, Finset.sum_image hi, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
  simp only [classPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X, eq_ratCast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [f, term_mul hm' (by positivity : 0 < a ^ i), term_pow]
  ring

theorem term_power_shift (ha : 2 ≤ a) (hh : 0 < h) (k j : ℤ) :
    term a (mode (a ^ h) (k + ↑h * j)) = term a (mode (a ^ h) k) := by
  calc
    _ = term a (mode (a ^ h) k) * term a (mode (a ^ h) j) ^ h := by
      simp only [term, mode, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    _ = _ := by rw [← term_pow, term_mode (power_base ha hh), mul_one]

private theorem node_power (a : ℕ) (hh : 0 < h) (m : ℕ) :
    node (a ^ h) m ^ h = node a m := by
  simp only [node, term, mode, Int.cast_one, mul_one, ← Complex.exp_nat_mul, Nat.cast_pow,
    Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  field_simp [show (h : ℂ) ≠ 0 by exact_mod_cast hh.ne']

/-- A finite block from one progression recovers a value of each class polynomial. -/
theorem classPoly_zero (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hg : Good a d)
    (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) (hm : m ∈ classHeads a D)
    (ht : Tests (a ^ h) (h * d) k p (D - D / a)) :
    aeval (term a (mode (a ^ h) k)) (classPoly a h p m) = 0 := by
  let S := classHeads a D
  let v := fun n ↦ node a n ^ d
  have hi : InjOn v S := ((good_iff_injOn ha hd).mp hg).mono fun _ hn ↦
    (Finset.mem_filter.mp hn).2
  let q := Lagrange.basis S v m
  have hq : q.natDegree < S.card := by
    unfold q
    rw [Lagrange.natDegree_basis hi hm]
    exact Nat.pred_lt (Finset.card_ne_zero_of_mem hm)
  have hz (j : ℕ) (hj : j ∈ Finset.range S.card) :
      ∑ n ∈ S, aeval (term a (mode (a ^ h) k)) (classPoly a h p n) *
        term n (mode (a ^ h) k) * v n ^ j = 0 := by
    have he := (removable_iff (power_base ha hh)).mp (ht j
      ((Finset.mem_range.mp hj).trans_eq (card_classHeads a D)))
    rw [dirichlet_grouped ha hh hp hD, mul_assoc, Nat.cast_mul, term_power_shift ha hh] at he
    refine Eq.trans (Finset.sum_congr rfl fun n _ ↦ ?_) he
    rw [← Nat.cast_mul, term_mode_add, pow_mul, node_power a hh, pow_mul, mul_assoc]
  have he : ∑ n ∈ S, aeval (term a (mode (a ^ h) k)) (classPoly a h p n) *
      term n (mode (a ^ h) k) * q.eval (v n) = 0 := by
    simp_rw [eval_eq_sum_range' hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← mul_zero (q.coeff j), ← hz j hj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  unfold q at he
  rw [Finset.sum_eq_single_of_mem m hm, Lagrange.eval_basis_self hi hm, mul_one] at he
  · exact (mul_eq_zero.mp he).resolve_right (term_ne_zero _ _)
  · intro n hn hne
    rw [Lagrange.eval_basis_of_ne (v := v) hne.symm hn, mul_zero]

end TDCSG.Continuation.Mahler.Poles.Stride
