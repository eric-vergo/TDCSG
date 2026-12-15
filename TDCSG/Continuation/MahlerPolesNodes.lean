/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPolesBasic

/-!
# Chain heads and Dirichlet frequencies
-/

@[expose] public section

open Polynomial Filter Set Topology

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles

variable {b : ℕ} {p : ℚ[X]} {k : ℤ} {s : ℂ}

/-- One step along the lattice multiplies the term at `n` by this complex number. -/
def node (b n : ℕ) : ℂ := term n (mode b 1)

theorem norm_term_mode (b n : ℕ) (k : ℤ) : ‖term n (mode b k)‖ = 1 := by
  rw [term, Complex.norm_exp, Complex.mul_re, Complex.neg_re, mode_re, Complex.ofReal_im]
  simp

theorem term_mode_add (b n : ℕ) (k : ℤ) (j : ℕ) :
    term n (mode b (k + j)) = term n (mode b k) * node b n ^ j := by
  simp only [node, term, mode, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_one,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem node_mul_pow (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    node b (n * b ^ j) = node b n := by
  rw [node, term_mul hn (by positivity), term_pow, term_mode hb, one_pow, mul_one, node]

private theorem mul_pow_eq_of_log {m n j : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hn : 0 < n)
    (h : Real.log n = Real.log m + j * Real.log b) : m * b ^ j = n := by
  have he : Real.log (↑(m * b ^ j) : ℝ) = Real.log n := by
    rw [Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, h]
  exact_mod_cast Real.log_injOn_pos (show 0 < (↑(m * b ^ j) : ℝ) by positivity)
    (show 0 < (n : ℝ) by positivity) he

/-- Equality of nodes is membership in the same power chain, even for composite bases. -/
theorem node_eq_iff (hb : 2 ≤ b) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    node b m = node b n ↔ ∃ j : ℕ, m * b ^ j = n ∨ n * b ^ j = m := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have ht : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have he : Real.log n = Real.log m + z * Real.log b := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
      unfold mode at hz
      rw [Int.cast_one, mul_one] at hz
      field_simp [log_ne_zero hb, ht] at hz
      have hd : ((Real.log n : ℂ) - Real.log m) / Real.log b = z := by
        rw [sub_div]
        linear_combination hz
      linear_combination (div_eq_iff (log_ne_zero hb)).mp hd
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · exact ⟨j, .inl (mul_pow_eq_of_log hb hm hn (by simpa using he))⟩
    · push_cast at he
      exact ⟨j, .inr (mul_pow_eq_of_log hb hn hm (by linarith))⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact (node_mul_pow hb hm j).symm
    · exact node_mul_pow hb hn j

private theorem eq_of_mul_pow_eq {n m j : ℕ} (hn : ¬ b ∣ n) (h : m * b ^ j = n) : m = n := by
  cases j with
  | zero => simpa using h
  | succ j =>
    exfalso
    apply hn
    rw [← h, pow_succ, ← mul_assoc]
    exact dvd_mul_left _ _

theorem node_injOn (hb : 2 ≤ b) {S : Finset ℕ} (hS : ∀ n ∈ S, ¬ b ∣ n) :
    InjOn (node b) S := by
  have hp (n : ℕ) (hn : n ∈ S) : 0 < n :=
    Nat.pos_of_ne_zero fun he ↦ hS n hn (he ▸ dvd_zero _)
  intro m hm n hn h
  obtain ⟨j, h | h⟩ := (node_eq_iff hb (hp m hm) (hp n hn)).mp h
  · exact eq_of_mul_pow_eq (hS n hn) h
  · exact (eq_of_mul_pow_eq (hS m hm) h).symm

/-- Remove the explicit telescoping part. The remaining coefficients are the chain totals. -/
def residual (b : ℕ) (p : ℚ[X]) : ℚ[X] :=
  p - (chainPrimitive b p - (chainPrimitive b p).comp (X ^ b))

theorem coeff_zero_residual (hb : 2 ≤ b) (hp : p.coeff 0 = 0) :
    (residual b p).coeff 0 = 0 := by
  simp [residual, hp, ← expand_eq_comp_X_pow, coeff_expand (by omega : 0 < b)]

theorem coeff_residual (hb : 2 ≤ b) {m : ℕ} (hm : ¬ b ∣ m) :
    (residual b p).coeff m = chainCoeff b p m := by
  have hm' : 0 < m := Nat.pos_of_ne_zero fun he ↦ hm (he ▸ dvd_zero _)
  rw [residual, coeff_chainResidual hb hm', ite_eq_right hm]

theorem not_dvd_of_mem_residual (hb : 2 ≤ b) (hp : p.coeff 0 = 0) {m : ℕ}
    (hm : m ∈ (residual b p).support) : ¬ b ∣ m := by
  have hm' := pos_of_mem_support (coeff_zero_residual hb hp) hm
  intro hd
  apply mem_support_iff.mp hm
  rw [residual, coeff_chainResidual hb hm', ite_eq_left hd]

/-- There are at most as many surviving heads as distinct nodes in the original support. -/
theorem card_residual_le_nodes (hb : 2 ≤ b) (hp : p.coeff 0 = 0) :
    (residual b p).support.card ≤ (p.support.image (node b)).card := by
  refine Finset.card_le_card_of_injOn (node b) ?_
    (node_injOn hb fun _ ↦ not_dvd_of_mem_residual hb hp)
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_residual hb (not_dvd_of_mem_residual hb hp hm)] at hc
  unfold chainCoeff chainSumUpTo at hc
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  exact Finset.mem_image.mpr ⟨_, mem_support_iff.mpr hj,
    node_mul_pow hb (pos_of_mem_support (coeff_zero_residual hb hp) hm) j⟩

theorem card_residual_le (hb : 2 ≤ b) (hp : p.coeff 0 = 0) :
    (residual b p).support.card ≤ p.support.card :=
  (card_residual_le_nodes hb hp).trans Finset.card_image_le

/-- Subtracting the telescoping part leaves every lattice reading unchanged. -/
theorem dirichlet_residual (hb : 2 ≤ b) (hp : p.coeff 0 = 0) (k : ℤ) :
    dirichlet (residual b p) (mode b k) = dirichlet p (mode b k) := by
  rw [residual, dirichlet_sub, dirichlet_sub, dirichlet_comp (by omega : 0 < b)
    (coeff_zero_chainPrimitive hb hp), term_mode hb, mul_one, sub_self, sub_zero]

theorem dirichlet_eq_zero_of_chainTest (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (h : chainTest b p = true) (k : ℤ) : dirichlet p (mode b k) = 0 := by
  have he : residual b p = 0 := sub_eq_zero.mpr (eq_chainPrimitive_sub_comp hb hp h)
  rw [← dirichlet_residual hb hp k, he]
  simp [dirichlet]

theorem quotient_eq_dirichlet (hb : 2 ≤ b) (hp : p.coeff 0 = 0)
    (h : chainTest b p = true) (hs : factor b s ≠ 0) :
    quotient b p s = dirichlet (chainPrimitive b p) s := by
  apply (div_eq_iff hs).mpr
  conv_lhs => rw [eq_chainPrimitive_sub_comp hb hp h]
  rw [dirichlet_sub, dirichlet_comp (by omega : 0 < b) (coeff_zero_chainPrimitive hb hp),
    factor, mul_sub, mul_one]

end TDCSG.Continuation.Mahler.Poles
