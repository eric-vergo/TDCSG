/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Uniform separation of sampled Mahler nodes in a degree range
-/

open TDCSG.Continuation.Mahler.Poles TDCSG.Continuation.Mahler.Poles.Stride

noncomputable section

namespace CorrelationPrecision

variable {b d m n D : ℕ}

theorem log_step (hm : 0 < m) (hmn : m < n) :
    1 / ((m : ℝ) + 1) ≤ Real.log n - Real.log m := by
  have h : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  calc
    _ = 1 - (((m : ℝ) + 1) / m)⁻¹ := by
      rw [inv_div]
      field_simp
      ring
    _ ≤ Real.log (((m : ℝ) + 1) / m) := Real.one_sub_inv_le_log_of_pos (by positivity)
    _ ≤ _ := by
      rw [Real.log_div (by positivity) (by positivity)]
      exact sub_le_sub_right (Real.log_le_log (by positivity) h) _

theorem log_gap (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) (hD : n ≤ D) :
    1 / ((D : ℝ) + 1) ≤ |Real.log n - Real.log m| := by
  rcases hne.lt_or_gt with h | h
  · refine le_trans ?_ ((log_step hm h).trans (le_abs_self _))
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (h.le.trans hD) 1)
  · rw [abs_sub_comm]
    refine le_trans ?_ ((log_step hn h).trans (le_abs_self _))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hD 1)

theorem chord (b m n : ℕ) (h : |(Real.log n - Real.log m) / Real.log b| ≤ 1 / 2) :
    4 * |(Real.log n - Real.log m) / Real.log b| ≤ ‖node b m - node b n‖ := by
  let x := (Real.log n - Real.log m) / Real.log b
  have he : Complex.exp (Complex.I * ↑(2 * (Real.pi * x))) = node b m / node b n := by
    simp only [x, node, term, mode, Int.cast_one, mul_one, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat, ← Complex.exp_sub]
    congr 1
    ring
  have hl : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div Real.pi]
    exact mul_le_mul_of_nonneg_left h Real.pi_pos.le
  have hi := Real.mul_abs_le_abs_sin hl
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hi
  have hn : ‖node b n‖ = 1 := norm_term_mode b n 1
  have hn' : node b n ≠ 0 := term_ne_zero _ _
  calc
    _ ≤ ‖Complex.exp (Complex.I * ↑(2 * (Real.pi * x))) - 1‖ := by
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
        (by norm_num : (0 : ℝ) < 2), mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      change 4 * |x| ≤ _
      linarith
    _ = _ := by rw [he, div_sub_one hn', norm_div, hn, div_one]

/-- The degree bound replaces a minimum over a list of known heads. -/
theorem node_gap (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d) (hm : ¬ b ∣ m) (hn : ¬ b ∣ n)
    (hmn : m < n) (hD : n ≤ D) :
    4 / (((D : ℝ) ^ d + 1) * Real.log b) ≤ ‖node b m ^ d - node b n ^ d‖ := by
  have hm' : 0 < m := Nat.pos_of_ne_zero fun e ↦ hm (e ▸ dvd_zero _)
  have hn' : 0 < n := hm'.trans hmn
  let x := (Real.log (n ^ d : ℕ) - Real.log (m ^ d : ℕ)) / Real.log b
  let j := ⌊x + 1 / 2⌋₊
  let y := m ^ d * b ^ j
  have hl := log_pos hb
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.pow_le_pow_left hmn.le _)))) hl.le
  have hj : |x - j| ≤ 1 / 2 := by
    have h₁ : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by positivity)
    have h₂ : x + 1 / 2 < j + (1 : ℝ) := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have h₁ : node b y = node b m ^ d := by
    rw [show y = m ^ d * b ^ j from rfl, node_mul_pow hb (pow_pos hm' d), node, term_pow, node]
  have h₂ : node b (n ^ d) = node b n ^ d := term_pow _ _ _
  have hy : y ≠ n ^ d := by
    intro he
    exact hmn.ne ((good_iff_injOn hb hd).mp hg hm hn (h₁.symm.trans ((congrArg _ he).trans h₂)))
  have ha : |(Real.log (n ^ d : ℕ) - Real.log y) / Real.log b| ≤ 1 / 2 := by
    convert hj using 2
    rw [show y = m ^ d * b ^ j from rfl, Nat.cast_mul, Real.log_mul (by positivity)
      (by positivity), Nat.cast_pow b, Real.log_pow]
    unfold x
    field_simp
    ring
  rw [← h₁, ← h₂]
  refine le_trans ?_ (chord _ _ _ ha)
  have hh := log_gap (show 0 < y by unfold y; positivity) (pow_pos hn' d) hy
    (Nat.pow_le_pow_left hD d)
  rw [Nat.cast_pow D] at hh
  rw [abs_div, abs_of_pos hl, ← div_div, ← mul_div_assoc]
  gcongr
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)

open Polynomial

theorem product_bound (v : ℕ → ℂ) (x : ℂ) (A : Finset ℕ) {B : ℝ} (hB : 0 < B)
    (hn : ∀ i ∈ A, ‖v i‖ = 1) (hg : ∀ i ∈ A, 4 / B ≤ ‖x - v i‖) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      ‖(∏ i ∈ A, Lagrange.basisDivisor x (v i)).coeff j‖) ≤ (B / 2) ^ A.card := by
  induction A using Finset.induction_on generalizing N with
  | empty =>
    cases N with
    | zero => simp
    | succ n => simp [Finset.sum_range_succ', coeff_one]
  | @insert i A hi ih =>
    let p := ∏ l ∈ A, Lagrange.basisDivisor x (v l)
    have hp (k : ℕ) : ∑ j ∈ Finset.range k, ‖p.coeff j‖ ≤ (B / 2) ^ A.card :=
      ih (fun l hl ↦ hn l (Finset.mem_insert_of_mem hl))
        (fun l hl ↦ hg l (Finset.mem_insert_of_mem hl)) k
    have hX : ∑ j ∈ Finset.range N, ‖(X * p).coeff j‖ ≤ (B / 2) ^ A.card := by
      cases N with
      | zero => simp; positivity
      | succ n => simpa [Finset.sum_range_succ', coeff_X_mul] using hp n
    have hq := hg i (Finset.mem_insert_self _ _)
    have hdiv : ‖x - v i‖⁻¹ ≤ B / 4 := by
      rw [← one_div, div_le_div_iff₀ ((by positivity : 0 < 4 / B).trans_le hq)
        (by norm_num : (0 : ℝ) < 4)]
      simpa [mul_comm] using (div_le_iff₀ hB).mp hq
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Lagrange.basisDivisor,
      mul_assoc, sub_mul]
    simp only [coeff_C_mul, coeff_sub, norm_mul, norm_inv, ← Finset.mul_sum]
    have ht : (∑ j ∈ Finset.range N, ‖(X * p).coeff j - v i * p.coeff j‖) ≤
        (B / 2) ^ A.card + (B / 2) ^ A.card := by
      refine le_trans (Finset.sum_le_sum fun j _ ↦ norm_sub_le _ _) ?_
      simp only [norm_mul, hn i (Finset.mem_insert_self _ _), one_mul, Finset.sum_add_distrib]
      exact add_le_add hX (hp N)
    exact (mul_le_mul hdiv ht (by positivity) (by positivity)).trans (by exact le_of_eq (by ring))

/-- A uniform bound on the error multiplier in the stride decoder. -/
theorem basis_bound {S : Finset ℕ} (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hS : ∀ n ∈ S, ¬b ∣ n ∧ n ≤ D) (hm : m ∈ S) :
    (∑ j ∈ Finset.range S.card, ‖(Lagrange.basis S (fun n ↦ node b n ^ d) m).coeff j‖) ≤
      ((((D : ℝ) ^ d + 1) * Real.log b) / 2) ^ (S.card - 1) := by
  have hl := log_pos hb
  rw [Lagrange.basis, ← Finset.card_erase_of_mem hm]
  apply product_bound _ _ _ (by positivity)
  · intro i _
    rw [norm_pow, node, norm_term_mode, one_pow]
  · intro i hi
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    rcases hne.lt_or_gt with h | h
    · rw [norm_sub_rev]
      exact node_gap hb hd hg (hS i hi).1 (hS m hm).1 h (hS m hm).2
    · exact node_gap hb hd hg (hS m hm).1 (hS i hi).1 h (hS i hi).2

/-- Absolute errors in the scaled residues give a degree-dependent coefficient error,
uniformly in the origin of the arithmetic progression. -/
theorem uniform_error {S : Finset ℕ} {k : ℤ} {p : ℚ[X]} {ε : ℝ} {y : ℕ → ℂ}
    (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d) (hp : p.coeff 0 = 0)
    (hS : ∀ n ∈ S, ¬b ∣ n ∧ n ≤ D) (hsub : (residual b p).support ⊆ S) (hm : m ∈ S)
    (hε : 0 ≤ ε) (hy : ∀ j : ℕ, j < S.card → ‖y j - dirichlet p (mode b (k + ↑(d * j)))‖ ≤ ε) :
    ‖Stride.decode b d S m k y - (TDCSG.Continuation.Mahler.chainCoeff b p m : ℂ)‖ ≤
      ((((D : ℝ) ^ d + 1) * Real.log b) / 2) ^ (S.card - 1) * ε := by
  have hi := ((good_iff_injOn hb hd).mp hg).mono
    (show (S : Set ℕ) ⊆ {m | ¬b ∣ m} from fun n hn ↦ (hS n hn).1)
  exact (Stride.decode_error hb hp (fun n hn ↦ (hS n hn).1) hsub hi hm hy).trans
    (mul_le_mul_of_nonneg_right (basis_bound hb hd hg hS hm) hε)

end CorrelationPrecision
