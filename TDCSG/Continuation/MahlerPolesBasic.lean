/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerChain
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dirichlet quotients for polynomial Mahler sums
-/

@[expose] public section

open Polynomial Filter Set Topology

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles

variable {b : ℕ} {p : ℚ[X]} {k : ℤ} {s : ℂ}

/-- Dirichlet monomial at a positive integer. -/
def term (n : ℕ) (s : ℂ) : ℂ := Complex.exp (-s * Real.log n)

/-- Finite Dirichlet polynomial. We use polynomials with zero constant term. -/
def dirichlet (p : ℚ[X]) (s : ℂ) : ℂ :=
  ∑ n ∈ p.support, (p.coeff n : ℂ) * term n s

/-- Denominator for the sum over geometric scales. -/
def factor (b : ℕ) (s : ℂ) : ℂ := 1 - term b s

/-- Quotient with the usual convention for division by zero. -/
def quotient (b : ℕ) (p : ℚ[X]) (s : ℂ) : ℂ := dirichlet p s / factor b s

/-- Candidate poles, indexed in order of increasing imaginary part for `b ≥ 2`. -/
def mode (b : ℕ) (k : ℤ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * k / Real.log b

/-- Coefficient of the possible simple pole, including zero in case of cancellation. -/
def residue (b : ℕ) (p : ℚ[X]) (k : ℤ) : ℂ := dirichlet p (mode b k) / Real.log b

/-- Agreement on a punctured neighbourhood with a function analytic at the centre. -/
def Removable (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ g, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g

theorem log_pos (hb : 2 ≤ b) : 0 < Real.log b :=
  Real.log_pos (by exact_mod_cast (show 1 < b from hb))

theorem log_ne_zero (hb : 2 ≤ b) : (Real.log b : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (log_pos hb).ne'

theorem term_ne_zero (n : ℕ) (s : ℂ) : term n s ≠ 0 := Complex.exp_ne_zero _

theorem term_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : ℂ) :
    term (m * n) s = term m s * term n s := by
  simp only [term, Nat.cast_mul, Real.log_mul (by positivity : (m : ℝ) ≠ 0)
    (by positivity : (n : ℝ) ≠ 0), Complex.ofReal_add, mul_add, Complex.exp_add]

theorem term_pow (b j : ℕ) (s : ℂ) : term (b ^ j) s = term b s ^ j := by
  simp only [term, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.exp_nat_mul]
  congr 1
  ring

theorem norm_term_lt_one (hb : 2 ≤ b) (hs : 0 < s.re) : ‖term b s‖ < 1 := by
  rw [term, Complex.norm_exp, Real.exp_lt_one_iff, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (log_pos hb)

theorem factor_ne_zero (hb : 2 ≤ b) (hs : 0 < s.re) : factor b s ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  simpa [← he] using norm_term_lt_one hb hs

theorem term_mode (hb : 2 ≤ b) (k : ℤ) : term b (mode b k) = 1 := by
  rw [term, mode, neg_mul, div_mul_cancel₀ _ (log_ne_zero hb), Complex.exp_neg,
    Complex.exp_eq_one_iff.mpr ⟨k, mul_comm _ _⟩, inv_one]

theorem factor_mode (hb : 2 ≤ b) (k : ℤ) : factor b (mode b k) = 0 := by
  rw [factor, term_mode hb, sub_self]

theorem factor_eq_zero_iff (hb : 2 ≤ b) : factor b s = 0 ↔ ∃ k : ℤ, s = mode b k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ factor_mode hb k⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h).symm
  refine ⟨-k, (eq_div_iff (log_ne_zero hb)).mpr ?_⟩
  rw [Int.cast_neg, mul_neg, mul_comm _ (k : ℂ), ← hk]
  ring

theorem mode_re (b : ℕ) (k : ℤ) : (mode b k).re = 0 := by
  unfold mode
  generalize Real.log (b : ℝ) = t
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

/-- The Dirichlet polynomial is linear over the rationals at each fixed frequency. -/
def dirichletLinear (s : ℂ) : ℚ[X] →ₗ[ℚ] ℂ :=
  lsum fun n ↦ LinearMap.toSpanSingleton ℚ ℂ (term n s)

theorem dirichletLinear_apply (p : ℚ[X]) (s : ℂ) : dirichletLinear s p = dirichlet p s := by
  simp [dirichletLinear, lsum_apply, sum_def, Rat.smul_def, dirichlet]

theorem dirichlet_sub (p q : ℚ[X]) (s : ℂ) :
    dirichlet (p - q) s = dirichlet p s - dirichlet q s := by
  simp only [← dirichletLinear_apply, map_sub]

theorem dirichlet_C_mul_X_pow (c : ℚ) (n : ℕ) (s : ℂ) :
    dirichlet (C c * X ^ n) s = c * term n s := by
  rw [← dirichletLinear_apply, dirichletLinear, lsum_apply, C_mul_X_pow_eq_monomial,
    sum_monomial_index _ _ (by simp)]
  simp [Rat.smul_def]

theorem dirichlet_X_pow (n : ℕ) (s : ℂ) : dirichlet (X ^ n) s = term n s := by
  simpa using dirichlet_C_mul_X_pow 1 n s

theorem pos_of_mem_support (hp : p.coeff 0 = 0) {n : ℕ} (hn : n ∈ p.support) : 0 < n := by
  exact Nat.pos_of_ne_zero fun he ↦ mem_support_iff.mp hn (he ▸ hp)

/-- Substitution by a power multiplies the Dirichlet polynomial by one frequency. -/
theorem dirichlet_comp (hb : 0 < b) (hp : p.coeff 0 = 0) (s : ℂ) :
    dirichlet (p.comp (X ^ b)) s = dirichlet p s * term b s := by
  rw [← expand_eq_comp_X_pow, ← dirichletLinear_apply]
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum, map_sum, dirichlet, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, dirichletLinear_apply,
    dirichlet_C_mul_X_pow, Nat.mul_comm b n, term_mul (pos_of_mem_support hp hn) hb, mul_assoc]

/-- Absolute convergence on the right half-plane, summed in the original scale index. -/
theorem hasSum_quotient (hb : 2 ≤ b) (hp : p.coeff 0 = 0) (hs : 0 < s.re) :
    HasSum (fun j : ℕ ↦ dirichlet (p.comp (X ^ b ^ j)) s) (quotient b p s) := by
  refine ((hasSum_geometric_of_norm_lt_one (norm_term_lt_one hb hs)).mul_left
    (dirichlet p s)).congr_fun ?_
  intro j
  rw [dirichlet_comp (pow_pos (by omega : 0 < b) _) hp, term_pow]

theorem analyticAt_factor (b : ℕ) (s : ℂ) : AnalyticAt ℂ (factor b) s := by
  unfold factor term
  fun_prop

theorem analyticAt_dirichlet (p : ℚ[X]) (s : ℂ) : AnalyticAt ℂ (dirichlet p) s := by
  unfold dirichlet term
  fun_prop

theorem meromorphic_quotient (b : ℕ) (p : ℚ[X]) : Meromorphic (quotient b p) :=
  fun s ↦ (analyticAt_dirichlet p s).meromorphicAt.div (analyticAt_factor b s).meromorphicAt

theorem hasDerivAt_factor (hb : 2 ≤ b) (k : ℤ) :
    HasDerivAt (factor b) (Real.log b : ℂ) (mode b k) := by
  have h := (((hasDerivAt_id' (mode b k)).neg.mul_const (Real.log b : ℂ)).cexp).const_sub 1
  have he := term_mode hb k
  unfold term at he
  simpa only [Pi.neg_apply, he, one_mul, neg_one_mul, neg_neg] using! h



private theorem dslope_factor_ne_zero (hb : 2 ≤ b) (k : ℤ) :
    dslope (factor b) (mode b k) (mode b k) ≠ 0 := by
  rw [dslope_same, (hasDerivAt_factor hb k).deriv]
  exact log_ne_zero hb

/-- Clearing a single linear factor yields an analytic germ with the indicated value. -/
theorem cleared (hb : 2 ≤ b) (p : ℚ[X]) (k : ℤ) :
    ∃ g, AnalyticAt ℂ g (mode b k) ∧ g (mode b k) = residue b p k ∧
      (fun s ↦ (s - mode b k) * quotient b p s) =ᶠ[𝓝[≠] mode b k] g := by
  refine ⟨_, (analyticAt_dirichlet p _).div ((analyticAt_factor b _).dslope _)
    (dslope_factor_ne_zero hb k), ?_, ?_⟩
  · rw [Pi.div_apply, dslope_same, (hasDerivAt_factor hb k).deriv, residue]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Pi.div_apply, dslope_of_ne _ (show s ≠ _ from hs), slope_def_field, factor_mode hb,
      sub_zero, div_div_eq_mul_div, quotient, mul_div_assoc', mul_comm]

theorem tendsto_residue (hb : 2 ≤ b) (p : ℚ[X]) (k : ℤ) :
    Tendsto (fun s ↦ (s - mode b k) * quotient b p s) (𝓝[≠] mode b k) (𝓝 (residue b p k)) := by
  obtain ⟨_, ha, he, hg⟩ := cleared hb p k
  rw [← he]
  exact (ha.continuousAt.continuousWithinAt).congr' hg.symm

/-- A nonvanishing numerator gives order exactly minus one. -/
theorem simple_pole (hb : 2 ≤ b) (h : dirichlet p (mode b k) ≠ 0) :
    meromorphicOrderAt (quotient b p) (mode b k) = -1 := by
  obtain ⟨g, ha, he, hg⟩ := cleared hb p k
  change meromorphicOrderAt (quotient b p) (mode b k) = ((-1 : ℤ) : WithTop ℤ)
  refine (meromorphicOrderAt_eq_int_iff (meromorphic_quotient b p _)).mpr
    ⟨g, ha, by rw [he]; exact div_ne_zero h (log_ne_zero hb), ?_⟩
  filter_upwards [hg, self_mem_nhdsWithin] with s hs hn
  rw [← hs, smul_eq_mul, zpow_neg_one, inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)]

theorem tendsto_cobounded (hb : 2 ≤ b) (h : dirichlet p (mode b k) ≠ 0) :
    Tendsto (quotient b p) (𝓝[≠] mode b k) (Bornology.cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg (by
    rw [simple_pole hb h]
    exact WithTop.coe_lt_zero.mpr (by decide : (-1 : ℤ) < 0))

/-- A zero numerator is necessary and sufficient for a punctured analytic extension. -/
theorem removable_iff (hb : 2 ≤ b) :
    Removable (quotient b p) (mode b k) ↔ dirichlet p (mode b k) = 0 := by
  constructor
  · intro h
    by_contra hn
    have hh := (meromorphic_quotient b p _).meromorphicOrderAt_nonneg_iff.mpr h
    rw [simple_pole hb hn] at hh
    exact (not_lt_of_ge hh) (WithTop.coe_lt_zero.mpr (by decide : (-1 : ℤ) < 0))
  · intro h
    refine ⟨_, ((analyticAt_dirichlet p _).dslope (mode b k)).div
      ((analyticAt_factor b _).dslope _) (dslope_factor_ne_zero hb k), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : s ≠ mode b k := hs
    rw [Pi.div_apply, dslope_of_ne _ hn, dslope_of_ne _ hn, slope_def_field,
      slope_def_field, factor_mode hb, h, sub_zero, sub_zero,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr hn), quotient]

end TDCSG.Continuation.Mahler.Poles
