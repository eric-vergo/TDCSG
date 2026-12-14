/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# The dyadic exponential series on a closed half-plane

Dropping the first `k` terms leaves all frequencies divisible by `2^k`.
A geometric majorant works independently at each derivative order.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Continuation.NaturalBoundary

noncomputable section

variable {a : ℝ} {s : ℂ}

/-- The first frequency is two. -/
def freq (n : ℕ) : ℝ := 2 ^ (n + 1)

theorem freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

/-- A single summand of derivative order `j`. -/
def term (a : ℝ) (j n : ℕ) (s : ℂ) : ℂ :=
  (freq n : ℂ) ^ j * Complex.exp ((s - a) * freq n - Real.sqrt (freq n))

/-- The order-`j` series after omitting `k` terms. -/
def jet (a : ℝ) (k j : ℕ) (s : ℂ) : ℂ := ∑' n, term a j (n + k) s

/-- The series with proposed natural line `re s = a`. -/
def series (a : ℝ) : ℂ → ℂ := jet a 0 0

private def majorant (j n : ℕ) : ℝ :=
  ((2 * (j + 1)).factorial : ℝ) / freq n

private theorem summable_majorant (j k : ℕ) : Summable fun n ↦ majorant j (n + k) := by
  have h := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  simpa only [majorant, freq, div_eq_mul_inv, inv_pow, Nat.add_assoc] using
    ((summable_nat_add_iff (k + 1)).mpr h).mul_left ((2 * (j + 1)).factorial : ℝ)

private theorem norm_term_le (hs : s.re ≤ a) (j n : ℕ) : ‖term a j n s‖ ≤ majorant j n := by
  have h := freq_pos n
  have hpow := Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg (freq n)) (2 * (j + 1))
  rw [pow_mul, Real.sq_sqrt h.le, pow_succ, div_le_iff₀ (by positivity)] at hpow
  rw [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h.le, Complex.norm_exp]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  calc
    _ ≤ freq n ^ j * Real.exp (-Real.sqrt (freq n)) := by
      gcongr
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) h.le]
    _ ≤ majorant j n := by
      rw [majorant, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h, mul_comm
        (↑(2 * (j + 1)).factorial : ℝ)]
      exact hpow

theorem summable_term (hs : s.re ≤ a) (j k : ℕ) : Summable fun n ↦ term a j (n + k) s :=
  (summable_majorant j k).of_norm_bounded fun n ↦ norm_term_le hs j (n + k)

/-- The same explicit tail estimate holds on the boundary. -/
theorem norm_jet_le (hs : s.re ≤ a) (k j : ℕ) :
    ‖jet a k j s‖ ≤ ((2 * (j + 1)).factorial : ℝ) / 2 ^ k := by
  refine (norm_tsum_le_tsum_norm (summable_term hs j k).norm).trans ?_
  refine ((summable_term hs j k).norm.tsum_le_tsum
    (fun n ↦ norm_term_le hs j (n + k)) (summable_majorant j k)).trans_eq ?_
  have he (n : ℕ) : majorant j (n + k) =
      (((2 * (j + 1)).factorial : ℝ) / 2 ^ (k + 1)) * (2⁻¹) ^ n := by
    rw [majorant, freq, Nat.add_assoc, pow_add, inv_pow]
    field_simp
  simp_rw [he]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  field_simp
  ring

theorem uniform_jet (a : ℝ) (k j : ℕ) :
    TendstoUniformlyOn (fun N s ↦ ∑ n ∈ Finset.range N, term a j (n + k) s)
      (jet a k j) atTop {s | s.re ≤ a} :=
  tendstoUniformlyOn_tsum_nat (f := fun n ↦ term a j (n + k)) (summable_majorant j k)
    (fun n _ hs ↦ norm_term_le hs j (n + k))

theorem hasDerivAt_term (a : ℝ) (j n : ℕ) (s : ℂ) :
    HasDerivAt (term a j n) (term a (j + 1) n s) s := by
  have h := ((((hasDerivAt_id' s).sub_const (a : ℂ)).mul_const (freq n : ℂ)).sub_const
    (Real.sqrt (freq n) : ℂ)).cexp.const_mul ((freq n : ℂ) ^ j)
  convert! h using 1
  simp only [term, pow_succ, one_mul]
  ring

theorem continuousOn_jet (a : ℝ) (k j : ℕ) :
    ContinuousOn (jet a k j) {s | s.re ≤ a} :=
  continuousOn_tsum (f := fun n ↦ term a j (n + k))
    (fun n s _ ↦ (hasDerivAt_term a j (n + k) s).continuousAt.continuousWithinAt)
    (summable_majorant j k) (fun n _ hs ↦ norm_term_le hs j (n + k))

theorem isOpen_left (a : ℝ) : IsOpen {s : ℂ | s.re < a} :=
  isOpen_lt Complex.continuous_re continuous_const

theorem convex_left (a : ℝ) : Convex ℝ {s : ℂ | s.re < a} :=
  convex_halfSpace_lt Complex.reLm.isLinear a

theorem hasDerivAt_jet (hs : s.re < a) (k j : ℕ) :
    HasDerivAt (jet a k j) (jet a k (j + 1) s) s :=
  hasDerivAt_tsum_of_isPreconnected (g := fun n ↦ term a j (n + k))
    (g' := fun n ↦ term a (j + 1) (n + k)) (summable_majorant (j + 1) k)
    (isOpen_left a) (convex_left a).isPreconnected (fun _ _ _ ↦ hasDerivAt_term ..)
    (fun n _ hy ↦ norm_term_le (le_of_lt hy) (j + 1) (n + k)) hs
    (summable_term hs.le j k) hs

theorem analyticOnNhd_series (a : ℝ) : AnalyticOnNhd ℂ (series a) {s | s.re < a} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs ↦ (hasDerivAt_jet hs 0 0).differentiableAt.differentiableWithinAt) (isOpen_left a)

theorem iteratedDeriv_jet (a : ℝ) (k j : ℕ) :
    EqOn (iteratedDeriv j (jet a k 0)) (jet a k j) {s | s.re < a} := by
  induction j with
  | zero => intro s _; simp
  | succ j ih =>
    intro s hs
    rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem ((isOpen_left a).mem_nhds hs)).deriv_eq]
    exact (hasDerivAt_jet hs k j).deriv

/-- The `j`th derivative admits a continuous extension to the whole closed half-plane. -/
theorem continuous_extension (a : ℝ) (j : ℕ) :
    ∃ g, ContinuousOn g {s : ℂ | s.re ≤ a} ∧ EqOn g (iteratedDeriv j (series a))
      {s | s.re < a} :=
  ⟨jet a 0 j, continuousOn_jet a 0 j, (iteratedDeriv_jet a 0 j).symm⟩

theorem series_eq (hs : s.re ≤ a) (k : ℕ) :
    series a s = ∑ n ∈ Finset.range k, term a 0 n s + jet a k 0 s := by
  have h : Summable fun n ↦ term a 0 n s := summable_term hs 0 0
  exact (h.sum_add_tsum_nat_add k).symm

end

end TDCSG.Continuation.NaturalBoundary
