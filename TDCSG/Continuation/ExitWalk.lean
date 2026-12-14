/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ReturnResolvent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Marked returns and two absorbing barriers

Every word of length `t` in independent fair bits has weight `2⁻ᵗ`.
Keep exactly those words whose last step is the first visit to a barrier.
The quadratic function `barrier` controls the killed transition operator,
even for generating parameters a little above one.
-/

@[expose] public section

open Filter Topology Finset TDCSG.Continuation.ReturnResolvent

namespace TDCSG.Continuation.ExitWalk

noncomputable section

/-- A chronological word of steps. A true bit moves right. The empty word
hits precisely when the initial position is already a barrier. -/
def firstHit (N : ℕ) : (j t : ℕ) → (Fin t → Bool) → Prop
  | j, 0, _ => j = 0 ∨ j = N
  | j, t + 1, b => 0 < j ∧ j < N ∧ firstHit N (if b 0 then j + 1 else j - 1) t (Fin.tail b)

open scoped Classical in
/-- Probability of first hitting either end of `[0,N]` at exactly time `t` from `j`. -/
def mass (N j t : ℕ) : ℝ :=
  (∑ b : Fin t → Bool, if firstHit N j t b then (1 : ℝ) else 0) / 2 ^ t

variable {N j n a : ℕ} {z : ℝ}

theorem mass_nonneg (N j t : ℕ) : 0 ≤ mass N j t := by
  unfold mass
  refine div_nonneg (sum_nonneg ?_) (by positivity)
  intro b _
  split <;> simp

theorem mass_zero (N j : ℕ) : mass N j 0 = if j = 0 ∨ j = N then 1 else 0 := by
  by_cases h : j = 0 ∨ j = N <;> simp [mass, firstHit, h]

theorem mass_boundary (hj : j = 0 ∨ j = N) (t : ℕ) : mass N j (t + 1) = 0 := by
  rcases hj with rfl | rfl <;> simp [mass, firstHit]

theorem mass_step (hj : j + 2 ≤ N) (t : ℕ) :
    mass N (j + 1) (t + 1) = (mass N j t + mass N (j + 2) t) / 2 := by
  classical
  unfold mass
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, firstHit, Nat.succ_pos,
    show j + 1 < N by omega, true_and, Fin.cons_zero, Fin.tail_cons, ↓reduceIte,
    Bool.false_eq_true, Nat.add_sub_cancel, pow_succ]
  ring

/-- A weight for the error in the finite absorbing boundary problem. -/
def barrier (N j : ℕ) : ℝ := 1 + j * ((N : ℝ) - j)

/-- One-step contraction bound for the killed transition matrix. -/
def rate (N : ℕ) : ℝ := 1 - 1 / (1 + (N : ℝ) ^ 2)

theorem rate_nonneg (N : ℕ) : 0 ≤ rate N := by
  rw [rate, sub_nonneg, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (N : ℝ)]

theorem rate_lt_one (N : ℕ) : rate N < 1 :=
  sub_lt_self _ (by positivity)

theorem one_le_barrier (hj : j ≤ N) : 1 ≤ barrier N j :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hj)))

theorem barrier_step (hj : j + 2 ≤ N) :
    (barrier N j + barrier N (j + 2)) / 2 ≤ rate N * barrier N (j + 1) := by
  have he : (barrier N j + barrier N (j + 2)) / 2 = barrier N (j + 1) - 1 := by
    unfold barrier
    push_cast
    ring
  rw [he, rate, sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by positivity)]
  unfold barrier
  have h : (↑(j + 1) : ℝ) ≤ N := by exact_mod_cast (show j + 1 ≤ N by omega)
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) N),
    sq_nonneg (↑(j + 1) : ℝ)]

/-- Boundary values and interior equations of the first-hit transform. -/
structure Solution (N : ℕ) (z : ℝ) (f : ℕ → ℝ) : Prop where
  left : f 0 = 1
  right : f N = 1
  step : ∀ j, j + 2 ≤ N → f (j + 1) = z / 2 * (f j + f (j + 2))

private theorem partial_step (hj : j + 2 ≤ N) (z : ℝ) (m : ℕ) :
    ∑ t ∈ range (m + 1), mass N (j + 1) t * z ^ t =
      z / 2 * ((∑ t ∈ range m, mass N j t * z ^ t) +
        ∑ t ∈ range m, mass N (j + 2) t * z ^ t) := by
  rw [sum_range_succ', mass_zero, ite_eq_right (by omega), zero_mul, add_zero, ← sum_add_distrib,
    mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mass_step hj, pow_succ]
  ring

/-- The weighted truncation error contracts at every step, including the first. -/
theorem Solution.remainder {f : ℕ → ℝ} (hf : Solution N z f) (hz : 0 ≤ z)
    {C : ℝ} (hc : 0 ≤ C) (hC : ∀ j ≤ N, |f j| ≤ C) (m : ℕ) (hj : j ≤ N) :
    |(∑ t ∈ range m, mass N j t * z ^ t) - f j| ≤
      C * (z * rate N) ^ m * barrier N j := by
  have hr := rate_nonneg N
  induction m generalizing j with
  | zero =>
    simp only [range_zero, sum_empty, zero_sub, abs_neg, pow_zero, mul_one]
    exact (hC j hj).trans (le_mul_of_one_le_right hc (one_le_barrier hj))
  | succ m ih =>
    by_cases he : j = 0 ∨ j = N
    · have hb : f j = 1 := he.elim (fun h ↦ h.symm ▸ hf.left) (fun h ↦ h.symm ▸ hf.right)
      rw [sum_range_succ', hb, mass_zero, ite_eq_left he]
      simp only [mass_boundary he, zero_mul, sum_const_zero, pow_zero, one_mul, zero_add,
        sub_self, abs_zero]
      exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_barrier hj))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hi : i + 2 ≤ N := by omega
    rw [partial_step hi, hf.step i hi, ← mul_sub, add_sub_add_comm, abs_mul,
      abs_of_nonneg (show 0 ≤ z / 2 by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (ih (show i ≤ N by omega)) (ih hi))) (show 0 ≤ z / 2 by positivity))
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_left (barrier_step hi)
      (show 0 ≤ C * (z * rate N) ^ m * z by positivity) using 1 <;> ring

/-- Every solution is the generating function of the actual stopped paths. -/
theorem Solution.hasSum {f : ℕ → ℝ} (hf : Solution N z f) (hz : 0 ≤ z)
    (hr : z * rate N < 1) (hj : j ≤ N) :
    HasSum (fun t ↦ mass N j t * z ^ t) (f j) := by
  let C := ∑ i ∈ range (N + 1), |f i|
  have hc : 0 ≤ C := sum_nonneg fun i _ ↦ abs_nonneg _
  have hC (i : ℕ) (hi : i ≤ N) : |f i| ≤ C :=
    single_le_sum (f := fun i ↦ |f i|) (fun _ _ ↦ abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ mul_nonneg (mass_nonneg _ _ _) (by positivity)),
    tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ hf.remainder hz hc hC m hj)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg hz (rate_nonneg N)) hr).const_mul C).mul_const (barrier N j)

/-- Normalization is a consequence of the truncation bound at one. -/
theorem hasSum_mass (hj : j ≤ N) : HasSum (mass N j) 1 := by
  have h : Solution N 1 (fun _ ↦ 1) := ⟨rfl, rfl, fun _ _ ↦ by norm_num⟩
  simpa using h.hasSum zero_le_one (by simpa using rate_lt_one N) hj

section Algebra

variable {K : Type*} [Field K] {w u : K}

theorem parameter_eq (hw : w + 1 ≠ 0) (hy : 1 - parameter w ≠ 0) :
    ((1 + parameter w) / (1 - parameter w)) * (1 + w ^ 2) = 2 * w := by
  rw [div_mul_eq_mul_div, div_eq_iff hy, parameter]
  field_simp
  ring

private theorem kernel_step (hj : j + 2 ≤ N) (hu : u * (1 + w ^ 2) = 2 * w) :
    2 * kernel N (j + 1) w = u * (kernel N j w + kernel N (j + 2) w) := by
  unfold kernel
  rw [show N - j = N - (j + 2) + 2 by omega,
    show N - (j + 1) = N - (j + 2) + 1 by omega]
  simp only [pow_succ, div_eq_mul_inv]
  linear_combination -(w ^ j + w ^ (N - (j + 2))) * (1 + w ^ N)⁻¹ * hu

theorem kernel_double (w : K) :
    kernel (2 * (n + 1)) (2 * a) w = kernel (n + 1) a (w ^ 2) := by
  simp only [kernel, ← pow_mul, Nat.mul_sub]

end Algebra

/-- The complex kernel can also be used on a circular arc above the probability range. -/
theorem hasSum_kernel {w : ℂ} (hj : j ≤ N) (hz : 0 ≤ z) (hr : z * rate N < 1)
    (hd : 1 + w ^ N ≠ 0) (hu : (z : ℂ) * (1 + w ^ 2) = 2 * w) :
    HasSum (fun t ↦ mass N j t * z ^ t) (kernel N j w).re := by
  have hs : Solution N z (fun i ↦ (kernel N i w).re) := by
    refine ⟨by simp [kernel, hd], ?_, ?_⟩
    · simp [kernel, add_comm (w ^ N) 1, hd]
    intro i hi
    have h := congrArg Complex.re (kernel_step hi hu)
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
    linear_combination h / 2
  exact hs.hasSum hz hr hj

/-- The marked inverse is the first-exit generating function. Endpoints, the
origin of the return germ and a generating parameter of zero are included. -/
theorem hasSum_reading {w : ℝ} (ha : a ≤ n + 1) (hw : 0 ≤ w) :
    HasSum (fun t ↦ mass (2 * (n + 1)) (2 * a) t *
      ((1 + parameter w) / (1 - parameter w)) ^ t) (reading n a w) := by
  let z := (1 + parameter w) / (1 - parameter w)
  have hp : w + 1 ≠ 0 := by positivity
  have hy : 1 - parameter w ≠ 0 := by unfold parameter; linarith [sq_nonneg ((w - 1) / (w + 1))]
  have hu : z * (1 + w ^ 2) = 2 * w := parameter_eq hp hy
  have hz : 0 ≤ z := nonneg_of_mul_nonneg_left (hu.ge.trans' (by positivity)) (by positivity)
  have hz' : z ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + w ^ 2 by positivity)
    rw [hu, one_mul]
    nlinarith [sq_nonneg (w - 1)]
  have hr : z * rate (2 * (n + 1)) < 1 :=
    (mul_le_of_le_one_left (rate_nonneg _) hz').trans_lt (rate_lt_one _)
  have hd : 1 + (w : ℂ) ^ (2 * (n + 1)) ≠ 0 := by
    exact_mod_cast (show 1 + w ^ (2 * (n + 1)) ≠ 0 by positivity)
  have hs := hasSum_kernel (j := 2 * a) (by omega) hz hr hd (by exact_mod_cast hu)
  rw [reading_eq ha hp (by positivity), ← kernel_double]
  simpa only [kernel, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_div, Complex.ofReal_re] using hs

end

end TDCSG.Continuation.ExitWalk
