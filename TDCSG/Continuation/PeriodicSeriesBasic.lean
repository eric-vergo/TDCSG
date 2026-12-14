/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Periodic

/-!
# Complex powers and periodic primitives

The spatial derivative shifts the spectral parameter by one. The real mean value
bound on a unit interval gives a rising factorial at every difference order.
-/

@[expose] public section

open Filter Set Finset Topology

namespace TDCSG.Continuation.PeriodicSeries

noncomputable section

variable {q b k : ℕ} {a : ℕ → ℂ} {s : ℂ}

/-- One period has sum zero. We store the entry at zero, used in summation by parts. -/
structure Centered (q : ℕ) (a : ℕ → ℂ) : Prop where
  pos : 0 < q
  periodic : Function.Periodic a q
  total : ∑ n ∈ range q, a n = 0

/-- Indefinite sum starting at index one. -/
def accum (a : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range n, a (i + 1)

/-- Subtract the mean of the accum sums to allow another summation by parts. -/
def primitive (q : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  accum a n - (∑ i ∈ range q, accum a i) / q

/-- Unit forward differences, with the sign chosen so the first is positive for real
positive exponents. -/
def delta : ℕ → ℂ → ℝ → ℂ
  | 0, s, x => (x : ℂ) ^ (-s)
  | k + 1, s, x => delta k s x - delta k s (x + 1)

/-- Modulus of the rising factorial. -/
def rising : ℕ → ℂ → ℝ
  | 0, _ => 1
  | k + 1, s => ‖s‖ * rising k (s + 1)

/-- A series of differences with given coefficients, indexed from one. -/
def series (k : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, a (n + 1) * delta k s (n + 1)

/-- Boundary terms after repeated summation by parts. -/
def boundary (q : ℕ) (a : ℕ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  -∑ j ∈ range k, ((primitive q)^[j + 1] a) 0 * delta j s 1

/-- The chart at precision order `k`, defined by an absolutely convergent sum on
`1 < s.re + k`. -/
def chart (q : ℕ) (a : ℕ → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  boundary q a k s + series k ((primitive q)^[k] a) s

/-- Use one sufficiently deep chart at each point. -/
def entire (q : ℕ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  chart q a (⌊|s.re|⌋₊ + 2) s


theorem primitive_sub (q : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    primitive q a (n + 1) - primitive q a n = a (n + 1) := by
  simp [primitive, accum, sum_range_succ]

theorem Centered.next (h : Centered q a) : Centered q (primitive q a) := by
  refine ⟨h.pos, ?_, ?_⟩
  · have hz : accum a q = 0 := by
      have he := (sum_range_succ a q).symm.trans (sum_range_succ' a q)
      rw [h.total, show a q = a 0 by simpa using h.periodic 0] at he
      exact (add_right_cancel he.symm : accum a q = 0)
    intro n
    have he : accum a (n + q) = accum a n := by
      rw [add_comm, accum, sum_range_add, show ∑ i ∈ range q, a (i + 1) = 0 from hz, zero_add]
      apply sum_congr rfl
      intro i _
      rw [add_comm q i, add_right_comm, h.periodic]
    simp only [PeriodicSeries.primitive, he]
  · have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
    simp [PeriodicSeries.primitive, sum_sub_distrib, mul_div_cancel₀ _ hq]

theorem Centered.iterate (h : Centered q a) (k : ℕ) :
    Centered q ((primitive q)^[k] a) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.next

theorem periodic_bound (hq : 0 < q) (ha : Function.Periodic a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖a n‖ ≤ C := by
  refine ⟨∑ i ∈ range q, ‖a i‖, by positivity, fun n ↦ ?_⟩
  rw [← ha.map_mod_nat n]
  exact single_le_sum (f := fun i ↦ ‖a i‖) (fun i _ ↦ norm_nonneg _)
    (mem_range.mpr (Nat.mod_lt n hq))

theorem rising_nonneg (k : ℕ) (s : ℂ) : 0 ≤ rising k s := by
  induction k generalizing s with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (norm_nonneg _) (ih _)

theorem continuous_rising (k : ℕ) : Continuous (rising k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact continuous_norm.mul (ih.comp (continuous_id.add continuous_const))

theorem differentiable_delta (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s ↦ delta k s x) := by
  induction k generalizing x with
  | zero =>
    exact differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  | succ k ih => exact (ih hx).sub (ih (show 0 < x + 1 by positivity))

theorem hasDerivAt_delta (k : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (delta k s) (-s * delta k (s + 1) x) x := by
  induction k generalizing x with
  | zero =>
    have hd := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s)
      (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal
    simpa only [delta, id, mul_one, neg_add, sub_eq_add_neg] using hd
  | succ k ih =>
    have hd := (ih hx).fun_sub ((ih (show 0 < x + 1 by positivity)).scomp x
      ((hasDerivAt_id' x).add_const 1))
    simpa only [delta, mul_sub, one_smul, Function.comp_def] using hd

/-- The exact rising-factorial bound, obtained by iterating a one-dimensional
mean value estimate. The real part restriction permits a decreasing majorant. -/
theorem norm_delta_le (k : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) (hs : 0 ≤ s.re + k) :
    ‖delta k s x‖ ≤ rising k s * x ^ (-(s.re + k)) := by
  induction k generalizing s x with
  | zero => simp [delta, rising, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  | succ k ih =>
    have he : s.re + (↑(k + 1 : ℕ) : ℝ) = (s + 1).re + k := by simp; ring
    rw [he] at hs ⊢
    rw [delta, norm_sub_rev, rising]
    let C := ‖s‖ * rising k (s + 1) * x ^ (-((s + 1).re + k))
    have hb (t : ℝ) (ht : t ∈ Set.Ico x (x + 1)) :
        ‖-s * delta k (s + 1) t‖ ≤ C := by
      rw [norm_mul, norm_neg]
      unfold C
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ih (s + 1) (hx.trans_le ht.1) hs).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx ht.1 (neg_nonpos.mpr hs))
          (rising_nonneg _ _))) (norm_nonneg _)
    simpa only [add_sub_cancel_left, mul_one] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht ↦ (hasDerivAt_delta k s (hx.trans_le ht.1)).hasDerivWithinAt)
        hb (x + 1) (Set.right_mem_Icc.mpr (by linarith))

end

end TDCSG.Continuation.PeriodicSeries
