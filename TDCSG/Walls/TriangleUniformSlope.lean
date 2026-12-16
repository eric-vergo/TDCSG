/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterSymbol

/-!
# Tilted derivatives of the three-term symbol
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

/-- The normalized estimate after ordering the taps. Only the sites of the
two largest taps have to differ. -/
def Ordered (K : ℝ) : Prop :=
  ∀ {u v w p q : ℂ}, p ≠ 0 → 0 < ‖w‖ → ‖w‖ ≤ ‖v‖ → ‖v‖ ≤ ‖u‖ →
    ‖u‖ < ‖v‖ + ‖w‖ → ‖u‖ + ‖v‖ + ‖w‖ = 1 →
    ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
      ∀ x, ‖f x‖ ^ 3 ≤ K * M ^ 2 * ε

/-- The transverse coordinate at slope `d`. -/
def height (d : ℝ) (i : Index) : ℝ := i.2 - d * i.1

/-- Logarithmic differentiation on the character lattice. -/
def diff (d : ℝ) (P : Poly) : Poly :=
  ofCoeff (Finsupp.onFinset P.coeff.support (fun i ↦ (height d i : ℂ) * P.coeff i)
    (fun _ hi ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)))

variable {P Q : Poly} {d : ℝ}

@[simp] theorem diff_coeff (i : Index) :
    (diff d P).coeff i = (height d i : ℂ) * P.coeff i := rfl

@[simp] theorem diff_single (i : Index) (z : ℂ) :
    diff d (single i z) = single i ((height d i : ℂ) * z) := by
  ext j
  by_cases h : i = j <;> simp [h]

@[simp] theorem diff_one : diff d 1 = 0 := by
  rw [one_def, diff_single]
  simp [height]

@[simp] theorem diff_zero : diff d 0 = 0 := by ext; simp

@[simp] theorem diff_add : diff d (P + Q) = diff d P + diff d Q := by
  ext
  simp [mul_add]

@[simp] theorem diff_sub : diff d (P - Q) = diff d P - diff d Q := by
  ext
  simp [mul_sub]

theorem diff_mul : diff d (P * Q) = diff d P * Q + P * diff d Q := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [add_mul, diff_add, ih₁, ih₂, diff_add, add_mul, add_mul]; abel
  | single i z =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [mul_add, diff_add, ih₁, ih₂, diff_add, mul_add, mul_add]; abel
    | single j w =>
      rw [single_mul_single, diff_single, diff_single, diff_single, single_mul_single,
        single_mul_single, ← single_add]
      congr 1
      simp only [height, Prod.fst_add, Prod.snd_add, Int.cast_add]
      push_cast
      ring

variable {X Y : ℂ} {hX : ‖X‖ = 1} {hY : ‖Y‖ = 1}
  {u v w : ℂ} {a b c : ℝ}

theorem diff_symbol : ev X Y hX hY (diff d (symbol u v w)) =
    w * Y - (d : ℂ) * (v * X) := by
  simp [symbol, height]
  ring

theorem norm_diff_dual :
    ‖ev X Y hX hY (diff d (dual u v w))‖ = ‖ev X Y hX hY (diff d (symbol u v w))‖ := by
  rw [diff_symbol, ← Complex.norm_conj (w * Y - _), ← norm_neg (conj _)]
  congr 1
  simp [dual, height, Complex.inv_eq_conj hX, Complex.inv_eq_conj hY]
  ring

private theorem tilt_identity {z y : ℂ} (hz : ‖z‖ = b) (hy : ‖y‖ = c) (hb : 0 < b) :
    b * ‖y - ((c / b : ℝ) : ℂ) * z‖ ^ 2 =
      c * ((b + c) ^ 2 - ‖z + y‖ ^ 2) := by
  have hz' := congrArg (fun x ↦ x ^ 2) hz
  have hy' := congrArg (fun x ↦ x ^ 2) hy
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im] at hz' hy' ⊢
  field_simp
  linear_combination (c ^ 2 + b * c) * hz' + (b ^ 2 + b * c) * hy'

/-- At the two roots the tilted derivative vanishes with the square root of
the triangle gap. Away from them the symbol error enters linearly. -/
theorem tilt (hc : 0 < c) (hcb : c ≤ b) (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c) :
    ‖ev X Y hX hY (diff (c / b) (symbol u v w))‖ ^ 2 ≤
      4 * c * (b + c - a + ‖ev X Y hX hY (symbol u v w)‖) := by
  have hb : 0 < b := hc.trans_le hcb
  have hz : ‖v * X‖ = b := by rw [norm_mul, hv, hX, mul_one]
  have hy : ‖w * Y‖ = c := by rw [norm_mul, hw, hY, mul_one]
  rw [diff_symbol, symbol_ev, add_assoc]
  apply le_of_mul_le_mul_left _ hb
  rw [tilt_identity hz hy hb]
  have ht := norm_add_le (v * X) (w * Y)
  rw [hz, hy] at ht
  have ha := norm_sub_le (u + (v * X + w * Y)) (v * X + w * Y)
  rw [add_sub_cancel_right, hu] at ha
  have hh := mul_le_mul (show b + c - ‖v * X + w * Y‖ ≤
      b + c - a + ‖u + (v * X + w * Y)‖ by linarith)
    (show b + c + ‖v * X + w * Y‖ ≤ 4 * b by linarith)
    (by positivity) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hh hc.le]

/-- Effective transverse width of the inverse. -/
def width (n a b c : ℝ) := 1 + √(n * c) + n * √(c * (b + c - a))

theorem tilt_scale {n p : ℝ} (hn : 0 ≤ n) (hc : 0 < c) (hg : a < b + c)
    (hp : 0 ≤ p) {z : ℝ} (hz : z ^ 2 ≤ 4 * c * (b + c - a + p)) :
    n * z ≤ 2 * width n a b c * (1 + n * p) := by
  have h₁ : n * c + (n * √(c * (b + c - a))) ^ 2 ≤ (width n a b c) ^ 2 := by
    unfold width
    nlinarith [Real.sqrt_nonneg (n*c), Real.sq_sqrt (show 0 ≤ n * c by positivity),
      show 0 ≤ n * √(c * (b + c - a)) by positivity,
      show 0 ≤ √(n * c) * (n * √(c * (b + c - a))) by positivity]
  have h₂ : n * c * (n * p) + (n * √(c * (b + c - a))) ^ 2 ≤
      width n a b c ^ 2 * (1 + n * p) ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    have h₃ : 1 ≤ (1 + n * p) ^ 2 := one_le_pow₀ (by simp [mul_nonneg hn hp])
    rw [add_mul (n * c)]
    exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hn hp]) (by positivity))
      (le_mul_of_one_le_right (sq_nonneg _) h₃)
  rw [mul_pow n (√_), Real.sq_sqrt (mul_nonneg hc.le (sub_nonneg.mpr hg.le))] at h₂
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by unfold width; positivity)
  linarith only [h₂, mul_le_mul_of_nonneg_left hz (sq_nonneg n)]

end

end TDCSG.Walls.TriangleUniform
