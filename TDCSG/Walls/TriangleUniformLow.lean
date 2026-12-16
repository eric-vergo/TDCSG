/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformSlope

/-!
# Dyadic derivative bounds through the logistic recurrence
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {P Q : Poly} {d : ℝ}
  {X Y : ℂ} {hX : ‖X‖ = 1} {hY : ‖Y‖ = 1}

local notation "E" => ev X Y hX hY

private theorem low_step {k : ℕ} {t : ℝ} (ht : E (low P Q k) = t)
    (ha : E Q = conj (E P)) :
    E (low P Q (k + 1)) = ((t * (1 - ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E P‖ ^ 2 * t) : ℝ) : ℂ) := by
  simp only [low, map_mul, map_sub, map_one, ht, ha, ev_single, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    Complex.ofReal_pow, Complex.ofReal_natCast, Prod.fst_zero, Prod.snd_zero, zpow_zero]
  ring

private theorem contraction {k : ℕ} {t : ℝ} (ht : E (low P Q k) = t)
    (ha : E Q = conj (E P)) (ht₀ : 0 ≤ t)
    (hu : ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E P‖ ^ 2 * t ≤ 1) :
    ‖1 - 2 * ((2 ^ k : ℕ) : ℂ) ^ 2 * E (Q * P) * E (low P Q k)‖ ≤ 1 := by
  let r := ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E P‖ ^ 2 * t
  have hr : 0 ≤ r := by unfold r; positivity
  change r ≤ 1 at hu
  rw [show 1 - 2 * ((2 ^ k : ℕ) : ℂ) ^ 2 * E (Q * P) * E (low P Q k) =
      ((1 - 2 * r : ℝ) : ℂ) by
    simp only [map_mul, ha, ht, r, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- No inverse symbol occurs in differentiating a doubling step. -/
theorem diff_low (h : ‖E P‖ ≤ 1) (ha : E Q = conj (E P)) (k : ℕ) :
    ‖E (diff d (low P Q k))‖ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E (diff d (Q * P))‖ := by
  induction k with
  | zero => simp [low]
  | succ k ih =>
    obtain ⟨t, ht, ht₀, ht₁, hu⟩ := low_bounds h ha k
    have he : ‖E (low P Q k)‖ ≤ 1 := by
      rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀]
      exact ht₁
    have hid : E (diff d (low P Q (k + 1))) =
        (1 - 2 * ((2 ^ k : ℕ) : ℂ) ^ 2 * E (Q * P) * E (low P Q k)) * E (diff d (low P Q k)) -
          E (low P Q k) ^ 2 * (((2 ^ k : ℕ) : ℂ) ^ 2 * E (diff d (Q * P))) := by
      rw [low, mul_assoc (single _ _) Q P, diff_mul, diff_sub, diff_one, diff_mul,
        diff_mul (Q := Q * P), diff_single]
      simp only [map_zero, map_sub, map_one, map_mul, map_add, ev_single, height,
        Prod.snd_zero, Prod.fst_zero, Int.cast_zero, zpow_zero, mul_zero, sub_zero,
        Complex.ofReal_zero, zero_mul]
      ring
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    refine (add_le_add (mul_le_mul (contraction ht ha ht₀ hu) ih (norm_nonneg _) zero_le_one)
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) he))).trans ?_
    rw [pow_succ (2 : ℕ) k, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [show 0 ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E (diff d (Q * P))‖ by positivity]

/-- Bounds on the value and on one logarithmic derivative at a torus point. -/
structure Jet (e : Poly →ₐ[ℂ] ℂ) (d : ℝ) (P : Poly) (x y : ℝ) : Prop where
  val : ‖e P‖ ≤ x
  slope : ‖e (diff d P)‖ ≤ y

variable {e : Poly →ₐ[ℂ] ℂ} {x y a b : ℝ}

theorem Jet.mul (h : Jet e d P x y) (g : Jet e d Q a b) :
    Jet e d (P * Q) (x * a) (y * a + x * b) := by
  have hx := (norm_nonneg _).trans h.val
  have hy := (norm_nonneg _).trans h.slope
  constructor
  · rw [map_mul, norm_mul]
    exact mul_le_mul h.val g.val (norm_nonneg _) hx
  · rw [diff_mul, map_add, map_mul, map_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul h.slope g.val (norm_nonneg _) hy)
      (mul_le_mul h.val g.slope (norm_nonneg _) hx)

theorem Jet.add (h : Jet e d P x y) (g : Jet e d Q a b) :
    Jet e d (P + Q) (x + a) (y + b) := by
  constructor
  · rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add h.val g.val)
  · rw [diff_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add h.slope g.slope)

theorem Jet.sq (h : Jet e d P x y) : Jet e d (P ^ 2) (x ^ 2) (2 * x * y) := by
  rw [_root_.sq, _root_.sq, show 2 * x * y = y * x + x * y by ring]
  exact h.mul h

theorem Jet.four (h : Jet e d P x y) : Jet e d (P ^ 4) (x ^ 4) (4 * x ^ 3 * y) := by
  convert h.sq.sq using 1 <;> ring

/-- Control two successive low-pass factors with one common derivative bound. -/
theorem jets (h : ‖E P‖ ≤ 1) (ha : E Q = conj (E P))
    (hd : ‖E (diff d Q)‖ = ‖E (diff d P)‖) (k : ℕ) :
    let n : ℝ := (2 ^ k : ℕ)
    let m := 8 * n ^ 2 * ‖E P‖ * ‖E (diff d P)‖
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ n ^ 2 * ‖E P‖ ^ 2 * t ≤ 1 ∧
      ‖E (remainder P Q k)‖ = t ^ 2 ∧
      Jet E d (low P Q k) t m ∧ Jet E d (low P Q (k + 1)) t m := by
  intro n m
  obtain ⟨t, ht, ht₀, ht₁, hu⟩ := low_bounds h ha k
  have hq : Jet E d Q ‖E P‖ ‖E (diff d P)‖ :=
    ⟨by rw [ha, Complex.norm_conj], hd.le⟩
  have hp : Jet E d P ‖E P‖ ‖E (diff d P)‖ := ⟨le_rfl, le_rfl⟩
  have h₁ := (diff_low (d := d) h ha (k + 1)).trans
    (mul_le_mul_of_nonneg_left (hq.mul hp).slope (by positivity))
  rw [pow_succ (2 : ℕ) k, Nat.cast_mul, Nat.cast_ofNat] at h₁
  have h₂ := (diff_low (d := d) h ha k).trans
    (mul_le_mul_of_nonneg_left (hq.mul hp).slope (by positivity))
  refine ⟨t, ht₀, ht₁, hu, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [remainder, map_pow, norm_pow, ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀]
  · unfold m n
    linarith only [h₂, show 0 ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E P‖ * ‖E (diff d P)‖ by positivity]
  · rw [low_step ht ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht₀ (sub_nonneg.mpr hu))]
    exact mul_le_of_le_one_right ht₀ (sub_le_self _ (by positivity))
  · unfold m n
    linarith only [h₁]
end

end TDCSG.Walls.TriangleUniform
