/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformLow

/-!
# Eighth-power increments with two derivative controls
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

variable {P Q : Poly} {d W : ℝ}
  {X Y : ℂ} {hX : ‖X‖ = 1} {hY : ‖Y‖ = 1}

local notation "E" => ev X Y hX hY

/-- The factors left after removing the first difference of an eighth power. -/
def factors (T U : Poly) := T ^ 2 * (T + U) * (T ^ 2 + U ^ 2) * (T ^ 4 + U ^ 4)

/-- One inverse increment for the eighth power filter. -/
def inverseStep (P Q : Poly) (k : ℕ) :=
  single (0 : Index) (((2 ^ k : ℕ) : ℂ) ^ 2) * Q * factors (low P Q k) (low P Q (k + 1))

/-- Half of the remainder, to be applied twice. -/
def half (P Q : Poly) (k : ℕ) := low P Q k ^ 4

theorem step (P Q : Poly) (k : ℕ) :
    half P Q k ^ 2 - half P Q (k + 1) ^ 2 = inverseStep P Q k * P := by
  let T := low P Q k
  let U := low P Q (k + 1)
  have h : T - U = single (0 : Index) (((2 ^ k : ℕ) : ℂ) ^ 2) * Q * T ^ 2 * P := by
    unfold U T
    rw [low]
    ring
  calc
    _ = (T - U) * (T + U) * (T ^ 2 + U ^ 2) * (T ^ 4 + U ^ 4) := by
      unfold half T U
      ring
    _ = _ := by rw [h]; unfold inverseStep factors T U; ring

theorem half_inside (hp : Inside P 1) (hq : Inside Q 1) (k : ℕ) :
    Inside (half P Q k) (36 * 2 ^ k) :=
  ((low_inside hp hq k).pow 4).mono (by omega)

theorem inverse_inside (hp : Inside P 1) (hq : Inside Q 1) (k : ℕ) :
    Inside (inverseStep P Q k) (36 * 2 ^ k) := by
  have h : Inside (single (0 : Index) (((2 ^ k : ℕ) : ℂ) ^ 2)) 0 :=
    inside_single (by simp [box, Prod.ext_iff])
  have hu := low_inside hp hq (k + 1)
  have ht := (low_inside hp hq k).mono
    (show 2 * 2 ^ k - 2 ≤ 2 * 2 ^ (k + 1) - 2 by rw [pow_succ]; omega)
  refine ((h.mul hq).mul ((((ht.pow 2).mul (ht.add hu)).mul
    ((ht.pow 2).add (hu.pow 2))).mul ((ht.pow 4).add (hu.pow 4)))).mono ?_
  rw [pow_succ]
  have : 0 < 2 ^ k := by positivity
  omega

theorem Jet.factors {e : Poly →ₐ[ℂ] ℂ} {t m : ℝ}
    (h : Jet e d P t m) (g : Jet e d Q t m) :
    Jet e d (TriangleUniform.factors P Q) (8 * t ^ 9) (72 * t ^ 8 * m) := by
  convert ((h.sq.mul (h.add g)).mul (h.sq.add g.sq)).mul (h.four.add g.four) using 1 <;>
    first | rfl | ring

/-- Uniform bounds suited to weighted Parseval at scale `W`. -/
def Control (e : Poly →ₐ[ℂ] ℂ) (d W : ℝ) (P : Poly) (B : ℝ) : Prop :=
  ‖e P‖ ^ 2 + ‖e (diff d P)‖ ^ 2 / W ^ 2 ≤ 3000 ^ 2 * B

private theorem control {e : Poly →ₐ[ℂ] ℂ} {b : ℝ} (hw : 0 < W)
    (h : Jet e d P (8 * b) (2400 * W * b)) : Control e d W P (b ^ 2) := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h.val 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h.slope 2
  unfold Control
  refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (sq_nonneg _))).trans ?_
  rw [show (2400 * W * b) ^ 2 / W ^ 2 = (2400 * b) ^ 2 by field_simp]
  nlinarith only [sq_nonneg b]

private theorem scalar {n p z t : ℝ}
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hz : 0 ≤ z) (hw : 0 < W)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : n ^ 2 * p ^ 2 * t ≤ 1)
    (hd : n * z ≤ 2 * W * (1 + n * p)) :
    let m := 8 * n ^ 2 * p * z
    t ^ 4 ≤ 8 * t ∧ 4 * t ^ 3 * m ≤ 2400 * W * t ∧
      n ^ 2 * p * (8 * t ^ 9) ≤ 8 * (n * t) ∧
      n ^ 2 * z * (8 * t ^ 9) + n ^ 2 * p * (72 * t ^ 8 * m) ≤ 2400 * W * (n * t) := by
  intro m
  have ht₁ (k : ℕ) (hk : 0 < k) : t ^ k ≤ t :=
    pow_le_of_le_one ht ht' (by omega)
  have hx : n * p * t ≤ 1 := by
    nlinarith only [mul_le_of_le_one_right (show 0 ≤ n ^ 2 * p ^ 2 * t by positivity) ht',
      hu, sq_nonneg (n * p * t - 1)]
  have hy : n * z * t ≤ 4 * W := by
    linarith only [mul_le_mul_of_nonneg_right hd ht, mul_le_mul_of_nonneg_left hx hw.le,
      mul_le_mul_of_nonneg_left ht' hw.le]
  have hm : m * t ≤ 32 * W := by
    unfold m
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ n * p * t by positivity),
      mul_le_mul_of_nonneg_left hx hw.le, mul_le_mul_of_nonneg_left hu hw.le]
  have hm₀ : 0 ≤ m := by unfold m; positivity
  refine ⟨by linarith [ht₁ 4 (by decide)], ?_, ?_, ?_⟩
  · linarith only [mul_le_mul hm (ht₁ 2 (by decide)) (by positivity) (by positivity),
      mul_nonneg hw.le ht]
  · linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hx (ht₁ 8 (by decide)) (by positivity) zero_le_one) hn]
  · linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hy (ht₁ 8 (by decide)) (by positivity) (by positivity)) hn,
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul hx hm (by positivity) zero_le_one) (ht₁ 6 (by decide))
        (by positivity) (by positivity)) hn,
      show 0 ≤ n * W * t by positivity]

theorem controls (h : ‖E P‖ ≤ 1) (ha : E Q = conj (E P))
    (hd : ‖E (diff d Q)‖ = ‖E (diff d P)‖) (k : ℕ) (hw : 0 < W)
    (hz : ((2 ^ k : ℕ) : ℝ) * ‖E (diff d P)‖ ≤
      2 * W * (1 + ((2 ^ k : ℕ) : ℝ) * ‖E P‖)) :
    Control E d W (half P Q k) ‖E (remainder P Q k)‖ ∧
      Control E d W (inverseStep P Q k) (((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E (remainder P Q k)‖) := by
  obtain ⟨t, ht, ht', hu, hr, h₁, h₂⟩ := jets h ha hd k
  obtain ⟨h₃,h₄,h₅,h₆⟩ := scalar (by positivity) (norm_nonneg _) (norm_nonneg _) hw ht ht' hu hz
  let A := single (0 : Index) (((2 ^ k : ℕ) : ℂ) ^ 2) * Q
  have hA : Jet E d A (((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E P‖)
      (((2 ^ k : ℕ) : ℝ) ^ 2 * ‖E (diff d P)‖) := by
    constructor
    · simp [A, ha]
    · simp [A, diff_mul, height, hd]
  have hb := hA.mul (h₁.factors h₂)
  rw [hr, ← mul_pow]
  exact ⟨control hw ⟨h₁.four.val.trans h₃, h₁.four.slope.trans h₄⟩,
    control hw ⟨hb.val.trans h₅, hb.slope.trans h₆⟩⟩
end

end TDCSG.Walls.TriangleUniform
