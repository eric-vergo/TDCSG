/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.MaskRightCriterion
public import TDCSG.Walls.MaskRightLower
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Fin.VecNotation

/-!
# Quadratic stability for a right isosceles triple of tap magnitudes

The two equal tap magnitudes and the hypotenuse have ratio
`1 : 1 : √2`. The estimate is uniform in phases and positions.
-/

namespace TDCSG.Walls.MaskRight

open MaskVariance (Step grad)

noncomputable section

private def steps (p q α β : ℂ) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) : Fin 4 → Step :=
  ![⟨3 * p - q, -(α ^ 3 / β), by simp [norm_pow, ha, hb]⟩,
    ⟨3 * q - p, -(β ^ 3 / α), by simp [norm_pow, ha, hb]⟩,
    ⟨p + q, α * β, by simp [ha, hb]⟩,
    ⟨-p - q, (α * β)⁻¹, by simp [norm_inv, ha, hb]⟩]

/-- For `X = α T_p`, `Y = β T_q`, and `U = XY`, the four moving steps are
`-X³/Y`, `-Y³/X`, `U`, and `U⁻¹`. The product of `X + Y - √2` with
`(X + Y + √2)(X² + Y² + 2 - 2U)` is `8U + X⁴ + Y⁴ - 2U² - 4`.
Here `X² + Y²` itself is the difference `(X/Y)(U - (-Y³/X))`. -/
private theorem identity (p q α β : ℂ) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1)
    (c : ℂ → ℂ) (x : ℂ) :
    let s : ℂ := (Real.sqrt 2 : ℝ)
    let S := steps p q α β ha hb
    let R (z : ℂ) := α * c (z + p) + β * c (z + q) - s * c z
    let Q (z : ℂ) := α * R (z + p) + β * R (z + q) + s * R z
    let F (z : ℂ) := Q (z - 2 * q) / (16 * β ^ 2)
    let G (z : ℂ) := 2 * Q (z - p - q) / (16 * (α * β)) - F z
    c x - walk S c x = grad (S 1) F x + grad (S 2) G x := by
  have hα : α ≠ 0 := norm_ne_zero_iff.mp (ha ▸ one_ne_zero)
  have hβ : β ≠ 0 := norm_ne_zero_iff.mp (hb ▸ one_ne_zero)
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [walk, grad, steps, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- The normalized right isosceles case, allowing a repeated location. -/
public theorem normalized {p q α β : ℂ} (hp : p ≠ 0 ∨ q ≠ 0) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1)
    {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖α * c (z + p) + β * c (z + q) - ((Real.sqrt 2 : ℝ) : ℂ) * c z‖ ≤ ε)
    (x : ℂ) : ‖c x‖ ^ 2 ≤ 32 * (2 + Real.sqrt 2) * ε * M := by
  let s : ℂ := (Real.sqrt 2 : ℝ)
  let S := steps p q α β ha hb
  let R (z : ℂ) := α * c (z + p) + β * c (z + q) - s * c z
  let Q (z : ℂ) := α * R (z + p) + β * R (z + q) + s * R z
  let F (z : ℂ) := Q (z - 2 * q) / (16 * β ^ 2)
  let G (z : ℂ) := 2 * Q (z - p - q) / (16 * (α * β)) - F z
  let D := (2 + Real.sqrt 2) * ε / 16
  have hs : ‖s‖ = Real.sqrt 2 := by simp [s, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
  have hS : ∃ i, (S i).shift ≠ 0 := by
    by_contra! h
    have h₀ : 3 * p - q = 0 := h 0
    have h₂ : p + q = 0 := h 2
    apply not_or.mpr ?_ hp
    simp only [not_ne_iff]
    constructor
    · linear_combination (h₀ + h₂) / 4
    · linear_combination (3 * h₂ - h₀) / 4
  have hQ (z : ℂ) : ‖Q z‖ ≤ (2 + Real.sqrt 2) * ε := by
    refine (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl) |>.trans ?_
    rw [norm_mul, norm_mul, norm_mul, ha, hb, hs, one_mul, one_mul]
    have hh := mul_le_mul_of_nonneg_left (he z) (Real.sqrt_nonneg 2)
    linarith only [he (z + p), he (z + q), hh]
  have hF (z : ℂ) : ‖F z‖ ≤ D := by
    dsimp only [F]
    rw [norm_div, norm_mul, h16, norm_pow, hb, one_pow, mul_one]
    exact div_le_div_of_nonneg_right (hQ _) (by positivity)
  have hG (z : ℂ) : ‖G z‖ ≤ 3 * D := by
    apply (norm_sub_le ..).trans
    rw [norm_div, norm_mul, norm_mul, norm_mul, h16, ha, hb, mul_one, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h := hF z
    dsimp only [D] at h ⊢
    linarith only [h, hQ (z - p - q)]
  have h := criterion S hS hc hm hF hG (identity p q α β ha hb c) x
  convert h using 1
  unfold D
  ring

/-- Quadratic stability for an arbitrary phase and common scale at each tap.
The first two weights have equal moduli and the third has `√2` times that modulus.
At least two of the three positions must differ. -/
public theorem bound {a b d u v w : ℂ} (hp : a ≠ d ∨ b ≠ d)
    (hv : ‖v‖ = ‖u‖) (hw : ‖w‖ = Real.sqrt 2 * ‖u‖)
    {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε)
    (x : ℂ) : ‖u‖ * ‖c x‖ ^ 2 ≤ 32 * (2 + Real.sqrt 2) * ε * M := by
  have hε := (norm_nonneg _).trans (he x)
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  by_cases hu : u = 0
  · rw [hu, norm_zero, zero_mul]
    positivity
  let s : ℂ := (Real.sqrt 2 : ℝ)
  let t : ℂ := -w / s
  have hs : ‖s‖ = Real.sqrt 2 := by simp [s, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs' : 0 < Real.sqrt 2 := by positivity
  have hs₀ : s ≠ 0 := norm_pos_iff.mp (hs ▸ hs')
  have ht : ‖t‖ = ‖u‖ := by
    dsimp only [t]
    rw [norm_div, norm_neg, hs, hw, mul_comm, mul_div_cancel_right₀ _ hs'.ne']
  have hu' := norm_pos_iff.mpr hu
  have ht₀ : t ≠ 0 := norm_pos_iff.mp (ht ▸ hu')
  have hα : ‖u / t‖ = 1 := by rw [norm_div, ht, div_self hu'.ne']
  have hβ : ‖v / t‖ = 1 := by rw [norm_div, ht, hv, div_self hu'.ne']
  have hpos : d - a ≠ 0 ∨ d - b ≠ 0 := by simpa [sub_ne_zero, ne_comm] using hp
  have he' (z : ℂ) : ‖(u / t) * c (z + (d - a)) + (v / t) * c (z + (d - b)) - s * c z‖ ≤
      ε / ‖u‖ := by
    rw [show (u / t) * c (z + (d - a)) + (v / t) * c (z + (d - b)) - s * c z =
        (u * c (z + d - a) + v * c (z + d - b) + w * c (z + d - d)) / t by
      have hst : s * t = -w := by dsimp [t]; field_simp
      simp only [add_sub_cancel_right, add_sub_assoc]
      field_simp [ht₀]
      linear_combination -c z * hst]
    rw [norm_div, ht]
    exact div_le_div_of_nonneg_right (he _) hu'.le
  have h := normalized hpos hα hβ hc hm he' x
  calc
    _ ≤ ‖u‖ * (32 * (2 + Real.sqrt 2) * (ε / ‖u‖) * M) :=
      mul_le_mul_of_nonneg_left h hu'.le
    _ = _ := by field_simp

/-- The right isosceles estimate on three distinct sites in finite-mask notation. -/
public theorem mask_bound {a b d : ℂ} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {w c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hv : ‖w b‖ = ‖w a‖) (hw : ‖w d‖ = Real.sqrt 2 * ‖w a‖)
    (he : ∀ z, ‖MaskPower.mask {a, b, d} w c z‖ ≤ ε) (x : ℂ) :
    ‖w a‖ * ‖c x‖ ^ 2 ≤ 32 * (2 + Real.sqrt 2) * ε * M := by
  refine bound (b := b) (Or.inl had) hv hw hc hm (fun z ↦ ?_) x
  have hn : a ∉ ({b, d} : Finset ℂ) := by simp [hab, had]
  simpa only [MaskPower.mask, Finset.sum_insert hn, Finset.sum_pair hbd, add_assoc] using he z

/-- On three distinct sites the admissible uniform natural powers start at
two. The obstruction already has fixed weights and positions. -/
public theorem power_iff (n : ℕ) :
    (∃ K : ℝ, 0 < K ∧ ∀ {a b d u v w : ℂ}, a ≠ b → a ≠ d → b ≠ d →
      ‖v‖ = ‖u‖ → ‖w‖ = Real.sqrt 2 * ‖u‖ →
      ∀ {c : ℂ → ℂ} {ε : ℝ}, Summable c → (∑' z, ‖c z‖) ≤ 1 →
      (∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) →
      ∀ x, ‖u‖ * ‖c x‖ ^ n ≤ K * ε) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨K, hK, hk⟩
    by_contra! hn
    obtain ⟨α, β, ha, hb, _, hl⟩ := fixed_lower
    obtain ⟨c, ε, _, hc, hm, he, hlt⟩ := hl K hK
    have h := hk (a := 1) (b := 3) (d := 0) (u := α) (v := β)
      (w := -((Real.sqrt 2 : ℝ) : ℂ)) (by norm_num) (by norm_num) (by norm_num)
      (hb.trans ha.symm) (by simp [ha, abs_of_nonneg (Real.sqrt_nonneg _)])
      hc hm (fun z ↦ by
        simpa only [sub_zero, neg_mul, sub_eq_add_neg, neg_zero, add_zero] using he z) 0
    rw [ha, one_mul] at h
    have h₀ := (hc.norm.le_tsum 0 (fun _ _ ↦ norm_nonneg _)).trans hm
    exact hlt.not_ge ((pow_one ‖c 0‖).symm.le.trans
      ((pow_le_pow_of_le_one (norm_nonneg _) h₀ (show n ≤ 1 by omega)).trans h))
  · intro hn
    refine ⟨32 * (2 + Real.sqrt 2), by positivity, ?_⟩
    intro a b d u v w _ had hbd hv hw c ε hc hm he x
    have hx := (hc.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm
    have h := bound (Or.inl had) hv hw hc hm he x
    rw [mul_one] at h
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hx hn)
      (norm_nonneg _)).trans h

end

end TDCSG.Walls.MaskRight
