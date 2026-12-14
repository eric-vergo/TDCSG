/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Recovery with two partially distinguishable environment records

Use the underlying real inner product of the decoder ancilla after making the
record overlap real. Each pair of columns is the projection of a decoding
isometry to the correct logical output, so it is contractive. Real contractivity
suffices for the upper bounds. The attaining rotations preserve complex
orthonormality when applied to a complex orthonormal pair.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace TDCSG.Physics.RecordHolonomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U V : H × H} {a b d e p q r : ℝ}

/-- Evaluate a two-column operator on real coordinates. -/
def mix (U : H × H) (a b : ℝ) : H := a • U.1 + b • U.2

/-- The correct-output columns can lose norm to wrong outputs. -/
def Contractive (U : H × H) : Prop := ∀ a b, ‖mix U a b‖ ^ 2 ≤ a ^ 2 + b ^ 2

/-- An orthonormal pair with respect to the real inner product. -/
def Frame (U : H × H) : Prop := ∀ a b c d, ⟪mix U a b, mix U c d⟫_ℝ = a * c + b * d

/-- Rotate the column pair by a unit vector. -/
def turn (p q : ℝ) (U : H × H) : H × H := (mix U p (-q), mix U q p)

/-- Real trace pairing of the cross block with rows (a,b) and (d,e). -/
def score (a b d e : ℝ) (U V : H × H) : ℝ :=
  a * ⟪U.1, V.1⟫_ℝ + b * ⟪U.1, V.2⟫_ℝ + d * ⟪U.2, V.1⟫_ℝ + e * ⟪U.2, V.2⟫_ℝ

/-- Loss of alignment, half the squared Hilbert–Schmidt distance for isometries. -/
def miss (p q : ℝ) (U V : H × H) : ℝ := 2 - score p q (-q) p U V

theorem Frame.contractive (h : Frame U) : Contractive U := by
  intro a b
  rw [← real_inner_self_eq_norm_sq, h]
  exact le_of_eq (by ring)

theorem mix_turn (p q : ℝ) (U : H × H) (x y : ℝ) :
    mix (turn p q U) x y = mix U (p * x + q * y) (p * y - q * x) := by
  simp only [turn, mix]
  module

theorem Frame.turned (h : Frame U) (hp : p ^ 2 + q ^ 2 = 1) :
    Frame (turn p q U) := by
  intro x y z w
  rw [mix_turn, mix_turn, h]
  linear_combination (x * z + y * w) * hp

theorem Contractive.turned (h : Contractive U) (hp : p ^ 2 + q ^ 2 = 1) :
    Contractive (turn p q U) := by
  intro x y
  rw [mix_turn]
  refine (h _ _).trans (le_of_eq ?_)
  linear_combination (x ^ 2 + y ^ 2) * hp

private theorem mix_bound (hU : Contractive U) (hV : Contractive V) (x y : ℝ) :
    ⟪mix U x y, mix V x y⟫_ℝ ≤ x ^ 2 + y ^ 2 := by
  have h := sq_nonneg ‖mix U x y - mix V x y‖
  rw [norm_sub_sq_real] at h
  linarith [hU x y, hV x y]

theorem miss_nonneg (hU : Contractive U) (hV : Contractive V) (hp : p ^ 2 + q ^ 2 = 1) :
    0 ≤ miss p q U V := by
  have h := mix_bound (hU.turned hp) hV
  have h₁ := h 1 0
  have h₂ := h 0 1
  simp [mix, turn, inner_add_left, real_inner_smul_left] at h₁ h₂
  unfold miss score
  linarith

private theorem trace_sq (hp : p ^ 2 + q ^ 2 = 1)
    (ha : a + e = r * p) (hb : b - d = r * q) :
    a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 + 2 * (a * e - b * d) = r ^ 2 := by
  linear_combination (a + e + r * p) * ha + (b - d + r * q) * hb + r ^ 2 * hp

/-- A quantitative polar bound. The determinant divided by the trace norm
is a lower bound for the smaller singular value. -/
theorem edge_deficit (hU : Contractive U) (hV : Contractive V) (hp : p ^ 2 + q ^ 2 = 1)
    (hr : 0 < r) (ha : a + e = r * p) (hb : b - d = r * q) :
    (a * e - b * d) * miss p q U V ≤ r * (r - score a b d e U V) := by
  have hsq := trace_sq hp ha hb
  have aux : r * score a b d e U V = (a * e - b * d) * score p q (-q) p U V +
      ⟪mix (turn p q U) a b, mix V a b⟫_ℝ + ⟪mix (turn p q U) d e, mix V d e⟫_ℝ := by
    rw [show p = (a + e) / r by rw [ha, mul_div_cancel_left₀ _ hr.ne'],
      show q = (b - d) / r by rw [hb, mul_div_cancel_left₀ _ hr.ne']]
    simp only [turn, score, mix, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    field_simp
    linear_combination (norm := (unfold score; ring)) -score a b d e U V * hsq
  unfold miss
  linarith only [aux, hsq, mix_bound (hU.turned hp) hV a b, mix_bound (hU.turned hp) hV d e]

private theorem score_le (hU : Contractive U) (hV : Contractive V) (hp : p ^ 2 + q ^ 2 = 1)
    (hr : 0 ≤ r) (ha : a + e = r * p) (hb : b - d = r * q) (hd : 0 ≤ a * e - b * d) :
    score a b d e U V ≤ r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    have hs := trace_sq hp ha hb
    have hs' : a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sq_eq_zero_iff.mp <;>
        nlinarith only [hs, hd, sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg e]
    simp [score, hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2]
  · have h₀ := (mul_nonneg hd (miss_nonneg hU hV hp)).trans (edge_deficit hU hV hp h ha hb)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₀ h)

private theorem Frame.score_turn (h : Frame U) (a b d e p q : ℝ) :
    score a b d e U (turn p q U) = (a + e) * p + (b - d) * q := by
  have hx (x y : ℝ) : ⟪U.1, mix U x y⟫_ℝ = x := by simpa [mix] using h 1 0 x y
  have hy (x y : ℝ) : ⟪U.2, mix U x y⟫_ℝ = y := by simpa [mix] using h 0 1 x y
  simp only [turn, score, hx, hy]
  ring

private theorem Frame.score_self (h : Frame U) (a b d e : ℝ) :
    score a b d e U U = a + e := by
  simpa [turn, mix] using h.score_turn a b d e 1 0

/-- Each diagonal contribution to the fidelity numerator is at most one. -/
theorem diagonal_le (hU : Contractive U) (ha : a + e = 1) (hd : 0 ≤ a * e - b * b) :
    score a b b e U U ≤ 1 :=
  score_le (p := 1) (q := 0) hU hU (by norm_num) zero_le_one (by simpa) (by ring) hd

private theorem direction {A B : ℝ} (hs : A ^ 2 + B ^ 2 = r ^ 2) :
    ∃ p q, p ^ 2 + q ^ 2 = 1 ∧ A = r * p ∧ B = r * q := by
  by_cases h : r = 0
  · subst r
    exact ⟨1, 0, by norm_num, by nlinarith [sq_nonneg B], by nlinarith [sq_nonneg A]⟩
  refine ⟨A / r, B / r, ?_, by field_simp, by field_simp⟩
  rw [div_pow, div_pow, ← add_div, hs, div_self (pow_ne_zero _ h)]

/-- Maximally entangled fidelity for two letters with amplitude rows (x,y) and
(z,w) and real record overlap c. The two arguments are correct-output blocks. -/
def fidelity (x y z w c : ℝ) (U V : H × H) : ℝ :=
  (score (x * x) (c * x * y) (c * x * y) (y * y) U U +
    score (z * z) (c * z * w) (c * z * w) (w * w) V V +
    2 * score (x * z) (c * x * w) (c * y * z) (y * w) U V) / 4

/-- The sharp two-sector qubit optimum including singular cases. The witness
uses a rotation of any supplied frame, so needs no extra ancilla dimensions. -/
theorem optimal {x y z w c : ℝ} {T : H × H} (hT : Frame T)
    (hx : x ^ 2 + y ^ 2 = 1) (hz : z ^ 2 + w ^ 2 = 1)
    (hy : 0 ≤ x * y) (hw : 0 ≤ z * w) (hc : c ^ 2 ≤ 1) :
    IsGreatest {f | ∃ U V : H × H, Contractive U ∧ Contractive V ∧ f = fidelity x y z w c U V}
      ((1 + Real.sqrt (c ^ 2 + (1 - c ^ 2) * (x * z + y * w) ^ 2)) / 2) := by
  let r := Real.sqrt (c ^ 2 + (1 - c ^ 2) * (x * z + y * w) ^ 2)
  have hc' := sub_nonneg.mpr hc
  have hs : (x * z + y * w) ^ 2 + (c * x * w - c * y * z) ^ 2 = r ^ 2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    linear_combination c ^ 2 * (z ^ 2 + w ^ 2) * hx + c ^ 2 * hz
  obtain ⟨p, q, hp, ha, hb⟩ := direction hs
  constructor
  · refine ⟨T, turn p q T, hT.contractive, (hT.turned hp).contractive, ?_⟩
    conv_rhs => rw [fidelity, hT.score_self, (hT.turned hp).score_self, hT.score_turn, ha, hb]
    change (1 + r) / 2 = _
    linear_combination -hx / 4 - hz / 4 - r * hp / 2
  · rintro _ ⟨U, V, hU, hV, rfl⟩
    have hxy : 0 ≤ x * x * (y * y) - c * x * y * (c * x * y) := by
      convert mul_nonneg hc' (sq_nonneg (x * y)) using 1
      ring
    have hzw : 0 ≤ z * z * (w * w) - c * z * w * (c * z * w) := by
      convert mul_nonneg hc' (sq_nonneg (z * w)) using 1
      ring
    have hd : 0 ≤ x * z * (y * w) - c * x * w * (c * y * z) := by
      convert mul_nonneg hc' (mul_nonneg hy hw) using 1
      ring
    unfold fidelity
    change _ ≤ (1 + r) / 2
    linarith only [diagonal_le hU (by nlinarith : x * x + y * y = 1) hxy,
      diagonal_le hV (by nlinarith : z * z + w * w = 1) hzw,
      score_le hU hV hp (Real.sqrt_nonneg _) ha hb hd]

end TDCSG.Physics.RecordHolonomy
