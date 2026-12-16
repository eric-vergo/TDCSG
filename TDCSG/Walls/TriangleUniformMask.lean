/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformSlope
public import TDCSG.Walls.MaskThreeSharp
public import TDCSG.Walls.MaskEqualSharp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Uniform estimates for finite translation masks from the ordered case

The leading tap is selected by magnitude. At equality in the triangle
inequality the sharp dominant estimate applies, including vanishing taps.
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open Finset

variable {u v w a b d : ℂ} {K M ε : ℝ} {f : ℂ → ℂ}

/-- Restore the scale and the leading translation. The two smaller weights
are allowed to act at the same position. -/
theorem Ordered.rescale (h : Ordered K) (hab : a ≠ b)
    (hw : 0 < ‖w‖) (hwv : ‖w‖ ≤ ‖v‖) (hvu : ‖v‖ ≤ ‖u‖) (hg : ‖u‖ < ‖v‖ + ‖w‖)
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M)
    (he : ∀ z, ‖u * f (z - a) + v * f (z - b) + w * f (z - d)‖ ≤ ε) (x : ℂ) :
    (‖u‖ + ‖v‖ + ‖w‖) * ‖f x‖ ^ 3 ≤ K * ε * M ^ 2 := by
  let S := ‖u‖ + ‖v‖ + ‖w‖
  have hs : 0 < S := by unfold S; positivity
  have hS (z : ℂ) : ‖z / S‖ = ‖z‖ / S := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hfit (z : ℂ) :
      ‖u / S * f z + v / S * f (z + (a - b)) + w / S * f (z + (a - d))‖ ≤ ε / S := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, hS]
    exact div_le_div_of_nonneg_right (by
      simpa only [add_sub_cancel_right, add_sub_assoc] using he (z + a)) hs.le
  have ht := h (sub_ne_zero.mpr hab) (u := u / S) (v := v / S) (w := w / S) (q := a - d)
    (by rw [hS]; positivity)
    (by rw [hS, hS]; exact div_le_div_of_nonneg_right hwv hs.le)
    (by rw [hS, hS]; exact div_le_div_of_nonneg_right hvu hs.le)
    (by rw [hS, hS, hS, ← add_div]; exact div_lt_div_of_pos_right hg hs)
    (by rw [hS, hS, hS, ← add_div, ← add_div]; exact div_self hs.ne') hf hm hfit x
  change S * _ ≤ _
  exact (mul_le_mul_of_nonneg_left ht hs.le).trans_eq (by field_simp)

private theorem sorted {A : Finset ℂ} (ha : A.card = 3) (w : ℂ → ℂ) :
    ∃ a b d : ℂ, a ∈ A ∧ (∀ t ∈ A, ‖w t‖ ≤ ‖w a‖) ∧ A.erase a = {b, d} ∧
      b ≠ d ∧ ‖w d‖ ≤ ‖w b‖ := by
  obtain ⟨a, hat, hmax⟩ := exists_max_image A (fun t ↦ ‖w t‖) (card_pos.mp (by omega))
  obtain ⟨b, d, hbd, he⟩ := card_eq_two.mp
    (show (A.erase a).card = 2 by rw [card_erase_of_mem hat, ha])
  rcases le_total ‖w d‖ ‖w b‖ with h | h
  · exact ⟨a, b, d, hat, hmax, he, hbd, h⟩
  · exact ⟨a, d, b, hat, hmax, by rw [he, pair_comm], hbd.symm, h⟩

variable {A : Finset ℂ} {t : ℂ}

/-- At three distinct positions, the same constant works for every tap
and every weight function. -/
theorem Ordered.control (h : Ordered K) (ha : A.card = 3) (ht : t ∈ A) :
    MaskPower.Control A t 3 (max 1 K) := by
  intro w f M ε hf hm he x
  have hε := (norm_nonneg _).trans (he x)
  obtain ⟨a, b, d, hat, hmax, her, hbd, hdb⟩ := sorted ha w
  have hb := mem_erase.mp (show b ∈ A.erase a by simp [her])
  have hba := hmax b hb.2
  refine (mul_le_mul_of_nonneg_right (hmax t ht) (by positivity)).trans ?_
  rcases le_or_gt (‖w b‖ + ‖w d‖) ‖w a‖ with hdom | hg
  · have hd : ∑ z ∈ A.erase a, ‖w z‖ ≤ ‖w a‖ := by rwa [her, sum_pair hbd]
    refine (MaskEqual.dominant hat hf hm hd he x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε (le_max_left _ _)) (sq_nonneg M)
  have hd : 0 < ‖w d‖ := by linarith
  have he' (z : ℂ) : ‖w a * f (z - a) + w b * f (z - b) + w d * f (z - d)‖ ≤ ε := by
    have hz := he z
    rw [MaskPower.mask, ← add_sum_erase _ _ hat, her, sum_pair hbd, ← add_assoc] at hz
    exact hz
  have hs := h.rescale hb.1.symm hd hdb hba hg hf hm he' x
  refine le_trans (mul_le_mul_of_nonneg_right (show ‖w a‖ ≤ ‖w a‖ + ‖w b‖ + ‖w d‖ by
    linarith [norm_nonneg (w b)]) (by positivity)) (hs.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hε) (sq_nonneg M)

private theorem raise {m n : ℕ} {B : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) (hK : K ≤ B)
    (h : MaskPower.Control A t m K) : MaskPower.Control A t n B := by
  intro w f M ε hf hmass he x
  have hx := (hf.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hmass
  have hM := (norm_nonneg _).trans hx
  have hε := (norm_nonneg _).trans (he x)
  calc
    _ = (‖w t‖ * ‖f x‖ ^ m) * ‖f x‖ ^ (n - m) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn]
    _ ≤ (K * ε * M ^ (m - 1)) * M ^ (n - m) := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _)
        (by positivity)).trans
        (mul_le_mul_of_nonneg_right (h w f M ε hf hmass he x) (by positivity))
    _ ≤ _ := by
      rw [mul_assoc, ← pow_add, show m - 1 + (n - m) = n - 1 by omega]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hε) (by positivity)

/-- The same constant works for any nonempty mask of at most three taps. -/
theorem Ordered.at_most (h : Ordered K) (ha : A.card ≤ 3) (ht : t ∈ A) :
    MaskPower.Control A t 3 (max 1 K) := by
  have hp := card_pos.mpr (show A.Nonempty from ⟨t, ht⟩)
  rcases (show A.card = 1 ∨ A.card = 2 ∨ A.card = 3 by omega) with he | he | he
  · have h₁ : MaskPower.Control A t 1 1 := by
      simpa [MaskPower.power, MaskPower.factor, he] using MaskPower.control ht
    exact raise le_rfl (by decide) (le_max_left ..) h₁
  · have h₂ : MaskPower.Control A t 2 1 := by
      simpa [MaskPower.power, MaskPower.factor, he] using MaskPower.control ht
    exact raise (by decide) (by decide) (le_max_left ..) h₂
  · exact h.control he ht

/-- A uniform homogeneous estimate with one constant for all masks of a
given size and all choices of the selected tap. -/
def Uniform (size m : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ A : Finset ℂ, A.card = size → ∀ t ∈ A, MaskPower.Control A t m B

/-- The fixed difference mask excludes every smaller power. -/
theorem Uniform.lower {n m : ℕ} (h : Uniform (n + 1) m) : n + 1 ≤ m := by
  obtain ⟨B, hb, hc⟩ := h
  by_contra! hm
  obtain ⟨ha, hz, hw, _⟩ := MaskPower.taps_spec n
  obtain ⟨f, ε, _, hf, hs, he, hl⟩ := MaskPower.lower (Nat.le_of_lt_succ hm) hb
  have ht := hc _ ha _ hz _ _ 1 ε hf hs he 0
  rw [hw, norm_one, one_mul, one_pow, mul_one] at ht
  exact hl.not_ge ht

/-- The least power uniform over three positions is three. -/
theorem Ordered.power_iff (h : Ordered K) (m : ℕ) : Uniform 3 m ↔ 3 ≤ m := by
  refine ⟨fun hu ↦ Uniform.lower (n := 2) hu, fun hm ↦ ?_⟩
  exact ⟨max 1 K, zero_lt_one.trans_le (le_max_left ..), fun _ ha _ ht ↦
    raise (by decide) hm le_rfl (h.control ha ht)⟩

/-- Each further tap doubles the available exponent. -/
theorem Ordered.more (h : Ordered K) (n : ℕ) : Uniform (3 + n) (3 * 2 ^ n) := by
  induction n with
  | zero => simpa using (h.power_iff 3).2 le_rfl
  | succ n ih =>
    obtain ⟨B, hb, hB⟩ := ih
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    refine ⟨2 * B * 4 ^ (3 * 2 ^ n), by positivity, ?_⟩
    intro A ha t ht
    obtain ⟨a, hat, hat'⟩ := exists_mem_ne (show 1 < A.card by omega) t
    have hr : 2 ≤ 3 * 2 ^ n := by
      have : 0 < 2 ^ n := by positivity
      omega
    exact MaskPower.step hr hb.le hat' hat (hB _ (by rw [card_erase_of_mem hat]; omega) _
      (mem_erase.mpr ⟨hat'.symm, ht⟩))

/-- The same question restricted to weights forming a strict triangle. -/
def Strict (m : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ A : Finset ℂ, A.card = 3 → ∀ t ∈ A, ∀ w f : ℂ → ℂ,
    (∀ a ∈ A, 2 * ‖w a‖ < ∑ b ∈ A, ‖w b‖) →
    ∀ M ε : ℝ, Summable f → (∑' z, ‖f z‖) ≤ M → (∀ z, ‖MaskPower.mask A w f z‖ ≤ ε) →
      ∀ x : ℂ, ‖w t‖ * ‖f x‖ ^ m ≤ B * ε * M ^ (m - 1)

/-- Even with strict triangle inequalities the positions can stay fixed
at zero, one and three as the weights approach a degenerate triangle. -/
theorem Strict.lower {m : ℕ} (h : Strict m) : 3 ≤ m := by
  obtain ⟨B, hb, H⟩ := h
  by_contra! hm
  obtain ⟨f, ε, η, _, hf, hs, hη, hη', he, hl⟩ :=
    MaskThree.strict_triangle_skipped_lower hm hb
  let A : Finset ℂ := {0, 1, 3}
  let w (z : ℂ) := if z = 0 then 2 else if z = 1 then -((3 - η : ℝ) : ℂ) else 1
  have h₀ : (0 : ℂ) ∉ ({1, 3} : Finset ℂ) := by norm_num
  have h₁ : (1 : ℂ) ≠ 3 := by norm_num
  have h1 : ‖w 1‖ = 3 - η := by
    simp only [w, one_ne_zero, ↓reduceIte, norm_neg, Complex.norm_real]
    rw [Real.norm_of_nonneg (by linarith)]
  have h0 : ‖w 0‖ = 2 := by norm_num [w]
  have h3 : ‖w 3‖ = 1 := by norm_num [w]
  have hw (a : ℂ) (ha : a ∈ A) : 2 * ‖w a‖ < ∑ b ∈ A, ‖w b‖ := by
    unfold A at *
    rw [sum_insert h₀, sum_pair h₁, h0, h1, h3]
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> linarith
  have he' (z : ℂ) : ‖MaskPower.mask A w f z‖ ≤ ε := by
    rw [MaskPower.mask, show A = {0, 1, 3} from rfl, sum_insert h₀, sum_pair h₁, ← add_assoc]
    convert he z using 2
    norm_num [w]
    ring
  have ht := H A (by norm_num [A, card_insert_of_notMem h₀]) 3 (by simp [A]) w f hw 1 ε hf hs he' 0
  rw [h3, one_mul, one_pow, mul_one] at ht
  exact hl.not_ge ht

/-- Varying the strict triangle costs the same uniform power as allowing
all complex weights. -/
theorem Ordered.strict_iff (h : Ordered K) (m : ℕ) : Strict m ↔ 3 ≤ m := by
  refine ⟨Strict.lower, fun hm ↦ ?_⟩
  obtain ⟨B, hb, hB⟩ := (h.power_iff m).2 hm
  exact ⟨B, hb, fun A ha t ht w f _ ↦ hB A ha t ht w f⟩

end TDCSG.Walls.TriangleUniform
