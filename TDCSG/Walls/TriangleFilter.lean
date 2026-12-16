/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterScale
public import TDCSG.Walls.TriangleFilterLower
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Uniform stability for three fixed magnitudes forming a strict triangle
-/

public section

namespace TDCSG.Walls.TriangleFilter

variable {a b c : ℝ}

/-- At unit total tap magnitude both one-variable majorants apply directly. -/
theorem normalized (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : c < a + b) (hac : b < a + c) (hbc : a < b + c) (hs : a + b + c = 1) :
    ∃ K : ℝ, 0 < K ∧ Uniform a b c K := by
  obtain ⟨A, hA, h₁⟩ := majorant ha hb hc hab hac hbc hs
  obtain ⟨B, hB, h₂⟩ := majorant ha hc hb hac hab (by linarith) (by linarith)
  exact uniform_of_axes ha hb hc hs hA hB h₁ h₂

/-- Fixing only the magnitudes, the peak squared is bounded by a constant
times mass times residual as soon as two sites differ. For independent
addresses, the peak cubed is bounded by the same constant times mass
times the squared residual. -/
theorem bound (hab : c < a + b) (hac : b < a + c) (hbc : a < b + c) :
    ∃ K : ℝ, 0 < K ∧ Uniform a b c K := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  let S := a + b + c
  have hs : 0 < S := by unfold S; positivity
  obtain ⟨K, hk, h⟩ := normalized (div_pos ha hs) (div_pos hb hs) (div_pos hc hs)
    (by rw [← add_div]; exact div_lt_div_of_pos_right hab hs)
    (by rw [← add_div]; exact div_lt_div_of_pos_right hac hs)
    (by rw [← add_div]; exact div_lt_div_of_pos_right hbc hs)
    (by rw [← add_div, ← add_div]; exact div_self hs.ne')
  exact rescale hs hk h

/-- An estimate at unit mass, using the first tap as the origin. -/
def Power (p q u v w : ℂ) (m d : ℕ) (K : ℝ) : Prop :=
  ∀ {f : ℂ → ℂ} {ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ 1 →
    (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
    ∀ x, ‖f x‖ ^ m ≤ K * ε ^ d

private theorem raise_power {x K ε : ℝ} {r m d : ℕ}
    (hr : 0 < r) (hm : (r + 1) * d ≤ r * m)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hε : 0 ≤ ε) (hk : 1 ≤ K)
    (h : x ^ (r + 1) ≤ K * ε ^ r) : x ^ m ≤ K ^ d * ε ^ d := by
  apply le_of_pow_le_pow_left₀ hr.ne' (by positivity)
  rw [← pow_mul, mul_comm m r, mul_pow, ← pow_mul, ← pow_mul, mul_comm d r]
  apply (pow_le_pow_of_le_one hx hx' hm).trans
  rw [pow_mul]
  apply (pow_le_pow_left₀ (by positivity) h d).trans
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hk (Nat.le_mul_of_pos_left d hr)) (by positivity)

variable {u v w p q : ℂ} {m d : ℕ} {K : ℝ}

private theorem exclude (ho : Obstruction p q u v w m d) (hk : 0 < K)
    (h : Power p q u v w m d K) : False := by
  obtain ⟨_, _, _, hf, hm, he, hlt⟩ := ho K hk
  exact hlt.not_ge (h hf hm he 0)

private theorem uniform_shift (h : Uniform a b c K)
    (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c)
    {f : ℂ → ℂ} {ε : ℝ} (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ 1)
    (he : ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) (x : ℂ) :
    ((p ≠ 0 ∨ q ≠ 0) → ‖f x‖ ^ 2 ≤ max 1 K * ε ^ 1) ∧
    (Function.Injective (address p q) → ‖f x‖ ^ 3 ≤ max 1 K * ε ^ 2) := by
  have hr := h (r := 0) (s := -p) (t := -q) hu hv hw hf hm (ε := ε)
    (fun z ↦ by simpa using he z) x
  have hε := (norm_nonneg _).trans (he x)
  simp only [zero_sub, neg_neg, mul_one, ne_eq, eq_neg_iff_add_eq_zero, zero_add] at hr
  rw [pow_one]
  exact ⟨fun hp ↦ (hr.1 hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε),
    fun hp ↦ (hr.2 hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

/-- The exact power threshold uniform over phases and placements. The
obstruction already holds on three fixed distinct sites. -/
theorem power_iff (hab : c < a + b) (hac : b < a + c) (hbc : a < b + c) (m d : ℕ) :
    (∃ K : ℝ, 0 < K ∧ ∀ {p q u v w : ℂ}, (p ≠ 0 ∨ q ≠ 0) →
      ‖u‖ = a → ‖v‖ = b → ‖w‖ = c → Power p q u v w m d K) ↔ 2 * d ≤ m := by
  constructor
  · rintro ⟨K, hk, h⟩
    obtain ⟨u, v, w, hu, hv, hw, he⟩ := cancellation hab hac hbc
    by_contra! hn
    exact exclude (line_lower he hn) hk (h (Or.inl one_ne_zero) hu hv hw)
  · intro hn
    obtain ⟨K, hk, h⟩ := bound hab hac hbc
    refine ⟨(max 1 K) ^ d, by positivity, ?_⟩
    intro p q u v w hp hu hv hw f ε hf hm he x
    exact raise_power (r := 1) (by decide) (by omega) (norm_nonneg _)
      ((hf.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm)
      ((norm_nonneg _).trans (he x)) (le_max_left _ _) ((uniform_shift h hu hv hw hf hm he x).1 hp)

/-- At independent addresses the improved threshold is sharp even
for a single prescribed mask, including all of its phases. -/
theorem independent_iff (hi : Function.Injective (address p q))
    (hab : ‖w‖ < ‖u‖ + ‖v‖) (hac : ‖v‖ < ‖u‖ + ‖w‖) (hbc : ‖u‖ < ‖v‖ + ‖w‖) (m d : ℕ) :
    (∃ K : ℝ, 0 < K ∧ Power p q u v w m d K) ↔ 3 * d ≤ 2 * m := by
  constructor
  · rintro ⟨K, hk, h⟩
    by_contra! hn
    exact exclude (independent_lower hi hab hac hbc hn) hk h
  · intro hn
    obtain ⟨K, hk, h⟩ := bound hab hac hbc
    refine ⟨(max 1 K) ^ d, by positivity, ?_⟩
    intro f ε hf hm he x
    exact raise_power (r := 2) (by decide) hn (norm_nonneg _)
      ((hf.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm)
      ((norm_nonneg _).trans (he x)) (le_max_left _ _)
      ((uniform_shift h rfl rfl rfl hf hm he x).2 hi)

end TDCSG.Walls.TriangleFilter
