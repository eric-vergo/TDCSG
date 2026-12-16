/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterSymbol
public import TDCSG.Walls.MaskPower

/-!
# Uniform estimates under changes of phase, scale and position
-/

@[expose] public section

namespace TDCSG.Walls.TriangleFilter

open Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

/-- A fixed collection of three magnitudes admits a common constant,
uniform over phases, sites and signal mass budgets. -/
def Uniform (a b c K : ℝ) : Prop :=
  ∀ {r s t u v w : ℂ}, ‖u‖ = a → ‖v‖ = b → ‖w‖ = c →
    ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖u * f (z - r) + v * f (z - s) + w * f (z - t)‖ ≤ ε) →
      ∀ x, ((r ≠ s ∨ r ≠ t) → ‖f x‖ ^ 2 ≤ K * M * ε) ∧
        (Function.Injective (address (r - s) (r - t)) → ‖f x‖ ^ 3 ≤ K * M * ε ^ 2)

variable {a b c S K : ℝ}

theorem uniform_of_axes (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (h₁ : Majorizes a b c A) (h₂ : Majorizes a c b B) :
    ∃ K : ℝ, 0 < K ∧ Uniform a b c K := by
  let D := 4 * A * B
  have hd : 0 < D := by unfold D; positivity
  refine ⟨max (cost D 1) (cost D 2), lt_max_of_lt_left (cost_pos hd _), ?_⟩
  intro r s t u v w hu hv hw f M ε hf hm he x
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have hε := (norm_nonneg _).trans (he x)
  have h := stability (p := r - s) (q := r - t)
    (symbol_decay ha hb hc hs hu hv hw hA hB h₁ h₂) hf hm (ε := ε) (fun z ↦ by
      simpa only [add_sub_cancel_right, add_sub_assoc] using he (z + r)) x
  constructor
  · intro hp
    apply (h.1 (hp.imp sub_ne_zero.mpr sub_ne_zero.mpr)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hε
  · intro hp
    apply (h.2 hp).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (sq_nonneg _)

theorem rescale (hs : 0 < S) (hk : 0 < K) (h : Uniform (a / S) (b / S) (c / S) K) :
    ∃ T : ℝ, 0 < T ∧ Uniform a b c T := by
  refine ⟨max (K / S) (K / S ^ 2), lt_max_of_lt_left (by positivity), ?_⟩
  intro r s t u v w hu hv hw f M ε hf hm he x
  have hM := (tsum_nonneg fun _ ↦ norm_nonneg _).trans hm
  have hε := (norm_nonneg _).trans (he x)
  have ht : ‖(S : ℂ)‖ = S := by simp [abs_of_pos hs]
  have hr := h (r := r) (s := s) (t := t) (u := u / S) (v := v / S) (w := w / S)
    (by rw [norm_div, ht, hu]) (by rw [norm_div, ht, hv]) (by rw [norm_div, ht, hw])
    hf hm (ε := ε / S) (fun z ↦ by
      simp only [div_mul_eq_mul_div, ← add_div, norm_div, ht]
      exact div_le_div_of_nonneg_right (he _) hs.le) x
  constructor
  · intro hp
    apply (hr.1 hp).trans
    rw [show K * M * (ε / S) = K / S * M * ε by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hε
  · intro hp
    apply (hr.2 hp).trans
    rw [show K * M * (ε / S) ^ 2 = K / S ^ 2 * M * ε^2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (sq_nonneg _)

/-- On a three-point set the translated readings are exactly the finite mask. -/
theorem Uniform.mask (h : Uniform a b c K) {r s t : ℂ}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) {w f : ℂ → ℂ} {M ε : ℝ}
    (hu : ‖w r‖ = a) (hv : ‖w s‖ = b) (hw : ‖w t‖ = c)
    (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M)
    (he : ∀ z, ‖MaskPower.mask {r, s, t} w f z‖ ≤ ε) (x : ℂ) :
    ‖f x‖ ^ 2 ≤ K * M * ε ∧
      (Function.Injective (address (r - s) (r - t)) → ‖f x‖ ^ 3 ≤ K * M * ε ^ 2) := by
  have hn : r ∉ ({s,t} : Finset ℂ) := by simp [hrs, hrt]
  have ht := h (r := r) (s := s) (t := t) hu hv hw hf hm (ε := ε) (fun z ↦ by
    simpa only [MaskPower.mask, sum_insert hn, sum_pair hst, add_assoc] using he z) x
  exact ⟨ht.1 (Or.inl hrs), ht.2⟩

end

end TDCSG.Walls.TriangleFilter
