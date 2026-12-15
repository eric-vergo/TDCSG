/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerRateGuess
import Mathlib.Tactic

/-! # Measuring the pure marker before correcting the code -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerRate

open PairedLoss PairedLoss.Examples LossCirculation

variable {Z S : Type*} [Fintype Z] [Fintype S] [DecidableEq Z]

/-- Rank-one measurement vectors resolving the identity on the whole marker space. -/
def Frame (w : S → Z → ℂ) : Prop :=
  ∀ i j, ∑ s, w s i * conj (w s j) = if i = j then 1 else 0

/-- Probability of an outcome on a pure marker. -/
def prob (u v : Z → ℂ) : ℝ := ‖∑ z, conj (u z) * v z‖ ^ 2

theorem Frame.total {w : S → Z → ℂ} (hw : Frame w)
    (u : Z → ℂ) (hu : ∑ z, conj (u z) * u z = 1) :
    ∑ s, prob (w s) u = 1 := by
  unfold Frame at hw
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, prob, Complex.ofReal_pow, ← Complex.conj_mul', map_sum,
    map_mul, starRingEnd_self_apply, Complex.ofReal_one]
  calc
    _ = ∑ j, ∑ i, (∑ s, w s i * conj (w s j)) * (conj (u i) * u j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = _ := by simp [hw, ite_mul, hu]

/-- Guess error conditional on one route. -/
def miss (w : S → Z → ℂ) (g : S → Bool) (v : Bool → Z → ℂ) (r : Bool) : ℝ :=
  ∑ s, if r = g s then 0 else prob (w s) (v r)

/-- The marker is measured first. Only the resulting guess selects a recovery map. -/
def guessDecoder (w : S → Z → ℂ) (g : S → Bool) (d : S × (Bool ⊕ Fin 27)) :
    Matrix (Fin 10) (Z × Fin 27) ℂ :=
  correct (g d.1) d.2 * (tag (Fin 27) (w d.1))ᴴ

omit [Fintype Z] in
theorem guess_complete {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool) :
    ∑ d, (guessDecoder w g d)ᴴ * guessDecoder w g d = 1 := by
  unfold Frame at hw
  let V (s : S) := tag (Fin 27) (w s)
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s, V s * (V s)ᴴ := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      calc
        _ = V s * (∑ i, (correct (g s) i)ᴴ * correct (g s) i) * (V s)ᴴ := by
          simp only [V, guessDecoder, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = _ := by rw [correct_complete, Matrix.mul_one]
    _ = 1 := by
      ext ⟨i, x⟩ ⟨j, y⟩
      by_cases h : x = y
      · subst y
        simp [Matrix.sum_apply, Matrix.mul_apply, V, tag, ite_mul, apply_ite,
          hw, Matrix.one_apply]
      · simp [Matrix.sum_apply, Matrix.mul_apply, V, tag, ite_mul, apply_ite, h]

private theorem guess_score {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) (r : Bool) :
    (∑ b, ∑ d, ‖(blocks (guessDecoder w g) (v r)
      (lossBranch (lost r) (kept r) b * encoder) d).trace‖ ^ 2) = 100 - 18 * miss w g v r := by
  have he (b : Bool) (s : S) (i : Bool ⊕ Fin 27) :
      ‖(blocks (guessDecoder w g) (v r) (lossBranch (lost r) (kept r) b * encoder)
        (s, i)).trace‖ ^ 2 =
      prob (w s) (v r) *
        ‖(correct (g s) i * (lossBranch (lost r) (kept r) b * encoder)).trace‖ ^ 2 := by
    simp only [blocks, guessDecoder, prob, Matrix.mul_assoc (correct _ _) (tag _ _)ᴴ,
      tag_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul,
      smul_eq_mul, norm_mul, mul_pow]
  simp only [Fintype.sum_prod_type, he, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_one (100 : ℝ), ← hw.total (v r) (hv r), miss, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, score]
  split <;> ring

/-- On the fixed code the entanglement infidelity is exactly nine fiftieths
of the route discrimination error, for every such measurement and guess. -/
theorem guess_infidelity {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (v : Bool → Z → ℂ) (hv : ∀ r, ∑ z, conj (v r z) * v r z = 1) :
    infidelity lost kept a v encoder (guessDecoder w g) =
      9 / 50 * ∑ r, ‖a r‖ ^ 2 * miss w g v r := by
  simp only [infidelity, guess_score hw g v hv, Fintype.card_fin, Fintype.sum_bool]
  push_cast
  linear_combination -prob_sum a ha

end TDCSG.Physics.MarkerRate
