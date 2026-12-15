/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerOptimumFixed
import Mathlib.Tactic

/-! # Attainment for every pair of real mode amplitudes -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate InnerProductSpace

namespace TDCSG.Physics.MarkerOptimum

open MarkerRate MarkerTilt PairedLoss.Examples LossCirculation

private def adjustment (u v b c : ℝ) (i : Bool ⊕ Fin 27) : Matrix (Fin 10) (Fin 10) ℂ :=
  match i with
  | .inl false => rephase u b
  | .inl true => rephase v c
  | .inr _ => 1

private theorem adjustment_gram (u v b c : ℝ) (i : Bool ⊕ Fin 27) :
    (adjustment u v b c i)ᴴ * adjustment u v b c i = 1 := by
  rcases i with (_ | _) | i <;> simp [adjustment, rephase_gram]

private theorem adjustment_correct (r g e : Bool) (i : Bool ⊕ Fin 27) (u v b c : ℝ) :
    adjustment u v b c i *
      (correct g i * (lossBranch (lost r) (kept r) e * both u v b c)) =
    correct g i * (lossBranch (lost r) (kept r) e * both |u| |v| |b| |c|) := by
  rw [correct_both, correct_both]
  by_cases h : i = Sum.inl e
  · subst i
    cases e <;> simp [adjustment, rephase_weights]
  · simp [h]

universe s
variable {Z : Type s} [Fintype Z] [DecidableEq Z]

private theorem adjusted_cost {S : Type s} [Fintype S] {w : S → Z → ℂ} (hw : Frame w)
    (g : S → Bool) (a : Bool → ℂ) (z : Bool → Z → ℂ) (u v b c : ℝ) :
    infidelity lost kept a z (both |u| |v| |b| |c|) (guessDecoder w g) ∈
      costs a z (both u v b c) := by
  let d (i : S × (Bool ⊕ Fin 27)) := adjustment u v b c i.2 * guessDecoder w g i
  have hd : ∑ i, (d i)ᴴ * d i = 1 := by
    have he (i : S × (Bool ⊕ Fin 27)) : (d i)ᴴ * d i =
        (guessDecoder w g i)ᴴ * guessDecoder w g i := by
      unfold d
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (adjustment _ _ _ _ _)ᴴ,
        adjustment_gram, Matrix.one_mul]
    simpa only [he] using (guess_complete hw g)
  refine ⟨_, inferInstance, d, hd, ?_⟩
  have he (r e : Bool) (i : S × (Bool ⊕ Fin 27)) :
      blocks d (z r) (lossBranch (lost r) (kept r) e * both u v b c) i =
      blocks (guessDecoder w g) (z r)
        (lossBranch (lost r) (kept r) e * both |u| |v| |b| |c|) i := by
    simp only [blocks, d, guessDecoder, Matrix.mul_assoc (adjustment _ _ _ _ _)
      (correct _ _ * _), Matrix.mul_assoc (correct _ _) (PairedLoss.tag _ _)ᴴ,
      PairedLoss.tag_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_assoc (adjustment _ _ _ _ _), adjustment_correct]
  simp only [infidelity, he]

/-- Minimum over all finite joint decoders on a given two-mode code. A marker
test followed by conditional sector and sign correction attains the bound. -/
theorem isLeast_both (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) (u v b c : ℝ) :
    IsLeast (costs a z (both u v b c))
      (1 - rating ((1 - bias a z) / 2) |u| |v| |b| |c| / 100) := by
  constructor
  · obtain ⟨w, t, hw, he⟩ := optimal_ray a ha z hz
    have h := adjusted_cost (ray_frame w hw) (guess t) a z u v b c
    rwa [both_infidelity (ray_frame w hw) _ a ha z hz, guessError, he] at h
  · rintro _ ⟨D, _, d, hd, rfl⟩
    exact joint_both_lower a ha z hz u v b c d hd

/-- Optimizing the antisymmetric mode and the entire joint decoder together
gives the one-mode loss evaluated at the optimal pure-marker error. -/
theorem isLeast_single (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    IsLeast {e | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ e ∈ costs a z (singleMode u v)}
      (loss ((1 - bias a z) / 2)) := by
  obtain ⟨w, t, hw, he⟩ := optimal_ray a ha z hz
  have hf := ray_frame _ hw
  have hg : guessError a z (ray w) (guess t) = (1 - bias a z) / 2 := he
  have hs := singleMode_optimal hf (guess t) a ha z hz
  rw [hg] at hs
  constructor
  · obtain ⟨u, v, huv, h⟩ := hs.1
    exact ⟨u, v, huv, _, inferInstance, _, guess_complete hf (guess t), h⟩
  · rintro _ ⟨u, v, huv, D, _, d, hd, rfl⟩
    have h := hs.2 ⟨|u|, |v|, by simpa only [sq_abs] using huv, rfl⟩
    rw [singleMode, both_infidelity hf (guess t) a ha z hz, hg] at h
    refine h.trans ?_
    simpa only [singleMode, abs_of_nonneg (Real.sqrt_nonneg _)] using joint_both_lower a ha z hz
      u v (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) d hd

end TDCSG.Physics.MarkerOptimum
