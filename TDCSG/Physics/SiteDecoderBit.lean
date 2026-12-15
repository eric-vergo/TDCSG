/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SiteDecoderChannel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # A coherent copy of an indicator to the environment -/

@[expose] public noncomputable section

open scoped InnerProductSpace lp

namespace TDCSG.Physics.SiteDecoder

variable {K H L η : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The receiver keeps the projected physical state. Only the environment
has access to the index of the branch. -/
def bit (V : K →ₗᵢ[ℂ] H) (P : H →L[ℂ] H) (b : Bool) : K →L[ℂ] H :=
  (if b then P else 1 - P).comp V.toContinuousLinearMap

/-- Weight of each branch when the probability of the event is `q`. -/
def law (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

theorem law_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : ∀ b, 0 ≤ law q b := by
  rintro (_ | _)
  · exact sub_nonneg.mpr hq.2
  · exact hq.1

variable {P : H →L[ℂ] H} {V : K →ₗᵢ[ℂ] H}

theorem projection_inner (hs : IsSelfAdjoint P) (hi : P * P = P) (x y : H) :
    ⟪P x, P y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  have he : P (P y) = P y := DFunLike.congr_fun hi y
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs x (P y)).trans
    (congrArg (fun z ↦ ⟪x, z⟫_ℂ) he)

/-- Matrix entries of the complementary channel on logical outer products. -/
theorem bit_gram (V : K →ₗᵢ[ℂ] H) (hs : IsSelfAdjoint P) (hi : P * P = P)
    (b c : Bool) (x y : K) :
    ⟪bit V P b x, bit V P c y⟫_ℂ =
      if b = c then (if b then ⟪V x, P (V y)⟫_ℂ else ⟪x, y⟫_ℂ - ⟪V x, P (V y)⟫_ℂ)
      else 0 := by
  have he : ⟪P (V x), V y⟫_ℂ = ⟪V x, P (V y)⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs _ _
  cases b <;> cases c <;>
    simp [bit, inner_sub_left, inner_sub_right, projection_inner hs hi, he]

/-- Coherently copying a bit is isometric before discarding the bit. -/
theorem bit_channel (V : K →ₗᵢ[ℂ] H) (hs : IsSelfAdjoint P) (hi : P * P = P) :
    Channel (bit V P) := by
  intro x y
  simpa [Fintype.sum_bool, bit_gram V hs hi] using
    hasSum_fintype (fun b ↦ ⟪bit V P b x, bit V P b y⟫_ℂ)

/-- Even with arbitrary syndrome outputs, pure-state recovery forces scalar
compression of the copied event. -/
theorem Restores.bit_scalar {D : H →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, K))}
    (h : Restores (bit V P) D) (hs : IsSelfAdjoint P) (hi : P * P = P) :
    ∃ q : ℂ, ∀ x y, ⟪V x, P (V y)⟫_ℂ = q * ⟪x, y⟫_ℂ := by
  simpa only [bit_gram V hs hi, ↓reduceIte] using h.scalar true true

/-- Scalar compression is also sufficient and allows both endpoint probabilities. -/
theorem corrects_bit_iff [CompleteSpace K] (V : K →ₗᵢ[ℂ] H) (hs : IsSelfAdjoint P)
    (hi : P * P = P) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Corrects (bit V P) (law q) ↔ ∀ x y, ⟪V x, P (V y)⟫_ℂ = q * ⟪x, y⟫_ℂ := by
  rw [corrects_iff _ _ (law_nonneg hq)]
  constructor
  · intro h
    simpa [bit_gram V hs hi, law] using h true true
  · intro h b c x y
    cases b <;> cases c <;> simp [bit_gram V hs hi, h, law, sub_mul]

end TDCSG.Physics.SiteDecoder
