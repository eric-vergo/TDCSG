/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.WeightedOrbit
import Mathlib.Tactic

/-!
# Approximate recovery on two cuts

Two different decoder projections give one overlap. Keeping the projected
vectors unnormalized lets the loss enter additively even on rare events.
The weighted bound needs the symmetry only on the second vector.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.ApproximateOrbit

open WeightedOrbit
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A test's retained mass minus two squared decoder errors controls
the cross overlap. The test can be any linear contraction. -/
theorem testOverlap (Q : E →ₗ[ℂ] E) (ψ u v : E) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) :
    ‖Q ψ‖ ^ 2 - ‖ψ - u‖ ^ 2 - ‖ψ - v‖ ^ 2 ≤ 2 * (inner ℂ (Q u) (Q v)).re := by
  have hu := pow_le_pow_left₀ (norm_nonneg _) (hQ (ψ - u)) 2
  have hv := pow_le_pow_left₀ (norm_nonneg _) (hQ (ψ - v)) 2
  have h := sq_nonneg ‖Q ψ - Q u - Q v‖
  rw [map_sub] at hu hv
  rw [norm_sub_sq (𝕜 := ℂ), inner_sub_left, map_sub] at h
  rw [norm_sub_sq (𝕜 := ℂ)] at hv
  change _ ≤ 2 * RCLike.re (inner ℂ (Q u) (Q v))
  linarith only [hu, hv, h]

variable {X Y I Z : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype Z]

/-- The reciprocal column bounds may hold for different complex amplitudes.
Only the second cut needs the factor of `h` from identical images. -/
theorem crossSlice (s : X → ℝ) (t : Y → ℝ) (u v : X → Y → I → ℂ) {a h : ℝ}
    (hs : ∀ x, 0 < s x) (ht : ∀ y, 0 < t y)
    (hs₁ : ∑ x, s x ≤ 1) (ht₁ : ∑ y, t y ≤ 1) (ha : 0 ≤ a) (hh : 0 < h)
    (hX : ∀ y, weightedSq s (fun x ↦ u x y) ≤ a)
    (hY : ∀ x, weightedSq t (v x) ≤ a / h) :
    ‖∑ x, ∑ y, ∑ i, conj (u x y i) * v x y i‖ * Real.sqrt h ≤ a := by
  let r (q : X × Y × I) := conj (u q.1 q.2.1 q.2.2) * v q.1 q.2.1 q.2.2
  let f (q : X × Y × I) := ‖u q.1 q.2.1 q.2.2‖ ^ 2 / s q.1 * t q.2.1
  let g (q : X × Y × I) := ‖v q.1 q.2.1 q.2.2‖ ^ 2 / t q.2.1 * s q.1
  have hf (q) : 0 ≤ f q := mul_nonneg (div_nonneg (sq_nonneg _) (hs _).le) (ht _).le
  have hg (q) : 0 ≤ g q := mul_nonneg (div_nonneg (sq_nonneg _) (ht _).le) (hs _).le
  have hfg (q) : ‖r q‖ ^ 2 ≤ f q * g q := by
    simp only [r, f, g, norm_mul, Complex.norm_conj, mul_pow]
    have := hs q.1
    have := ht q.2.1
    apply le_of_eq
    field_simp
  have h₁ : ∑ q, f q ≤ a := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      _ = ∑ y, weightedSq s (fun x ↦ u x y) * t y := by
        simp only [f, weightedSq, Finset.sum_mul, Finset.sum_div]
      _ ≤ ∑ y, a * t y := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (hX y) (ht y).le
      _ ≤ a := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right ha ht₁
  have h₂ : ∑ q, g q ≤ a / h := by
    calc
      _ = ∑ x, weightedSq t (v x) * s x := by
        simp only [g, weightedSq, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_div]
      _ ≤ ∑ x, a / h * s x := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (hY x) (hs x).le
      _ ≤ a / h := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (div_nonneg ha hh.le) hs₁
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun q _ ↦ hf q) (fun q _ ↦ hg q) (fun q _ ↦ hfg q)
  rw [show (∑ x, ∑ y, ∑ i, conj (u x y i) * v x y i) = ∑ q, r q by
    simp only [r, Fintype.sum_prod_type]]
  refine (sq_le_sq₀ (by positivity) ha).mp ?_
  rw [mul_pow, Real.sq_sqrt hh.le]
  calc
    _ ≤ (a * (a / h)) * h := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ r) 2).trans
        (hsq.trans (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun q _ ↦ hg q) ha))
    _ = _ := by field_simp

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- Distinct flattenings and a separate preimage count on each slice.
Neither projected vector needs to be normalized. -/
theorem crossOperator {G : Z → Type*} [∀ z, Fintype (G z)] [∀ z, Nonempty (G z)]
    (s : X → ℝ) (t : Y → ℝ) (u v : Z → X → Y → I → ℂ) {K : ℝ}
    (hs : ∀ x, 0 < s x) (ht : ∀ y, 0 < t y)
    (hs₁ : ∑ x, s x ≤ 1) (ht₁ : ∑ y, t y ≤ 1) (hK : 0 < K)
    (M : D →ₗ[ℂ] (X → I → ℂ)) (N : E →ₗ[ℂ] (Y → I → ℂ))
    (hM : ∀ w, weightedSq s (M w) ≤ 1 / K * ‖w‖ ^ 2)
    (hN : ∀ w, weightedSq t (N w) ≤ 1 / K * ‖w‖ ^ 2)
    (hX : ∀ z y, ∃ w, ‖w‖ = 1 ∧ M w = fun x ↦ u z x y)
    (hY : ∀ z x, ∃ w : G z → E, Orthonormal ℂ w ∧ ∀ g, N (w g) = v z x) :
    ‖∑ z, ∑ x, ∑ y, ∑ i, conj (u z x y i) * v z x y i‖ ≤
      ∑ z, (1 / K) / Real.sqrt (Fintype.card (G z)) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  apply (le_div_iff₀ (by positivity)).mpr
  refine crossSlice s t (u z) (v z) hs ht hs₁ ht₁ (by positivity) (by positivity) ?_ ?_
  · intro y
    obtain ⟨w, hw, he⟩ := hX z y
    simpa only [hw, one_pow, mul_one, he] using hM w
  · intro x
    obtain ⟨w, hw, he⟩ := hY z x
    exact commonImage N t hN w hw (v z x) he

end TDCSG.Physics.ApproximateOrbit
