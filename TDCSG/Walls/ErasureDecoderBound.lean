/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureDecoderState
public import TDCSG.Walls.InfiniteErasure

/-!
# Projection bounds for arbitrary isometric encoders and decoders

The operational statements refer directly to the squared norm of the ideal
component in the joint state after erasure and decoding.
-/

public noncomputable section

open scoped lp InnerProductSpace

namespace TDCSG.InfiniteErasure

variable {N : ℕ} {Label H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The images of all logical basis states under the physical encoding. -/
@[expose] def columns (V : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin N → Label, ℂ)) (j : ℕ) :
    ℓ²(Fin N → Label, ℂ) := V (lp.single 2 j 1)

theorem orthonormal_columns (V : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin N → Label, ℂ)) :
    Orthonormal ℂ (columns V) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [columns, LinearIsometry.inner_map_map, lp.inner_single_left]
  by_cases h : i = j
  · simp [h]
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, ite_eq_right_iff.mpr (by simp [h])]

namespace Decoder

variable (V : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin N → Label, ℂ)) (D : Decoder N Label H)

/-- One finite reference nearly witnesses the total upper bound across
all possible erased registers simultaneously. -/
theorem total_projected_lt (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Reference, ∑ i, ‖projected D (columns V) i p‖ ^ 2 < (N : ℝ) - 1 + ε := by
  simp_rw [← fidelity_eq_norm_projected_sq]
  exact total_fidelity_lt hN (orthonormal_columns V) (fiberBound D _) hε

/-- The separate worst fidelities sum to at most the number of survivors. -/
theorem sum_worst_projected_le (hN : 0 < N) :
    ∑ i, (⨅ p : Reference, ‖projected D (columns V) i p‖ ^ 2) ≤ (N : ℝ) - 1 := by
  simp_rw [← fidelity_eq_norm_projected_sq]
  exact sum_worst_fidelity_le hN (orthonormal_columns V) (fiberBound D _)

/-- For any single isometric encoder and any fixed decoding isometry at
each known loss position, at least one position obeys the upper bound. -/
theorem worst_projected_le (hN : 0 < N) :
    ∃ i, (⨅ p : Reference, ‖projected D (columns V) i p‖ ^ 2) ≤ 1 - 1 / (N : ℝ) := by
  simp_rw [← fidelity_eq_norm_projected_sq]
  exact worst_fidelity_le hN (orthonormal_columns V) (fiberBound D _)

end Decoder
end TDCSG.InfiniteErasure
