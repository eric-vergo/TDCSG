/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameChord
public import TDCSG.Family.FrameEndpoints
import TDCSG.Family.SegmentCover

/-!
# Chords from collinear frame shifts

If independent shifts fail at an infinite seed, sufficiently short shifts are collinear.
After fixing one nonzero shift, a second shift can be made too short to be a rational
multiple of the first, by integrality. Their irrational ratio gives both an algebraic
chord and a split chord with one word per translation at each larger radius.
-/

@[expose] public section

open Complex Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R r : ℝ} {x : ℂ}

/-- Given a nonzero algebraic integer, every sufficiently short nonzero algebraic
integer on its real line is an irrational multiple of it. -/
theorem exists_irrational_smul_of_small_integral {u : ℂ} (hu : IsIntegral ℤ u) (hu₀ : u ≠ 0) :
    ∃ ε > 0, ∀ v : ℂ, IsIntegral ℤ v → v ≠ 0 → ‖v‖ < ε → determinant u v = 0 →
      ∃ a : ℝ, Irrational a ∧ v = a • u := by
  obtain ⟨ε, hε, hbound⟩ := exists_no_smul_bound hu hu₀
  refine ⟨ε, hε, fun v hv hv₀ hvε huv ↦ ?_⟩
  have hI : determinant u (I * u) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero two_ne_zero (mt normSq_eq_zero.mp hu₀)
  let a := determinant v (I * u) / determinant u (I * u)
  have he : v = a • u := by
    simpa only [a, huv, zero_div, zero_smul, add_zero] using
      (eq_smul_add_smul_of_determinant_ne_zero (z := v) hI)
  refine ⟨a, ?_, he⟩
  by_contra ha
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational ha
  apply hbound v hv hv₀ hvε q.den q.den_pos q.num
  rw [he, hq, ← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
    Rat.cast_def, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]

/-- Failure of independence at an infinite seed supplies arbitrarily short nonzero
frame shifts with irrational ratio. -/
theorem exists_irrational_smul_frameShift_of_not_hasSmallFrameBasis
    (hx : (orbit n n R R x).Infinite) (h : ¬ HasSmallFrameBasis n R x)
    {η : ℝ} (hη : 0 < η) :
    ∃ (u : ℂ) (a : ℝ), u ≠ 0 ∧ Irrational a ∧ FrameShift n R x u ∧ FrameShift n R x (a • u) ∧
      ‖u‖ < η ∧ ‖a • u‖ < η := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hx⟩
  unfold HasSmallFrameBasis at h
  push Not at h
  obtain ⟨δ, hδ, hdet⟩ := h
  obtain ⟨u, hu, hu₀, hu'⟩ :=
    exists_nonzero_frameShift_norm_lt hn hx (lt_min hη (half_pos hδ))
  obtain ⟨huη, huδ⟩ := lt_min_iff.mp hu'
  obtain ⟨ε, hε, hbound⟩ := exists_irrational_smul_of_small_integral (hu.isIntegral hn) hu₀
  obtain ⟨v, hv, hv₀, hv'⟩ :=
    exists_nonzero_frameShift_norm_lt hn hx (lt_min hε (lt_min hη (half_pos hδ)))
  obtain ⟨hvε, hvη, hvδ⟩ := (lt_min_iff.mp hv').imp_right lt_min_iff.mp
  have huv := hdet u v hu hv (by linarith)
  obtain ⟨a, ha, he⟩ := hbound v (hv.isIntegral hn) hv₀ hvε huv
  exact ⟨u, a, hu₀, ha, hu, he ▸ hv, huη, he ▸ hvη⟩

/-- At every larger radius, failure of independent small shifts at an infinite seed
gives an algebraic chord and a split chord with one word in each cover. -/
theorem hasAlgebraicChord_and_hasSplitChord_of_not_hasSmallFrameBasis
    (hx : (orbit n n R R x).Infinite) (h : ¬ HasSmallFrameBasis n R x) (hr : R < r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨u, a, hu₀, ha, hu, hv, hu', hv'⟩ :=
    exists_irrational_smul_frameShift_of_not_hasSmallFrameBasis hx h
      (η := (r - R) / 16) (by positivity)
  let v : Fin 4 → ℂ := ![u, a • u, u, a • u]
  have hframe (i : Fin 4) : FrameShift n R x (v i) := by
    fin_cases i <;> first | exact hu | exact hv
  have hsmall (i : Fin 4) : ‖v i‖ < (r - R) / 16 := by
    fin_cases i <;> first | exact hu' | exact hv'
  have h₁ : u ∈ AddSubgroup.closure (range v) := AddSubgroup.subset_closure ⟨0, rfl⟩
  have h₂ : a • u ∈ AddSubgroup.closure (range v) := AddSubgroup.subset_closure ⟨1, rfl⟩
  exact ⟨hasAlgebraicChord_of_small_frameShifts hn hr hframe hsmall hu₀ ha h₁ h₂,
    exists_hasSplitChord_of_small_frameShifts hr hframe hsmall hu₀ ha h₁ h₂⟩

end TDCSG.Family

end
