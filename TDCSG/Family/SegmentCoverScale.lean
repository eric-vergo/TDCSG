/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCubeScale

/-!
# Repeating a translation on one side of a split cube

The intermediate starting points remain in the parallelepiped, so a cover on
a common set can be repeated in just one direction.
-/

@[expose] public section

open Set

namespace TDCSG.Family

/-- A real scalar in the unit interval can only decrease the norm. -/
theorem norm_smul_le_of_unit_interval {a : ℝ} (ha : a ∈ Icc 0 1) (v : ℂ) :
    ‖a • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg ha.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ha.2

/-- A cover may be used on any subset of its domain. -/
theorem HasWordCover.mono_set {n M : ℕ} {r : ℝ} {d : ℂ} {K T : Set ℂ}
    (h : HasWordCover n r M K d) (hT : T ⊆ K) : HasWordCover n r M T d := by
  obtain ⟨W, hW, hcov⟩ := h
  exact ⟨W, hW, fun z hz ↦ hcov z (hT hz)⟩

/-- Covers on a common set give a split cube when the first translation is repeated
and the resulting parallelepiped is contained in the covered set. -/
theorem splitCube_of_repeated_cover {n N A B C : ℕ} {r : ℝ} {a h w d : ℂ} {K : Set ℂ}
    (hN : 0 < N) (hh : HasWordCover n r A K h) (hw : HasWordCover n r B K w)
    (hd : HasWordCover n r C K d)
    (hK : ∀ i j k : ℝ, i ∈ Icc 0 1 → j ∈ Icc 0 1 → k ∈ Icc 0 1 →
      a + i • (N • h) + j • w + k • d ∈ K)
    (hspan : ∃ u v : ℝ, u ∈ Icc 0 1 ∧ v ∈ Icc 0 1 ∧ d = u • (N • h) + v • w)
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • (N • h) + j • w) :
    SplitCube n r (max (A ^ N) (max B C)) a (N • h) w d := by
  refine ⟨?_, ?_, ?_, hspan, hne⟩
  · apply HasWordCover.mono_card _ (le_max_left _ _)
    apply hh.nsmul
    rintro _ ⟨j, k, hj, hk, rfl⟩ m hm
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hi : (m : ℝ) / N ∈ Icc 0 1 :=
      ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.mpr hm.le)⟩
    have he : ((m : ℝ) / N) • (N • h) = m • h := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ hN'.ne',
        Nat.cast_smul_eq_nsmul]
    rw [add_right_comm, add_right_comm a, ← he]
    exact hK _ _ _ hi hj hk
  · apply HasWordCover.mono_card _ (le_max_of_le_right (le_max_left _ _))
    apply hw.mono_set
    rintro _ ⟨i, k, hi, hk, rfl⟩
    simpa only [zero_smul, add_zero] using hK i 0 k hi (by simp) hk
  · apply HasWordCover.mono_card _ (le_max_of_le_right (le_max_right _ _))
    apply hd.mono_set
    rintro _ ⟨i, j, hi, hj, rfl⟩
    simpa only [zero_smul, add_zero] using hK i j 0 hi hj (by simp)

end TDCSG.Family

end
