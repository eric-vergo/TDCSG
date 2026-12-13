/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Shared
public import TDCSG.Tensor.CutWidth

/-!
# Threshold cuts of placed tensors

Integrate actual matrix ranks. The logarithmic value is intended for nonzero tensors.
-/

@[expose] public section

open MeasureTheory Real

namespace TDCSG.Tensor

noncomputable section

variable {F I R : Type*} (z : F → ℂ) (p : F → I)

/-- Upper side of an oriented affine cut. -/
def above (t h : ℝ) : Set F := {x | h < proj t (z x)}

variable [Fintype F]

open Classical in
/-- All positions carrying the index `i`. -/
def sites (i : I) : Finset ℂ := (Finset.univ.filter (fun x ↦ p x = i)).image z

open Classical in
/-- Contribution of an index to the binary log rank. -/
def contribution (i : I) (c t h : ℝ) : ℝ :=
  if Split p (above z t h) i then c else 0

theorem split_above_iff (i : I) (t h : ℝ) :
    Split p (above z t h) i ↔
    (∃ w ∈ sites z p i, proj t w ≤ h) ∧ (∃ w ∈ sites z p i, h < proj t w) := by
  classical
  simp [Split, above, sites]
  grind

theorem contribution_integral (i : I) (c t : ℝ) :
    Integrable (contribution z p i c t) ∧
    (∫ h, contribution z p i c t h) = width (sites z p i) t * c := by
  classical
  by_cases hs : (sites z p i).Nonempty
  · let a := (sites z p i).inf' hs (proj t)
    let b := (sites z p i).sup' hs (proj t)
    have he : contribution z p i c t = (Set.Ico a b).indicator (fun _ ↦ c) := by
      funext h
      simp only [contribution, split_above_iff, Set.indicator, Set.mem_Ico, a, b,
        Finset.inf'_le_iff, Finset.lt_sup'_iff]
    have hab : a ≤ b := by
      obtain ⟨x,hx⟩ := hs
      exact (Finset.inf'_le _ hx).trans (Finset.le_sup' _ hx)
    rw [he, integrable_indicator_iff measurableSet_Ico,
      integral_indicator measurableSet_Ico, setIntegral_const, volume_real_Ico_of_le hab,
      smul_eq_mul, width, dite_eq_left hs]
    exact ⟨integrableOn_const (by rw [volume_Ico]; finiteness), rfl⟩
  · have h0 : contribution z p i c t = 0 := by
      funext h
      simp [contribution, split_above_iff, Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [h0, width, hs]

variable [Field R] {D : F → Type*} [∀ x, Fintype (D x)]

open Classical in
/-- Binary logarithm of the rank across `U`. Used only on nonzero tensors. -/
def logRank (T : (∀ x, D x) → R) (U : Set F) : ℝ :=
  logb 2 (flatten T U).rank

/-- Half the integral over axes of the integrated logarithmic cut rank. -/
def cutValue (T : (∀ x, D x) → R) : ℝ :=
  (∫ t in (0 : ℝ)..π, ∫ h, logRank T (above z t h)) / 2

variable [Fintype I] (R) (L : I → Type*) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]

open Classical in
theorem logRank_shared (U : Set F) :
    logRank (shared R p L) U =
      ∑ i, if Split p U i then logb 2 (Fintype.card (L i)) else 0 := by
  rw [logRank, rank_shared, Nat.cast_prod, logb_prod _ _ (by intros; positivity),
    ← Fintype.sum_subtype_add_sum_subtype (Split p U)]
  simp only [Subtype.property, ite_true]
  simp [show ∀ i : {i // ¬ Split p U i}, ¬ Split p U i from fun i ↦ i.2]

theorem integral_logRank_shared (t : ℝ) :
    (∫ h, logRank (shared R p L) (above z t h)) =
      ∑ i, width (sites z p i) t * logb 2 (Fintype.card (L i)) := by
  simp_rw [logRank_shared]
  change (∫ h, ∑ i, contribution z p i (logb 2 (Fintype.card (L i))) t h) = _
  rw [integral_finsetSum _ (f := fun i ↦ contribution z p i (logb 2 (Fintype.card (L i))) t)
    (fun i _ ↦ (contribution_integral ..).1)]
  exact Finset.sum_congr rfl fun i _ ↦ (contribution_integral ..).2

/-- Planar cut value of an arbitrary product of shared indices. -/
theorem cutValue_shared :
    cutValue z (shared R p L) =
      ∑ i, delta (sites z p i) * logb 2 (Fintype.card (L i)) := by
  simp_rw [cutValue, integral_logRank_shared]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, delta, div_mul_eq_mul_div]
  · exact fun i _ ↦ ((continuous_width _).mul continuous_const).intervalIntegrable _ _

end

end TDCSG.Tensor
