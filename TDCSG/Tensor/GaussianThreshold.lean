/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GaussianCut

/-!
# Integrating cuts at fixed direction

A proper cut occurs on one half-open interval of thresholds, possibly
empty. The length is a continuous function of all site scores.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace TDCSG.Tensor

noncomputable section

variable {F R : Type*} [Fintype F] [Field R] {D : F → Type*} [∀ x, Fintype (D x)]
  (T : (∀ x, D x) → R)

private theorem rank_instance {X Y : Type*} (M : Matrix X Y R) (i j : Fintype Y) :
    @Matrix.rank X Y R i _ M = @Matrix.rank X Y R j _ M := by
  rw [Subsingleton.elim i j]

open Classical in
private def cutRank (U : Set F) := (flatten T U).rank

open Classical in
private theorem rank_compl_le (U : Set F) : cutRank T Uᶜ ≤ cutRank T U := by
  unfold cutRank
  let c : (∀ x : ↥(Uᶜ)ᶜ, D x) → (∀ x : U, D x) := fun a x ↦ a ⟨x, not_not.mpr x.2⟩
  have he : flatten T Uᶜ = (flatten T U).transpose.submatrix id c := by
    ext a b
    simp only [flatten, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    congr 1
    funext x
    by_cases h : x ∈ U <;> simp [merge, c, h]
  rw [he]
  convert! ((flatten T U).transpose.rank_submatrix_le id c).trans_eq
    (Matrix.rank_transpose _) using 1
  exact rank_instance _ _ _

theorem logRank_compl (U : Set F) : logRank T Uᶜ = logRank T U := by
  classical
  have h : cutRank T Uᶜ = cutRank T U :=
    le_antisymm (rank_compl_le T U) (by simpa only [compl_compl] using rank_compl_le T Uᶜ)
  exact congrArg (fun n : ℕ ↦ logb 2 n) h

@[simp] theorem logRank_empty : logRank T ∅ = 0 := by
  classical
  have h : cutRank T ∅ ≤ 1 := by
    unfold cutRank
    convert! ((flatten T ∅).rank_le_card_height.trans (by simp : _ ≤ 1)) using 1
    exact rank_instance _ _ _
  change logb 2 (cutRank T ∅) = 0
  interval_cases hr : cutRank T ∅ <;> simp

@[simp] theorem logRank_univ : logRank T Set.univ = 0 := by
  simpa using logRank_compl T ∅

open Classical in
private def layer (U : Set F) (f : F → ℝ) (h : ℝ) : ℝ :=
  if {x | h < f x} = U then logRank T U else 0

private theorem sum_layer (f : F → ℝ) (h : ℝ) :
    logRank T {x | h < f x} = ∑ U : Set F, layer T U f h := by
  classical
  simp [layer]

open Classical in
private theorem proper_layer (U : Set F) (f : F → ℝ) (a : (Uᶜ).toFinset.Nonempty)
    (b : U.toFinset.Nonempty) : layer T U f =
      (Set.Ico ((Uᶜ).toFinset.sup' a f) (U.toFinset.inf' b f)).indicator
        (fun _ ↦ logRank T U) := by
  classical
  funext h
  simp only [layer, Set.indicator, Set.mem_Ico, Finset.sup'_le_iff, Finset.lt_inf'_iff,
    Set.mem_toFinset, Set.mem_compl_iff]
  congr 1
  ext
  simp only [Set.ext_iff, Set.mem_ofPred_eq]
  grind

private theorem layer_integrable (U : Set F) (f : F → ℝ) : Integrable (layer T U f) := by
  classical
  by_cases ha : (Uᶜ).toFinset.Nonempty
  · by_cases hb : U.toFinset.Nonempty
    · rw [proper_layer T U f ha hb, integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const (by rw [volume_Ico]; finiteness)
    · have h : U = ∅ := by simpa using not_nonempty_iff_eq_empty.mp hb
      rw [show layer T U f = 0 by funext x; simp [h, layer]]
      simp
  · have h : U = Set.univ := by simpa using not_nonempty_iff_eq_empty.mp ha
    rw [show layer T U f = 0 by funext x; simp [h, layer]]
    simp

private theorem layer_continuous (U : Set F) :
    Continuous (fun f : F → ℝ ↦ ∫ h, layer T U f h) := by
  classical
  by_cases ha : (Uᶜ).toFinset.Nonempty
  · by_cases hb : U.toFinset.Nonempty
    · simp_rw [proper_layer T U _ ha hb, integral_indicator measurableSet_Ico,
        setIntegral_const, volume_real_Ico, smul_eq_mul]
      have h₁ := Continuous.finset_sup'_apply (f := fun x (f : F → ℝ) ↦ f x) ha
        (fun x _ ↦ continuous_apply x)
      have h₂ := Continuous.finset_inf'_apply (f := fun x (f : F → ℝ) ↦ f x) hb
        (fun x _ ↦ continuous_apply x)
      exact ((h₂.sub h₁).max continuous_const).mul continuous_const
    · have h : U = ∅ := by simpa using not_nonempty_iff_eq_empty.mp hb
      simp [h, layer, continuous_const]
  · have h : U = Set.univ := by simpa using not_nonempty_iff_eq_empty.mp ha
    simp [h, layer, continuous_const]

theorem integrable_threshold (f : F → ℝ) :
    Integrable (fun h ↦ logRank T {x | h < f x}) := by
  classical
  simp_rw [sum_layer]
  exact integrable_finsetSum _ fun U _ ↦ layer_integrable T U f

theorem continuous_threshold :
    Continuous (fun f : F → ℝ ↦ ∫ h, logRank T {x | h < f x}) := by
  classical
  have he (f : F → ℝ) : (∫ h, logRank T {x | h < f x}) =
      ∑ U : Set F, ∫ h, layer T U f h := by
    simp_rw [sum_layer]
    exact integral_finsetSum _ (fun U _ ↦ layer_integrable T U f)
  simp_rw [he]
  exact continuous_finsetSum _ fun U _ ↦ layer_continuous T U

end

end TDCSG.Tensor
