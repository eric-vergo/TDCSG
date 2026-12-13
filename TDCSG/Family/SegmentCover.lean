/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameEndpoints
public import TDCSG.Family.SplitCubeScale
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# Translation covers from dense endpoints

Differences of endpoints of frames with a common linear part are algebraic integers.
Each short difference acts by translation near every endpoint, with a uniform radius
margin. Compactness gives a finite cover on each compact subset of the closure.
-/

@[expose] public section

open Complex Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {S r : ℝ} {x α a b c v : ℂ} {K : Set ℂ}

private theorem isIntegral_globalWord (hn : n ≠ 0) (w : List Letter) {z : ℂ}
    (hz : IsIntegral ℤ z) : IsIntegral ℤ (globalWord n w z) := by
  induction w generalizing z with
  | nil => exact hz
  | cons l w ih =>
    have hc : IsIntegral ℤ l.center := by
      cases l <;> first | exact (isIntegral_one (R := ℤ) (B := ℂ)).neg | exact isIntegral_one
    have hf : IsIntegral ℤ (l.factor n) := by
      apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
      have hp : l.factor n ^ n = 1 := by
        have hi := exp_rotationAngle_pow_self hn
        have hi' := hi
        rw [exp_neg, inv_pow, inv_eq_one] at hi'
        cases l <;> first | exact hi | exact hi'
      rw [hp]
      exact isIntegral_one
    exact ih (hc.add (hf.mul (hz.sub hc)))

/-- Subtracting two endpoints with a common linear part cancels the contribution
of the seed, leaving an algebraic integer. -/
theorem isIntegral_sub_of_mem_frameEndpoints (hn : n ≠ 0)
    (hb : b ∈ frameEndpoints n S x α) (hc : c ∈ frameEndpoints n S x α) :
    IsIntegral ℤ (c - b) := by
  obtain ⟨u, -, hu⟩ := hb
  obtain ⟨w, -, hw⟩ := hc
  have hi := (isIntegral_globalWord hn w isIntegral_zero).sub
    (isIntegral_globalWord hn u isIntegral_zero)
  rwa [hu, hw, add_sub_add_left_eq_sub] at hi

/-- A sufficiently small nonzero algebraic integer has infinite order modulo
the integer multiples of a prescribed nonzero algebraic integer. -/
theorem exists_no_smul_bound (hv : IsIntegral ℤ v) (hv0 : v ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℂ, IsIntegral ℤ d → d ≠ 0 → ‖d‖ < ε →
      ∀ k : ℕ, 0 < k → ∀ i : ℤ, k • d ≠ i • v := by
  have hI : IsIntegral ℤ I :=
    IsIntegral.of_pow (n := 2) (by norm_num) (I_sq ▸ (isIntegral_one (R := ℤ) (B := ℂ)).neg)
  have hdet : determinant v (I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero (by norm_num) (fun h ↦ hv0 (normSq_eq_zero.1 h))
  obtain ⟨ε, hε, hbound⟩ := exists_integral_displacement_bound hv (hI.mul hv) hdet
  refine ⟨ε, hε, fun d hd hd0 hlt k hk i ↦ ?_⟩
  obtain ⟨_, _, -, -, -, -, hne⟩ := hbound d hd hd0 hlt
  simpa only [zero_zsmul, add_zero] using hne k hk i 0

private theorem exists_translation_between_endpoints (hα : ‖α‖ = 1)
    (hb : b ∈ frameEndpoints n S x α) (hc : c ∈ frameEndpoints n S x α) :
    ∃ w : List Letter, WordValid n S w b b ∧ ∀ z, globalWord n w z = z + (c - b) := by
  obtain ⟨u, hu, hgu⟩ := hb
  obtain ⟨w, hw, hgw⟩ := hc
  have hu0 : globalWord n u x = b := by simp [hgu]
  refine ⟨u.reverse.map inverseLetter ++ w, ?_, fun z ↦ ?_⟩
  · rw [← hu0, wordValid_append_iff, globalWord_reverse_inverse]
    exact ⟨wordValid_reverse_inverse hu, hw⟩
  · have hα0 : α ≠ 0 := norm_ne_zero_iff.1 (hα.symm ▸ one_ne_zero)
    have he : globalWord n u ((z - b) / α + x) = z := by
      rw [hgu, add_sub_cancel_right, mul_div_cancel₀ _ hα0, sub_add_cancel]
    rw [← he, globalWord_append, globalWord_reverse_inverse, hgw, hgu]
    abel

private theorem exists_translation_at_endpoint (hα : ‖α‖ = 1)
    (hb : b ∈ frameEndpoints n S x α) (hc : c ∈ frameEndpoints n S x α)
    (ha : a ∈ frameEndpoints n S x α) :
    ∃ w : List Letter, WordValid n (S + ‖c - b‖) w a a ∧
      ∀ z, globalWord n w z = z + (c - b) := by
  obtain ⟨u, hu, hgu⟩ := exists_translation_between_endpoints hα ha hc
  obtain ⟨w, hw, hgw⟩ := exists_translation_between_endpoints hα hb ha
  refine ⟨u ++ w, (wordValid_append_iff _ _ _).2 ⟨hu.mono (le_add_of_nonneg_right
    (norm_nonneg _)), ?_⟩, fun z ↦ ?_⟩
  · rw [hgu, add_sub_cancel]
    simpa only [add_sub_cancel] using wordValid_add (v := c - b) hw
  · rw [globalWord_append, hgu, hgw]
    abel

/-- A short difference of endpoints with a common linear part has a finite word
cover on each compact subset of their closure at a larger radius. -/
theorem exists_hasWordCover_sub_of_mem_frameEndpoints (hα : ‖α‖ = 1)
    (hb : b ∈ frameEndpoints n S x α) (hc : c ∈ frameEndpoints n S x α)
    (hlt : ‖c - b‖ < r - S) (hK : IsCompact K) (hsub : K ⊆ closure (frameEndpoints n S x α)) :
    ∃ M, HasWordCover n r M K (c - b) := by
  classical
  let E := frameEndpoints n S x α
  let δ := r - S - ‖c - b‖
  have hδ : 0 < δ := sub_pos.mpr hlt
  choose w hw hglob using fun a : E ↦ exists_translation_at_endpoint hα hb hc a.property
  have hcover : K ⊆ ⋃ a : E, ball (a : ℂ) δ := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := Metric.mem_closure_iff.1 (hsub hz) δ hδ
    exact mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball.2 hza⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun a : E ↦ ball (a : ℂ) δ)
    (fun _ ↦ isOpen_ball) hcover
  refine ⟨_, T.image w, le_rfl, fun z hz ↦ ?_⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (hT hz)
  refine ⟨w a, Finset.mem_image_of_mem _ ha, hglob a, ?_⟩
  have hdist : ‖z - (a : ℂ)‖ < r - S - ‖c - b‖ := by
    rw [← dist_eq_norm]
    exact mem_ball.mp hza
  have hh := (wordValid_add (v := z - (a : ℂ)) (hw a)).mono (r' := r)
    (by linarith only [hdist])
  simpa only [add_sub_cancel] using hh

end TDCSG.Family

end
