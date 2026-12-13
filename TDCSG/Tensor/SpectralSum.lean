/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Spectral

/-!
# The sum rule for arbitrary spectral points

Folding the blocks is a local linear map, so the result applies even if the
summands have different rank profiles on different cuts.
-/

@[expose] public section

open Function Real

namespace TDCSG.Tensor

variable {P : Type} [Fintype P] [Nonempty P] {K : Type*} [Field K]
  {D : P → Type} [∀ p, Fintype (D p)]

/-- Sum rule for arbitrary families with common output spaces. -/
def SpectralSumRule (φ : SpectralPoint P K) : Prop :=
  ∀ {J : Type} [Fintype J] (T : J → (∀ p, D p) → K), φ.val (∑ j, T j) ≤ ∑ j, φ.val (T j)

theorem restricts_add (A B : (∀ p, D p) → K) :
    Restricts id (directSum A B) id (A + B) := by
  classical
  refine ⟨fun p ↦ Matrix.of fun y x ↦
    if Sum.elim id id (x ⟨p,rfl⟩) = y ⟨p,rfl⟩ then 1 else 0, fun y ↦ ?_⟩
  let g (x : ∀ p, D p ⊕ D p) := directSum A B x *
    ∏ p, if Sum.elim id id (x p) = y p then (1 : K) else 0
  change A y + B y = ∑ x, g x
  rw [← Fintype.sum_of_injective tag (tag_injective (D := D) (E := D))
    (g ∘ tag) g _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  · congr 1
    · rw [Finset.sum_eq_single y]
      · simp only [comp_apply, g, directSum, tag_injective.extend_apply]
        simp [tag]
      · intro x _ hxy
        obtain ⟨p,hp⟩ := Function.ne_iff.mp hxy
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p) (by simp [tag,hp]))
      · simp
    · rw [Finset.sum_eq_single y]
      · simp only [comp_apply, g, directSum, tag_injective.extend_apply]
        simp [tag]
      · intro x _ hxy
        obtain ⟨p,hp⟩ := Function.ne_iff.mp hxy
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p) (by simp [tag,hp]))
      · simp
  · intro x hx
    have he : directSum A B x = 0 := extend_apply' _ _ x hx
    simp [g, he]

theorem SpectralPoint.sum_le (φ : SpectralPoint P K) {J : Type*}
    (T : J → (∀ p, D p) → K) (s : Finset J) :
    φ.val (∑ j ∈ s, T j) ≤ ∑ j ∈ s, φ.val (T j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [φ.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (φ.mono (restricts_add ..)).trans ?_
    rw [φ.add]
    exact add_le_add le_rfl ih

theorem spectralSumRule (φ : SpectralPoint P K) : SpectralSumRule (D := D) φ :=
  fun T ↦ φ.sum_le T _

/-- A bound before taking logarithms. A common upper bound on the *values* suffices. -/
theorem SpectralPoint.log_sum_le (φ : SpectralPoint P K) {J : Type*} [Fintype J]
    (T : J → (∀ p, D p) → K) {B a : ℝ} (ha : 0 ≤ a) (h : ∀ j, φ.val (T j) ≤ B)
    (hpos : 0 < φ.val (∑ j, T j)) :
    a * logb 2 (φ.val (∑ j, T j)) ≤ a * logb 2 B + a * logb 2 (Fintype.card J) := by
  have hu : φ.val (∑ j, T j) ≤ B * Fintype.card J := by
    refine (φ.sum_le T _).trans ?_
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)
  have hn := mul_ne_zero_iff.mp (hpos.trans_le hu).ne'
  rw [← mul_add, ← Real.logb_mul hn.1 hn.2]
  exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le (by norm_num) hpos hu) ha

end TDCSG.Tensor
