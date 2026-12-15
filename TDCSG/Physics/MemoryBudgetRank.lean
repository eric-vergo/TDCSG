/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Physics.SurplusMemory
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Uniform erased targets for an isometric encoder
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped ComplexConjugate

namespace TDCSG.Physics.SurplusMemory

variable {E S I X : Type*} [Fintype E] [Fintype S] [Fintype I] [Fintype X]

/-- Reshape the entangled input into erased-reference rows and survivor columns.
The factor for normalization is applied on taking the partial trace. -/
def reshape (A : Matrix (E × S) I ℂ) : Matrix (E × I) S ℂ :=
  of fun p s ↦ A (p.1, s) p.2

/-- The erased-reference marginal with a maximally entangled reference. -/
def erasedRef (A : Matrix (E × S) I ℂ) : Matrix (E × I) (E × I) ℂ :=
  (Fintype.card I : ℂ)⁻¹ • (reshape A * (reshape A)ᴴ)

private theorem reshape_trace (A : Matrix (E × S) I ℂ) :
    ((reshape A)ᴴ * reshape A).trace = (Aᴴ * A).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, reshape, of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := univ (α := I)) (t := univ (α := E))]
  apply sum_congr rfl
  intro e _
  rw [Finset.sum_comm]

/-- The deficit comes from the zero eigenvalues. For a scalar target
the sum of absolute eigenvalue shifts is the trace norm of the difference. -/
theorem uniform_deficit [DecidableEq X] (D : Matrix X X ℂ) (hD : D.IsHermitian)
    {s : ℕ} {u : ℝ} (hu : 0 ≤ u) (hr : D.rank ≤ s) :
    (Fintype.card X - s : ℕ) * u ≤ ∑ x, |hD.eigenvalues x - u| := by
  classical
  let Z := univ.filter fun x ↦ ¬hD.eigenvalues x ≠ 0
  have hz : Z.card = Fintype.card X - D.rank := by
    rw [hD.rank_eq_card_non_zero_eigs, ← Fintype.card_subtype_compl]
    exact (Fintype.card_subtype _).symm
  calc
    _ ≤ (Z.card : ℝ) * u := by
      rw [hz]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left hr _) hu
    _ = ∑ x ∈ Z, |hD.eigenvalues x - u| := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx ↦ ?_
      simp [not_not.mp (mem_filter.mp hx).2, abs_of_nonneg hu]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)

/-- Restrict only the erased words. All reference entries, including
off-diagonal entries, are kept. -/
def erasedBlock (A : Matrix (E × S) I ℂ) (x : X ↪ E) :=
  (erasedRef A).submatrix (Prod.map x id) (Prod.map x id)

omit [Fintype E] [Fintype X] in
theorem erasedBlock_hermitian (A : Matrix (E × S) I ℂ) (x : X ↪ E) :
    (erasedBlock A x).IsHermitian := by
  exact ((isHermitian_mul_conjTranspose_self _).smul
    (show IsSelfAdjoint (Fintype.card I : ℂ)⁻¹ by simp [IsSelfAdjoint])).submatrix _

/-- For an isometric encoder the full state has unit trace. In an erased
block with at most `T.card` compatible survivor words, testing the uniform
target of mass `p` costs at least one target eigenvalue per missing rank. -/
theorem uniform_target [DecidableEq I] [DecidableEq X] [Nonempty I]
    (A : Matrix (E × S) I ℂ) (hA : Aᴴ * A = 1)
    (x : X ↪ E) (T : Finset S) (hs : ∀ e i s, s ∉ T → A (x e, s) i = 0)
    {p : ℝ} (hp : 0 ≤ p) :
    let u := p / (Fintype.card X * Fintype.card I : ℝ)
    (erasedRef A).trace = 1 ∧ (erasedBlock A x).rank ≤ T.card ∧
      (Fintype.card X * Fintype.card I - T.card : ℕ) * u ≤
        ∑ y, |(erasedBlock_hermitian A x).eigenvalues y - u| := by
  have hr : (erasedBlock A x).rank ≤ T.card := by
    unfold erasedBlock erasedRef
    rw [← Matrix.smul_mul, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    refine (rank_mul_le_right _ _).trans (rank_le_card_of_support_subset _ T ?_)
    intro s hn
    by_contra h
    apply hn
    funext y
    simp [reshape, hs _ _ s h]
  refine ⟨?_, hr, ?_⟩
  · rw [erasedRef, trace_smul, trace_mul_comm, reshape_trace, hA, trace_one, smul_eq_mul]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · rw [← Fintype.card_prod]
    exact uniform_deficit _ _ (by positivity) hr

end TDCSG.Physics.SurplusMemory
