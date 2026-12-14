/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarAction

/-!
# Eliminating one column over an arbitrary field
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Arithmetic

open Finset Matrix

noncomputable section

variable {K F : Type*} [Field K] {D : F → Type*} {U V : Set F}
    (r : Side D U) (c : Side D U → K)

/-- Replace the coordinates within a cut. -/
def replaceSide (a : ∀ x, D x) : ∀ x, D x := merge U r (fun i ↦ a i)

/-- Subtract a multiple of one row across every column. -/
def eliminate : Module.End K ((∀ x, D x) → K) where
  toFun T a := T a - c (fun i ↦ a i) * T (replaceSide r a)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

private theorem rows_le {X Y : Type*} (A B : Matrix X Y K)
    (h : ∀ i, ∃ j, ∃ t : K, B.row i = A.row i - t • A.row j) :
    Submodule.span K (Set.range B.row) ≤ Submodule.span K (Set.range A.row) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, t, ht⟩ := h i
  rw [ht]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

variable [Fintype F] [∀ x, Fintype (D x)] (T : (∀ x, D x) → K)

open Classical in
/-- Every cut with the acting region on one side has nonincreasing rank. -/
theorem rank_eliminate_le (h : U ⊆ V ∨ U ⊆ Vᶜ) :
    (flatten (eliminate r c T) V).rank ≤ (flatten T V).rank := by
  rcases h with h | h
  · rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
    refine Submodule.finrank_mono (rows_le _ _ fun a ↦
      ⟨fun i ↦ if hi : i.val ∈ U then r ⟨_, hi⟩ else a i, c (fun i ↦ a ⟨_, h i.2⟩), ?_⟩)
    funext b
    simp only [row_apply, flatten, of_apply, eliminate, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    · exact congrArg c (funext fun i ↦ dite_eq_left (h i.2))
    · apply congrArg T
      funext x
      by_cases hx : x ∈ U
      · simp [replaceSide, merge, hx, h hx]
      · by_cases hy : x ∈ V <;> simp [replaceSide, merge, hx, hy]
  · rw [← rank_transpose, ← rank_transpose (flatten T V),
      rank_eq_finrank_span_row, rank_eq_finrank_span_row]
    refine Submodule.finrank_mono (rows_le _ _ fun b ↦
      ⟨fun i ↦ if hi : i.val ∈ U then r ⟨_, hi⟩ else b i, c (fun i ↦ b ⟨_, h i.2⟩), ?_⟩)
    funext a
    simp only [row_apply, transpose_apply, flatten, of_apply, eliminate, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    · exact congrArg c (funext fun i ↦ dite_eq_right (h i.2))
    · apply congrArg T
      funext x
      by_cases hx : x ∈ U
      · simp [replaceSide, merge, hx, show x ∉ V from h hx]
      · by_cases hy : x ∈ V <;> simp [replaceSide, merge, hx, hy]

open Classical in
/-- Clearing a nonzero column strictly decreases rank. -/
theorem rank_eliminate_lt (b : Side D Uᶜ) (hr : flatten T U r b ≠ 0)
    (hc : ∀ a, c a * flatten T U r b = flatten T U a b) :
    (flatten (eliminate r c T) U).rank < (flatten T U).rank := by
  have he (a : Side D U) :
      (flatten (eliminate r c T) U).row a =
        (flatten T U).row a - c a • (flatten T U).row r := by
    funext y
    have hr' : replaceSide r (merge U a y) = merge U r y := by
      funext x
      by_cases hx : x ∈ U <;> simp [replaceSide, merge, hx]
    have ha : (fun i : U ↦ merge U a y i) = a := funext fun i ↦ dite_eq_left i.2
    change T _ - c _ * T _ = T _ - c a * T _
    rw [ha, hr']
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  refine Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (rows_le _ _ fun i ↦ ⟨_, _, he i⟩) ?_)
  intro h
  have hz : Submodule.span K (Set.range (flatten (eliminate r c T) U).row) ≤
      LinearMap.ker (LinearMap.proj b) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    rw [he]
    exact sub_eq_zero.mpr (hc a).symm
  exact hr (hz (h (Submodule.subset_span ⟨r, rfl⟩)))

end

end TDCSG.Tensor.Laminar.Arithmetic
