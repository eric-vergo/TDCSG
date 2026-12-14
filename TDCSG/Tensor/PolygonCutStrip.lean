/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutBasic

/-!
# Two parallel boundaries detect the next class member

Increasing a cut by one mark strictly raises its reading exactly when this is the first
member of a positive nonsingleton class in the cut. Apply this to consecutive blocks of a
single ordering by distinct projections.
-/

@[expose] public section

namespace TDCSG.Tensor.PolygonCut

noncomputable section

variable {F I : Type*} [Fintype I] (p : F → I) (w : I → ℕ) {A : Set F} {i j : F}

/-- A strict increase on insertion detects a previously untouched positive class
with at least two members. -/
theorem increase_iff (hi : i ∉ A) :
    profile p w A < profile p w (insert i A) ↔
      0 < w (p i) ∧ (∃ j, j ≠ i ∧ p j = p i) ∧ ∀ k ∈ A, p k ≠ p i := by
  classical
  let s (c : I) := {k | p k = c}
  have same (c : I) (hc : c ≠ p i) :
      cost (s c) (w c) A = cost (s c) (w c) (insert i A) := by
    have he : s c ⊆ insert i A ↔ s c ⊆ A := by
      simp only [s, Set.subset_def, Set.mem_insert_iff, Set.mem_ofPred_eq]
      grind
    simp [cost, he, Set.disjoint_insert_right, show i ∉ s c from Ne.symm hc]
  have cancel : ∑ c ∈ Finset.univ.erase (p i), cost (s c) (w c) A =
      ∑ c ∈ Finset.univ.erase (p i), cost (s c) (w c) (insert i A) :=
    Finset.sum_congr rfl fun c hc ↦ same c (Finset.mem_erase.mp hc).1
  unfold profile total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (p i)),
    ← Finset.add_sum_erase _ (fun c ↦ cost (s c) (w c) (insert i A)) (Finset.mem_univ (p i)),
    cancel, add_lt_add_iff_right]
  have h₀ : ¬ s (p i) ⊆ A := fun h ↦ hi (h rfl)
  have h₁ : ¬ Disjoint (s (p i)) (insert i A) := fun h ↦
    Set.disjoint_left.mp h (show i ∈ s (p i) from rfl) (.inl rfl)
  have h₂ : Disjoint (s (p i)) A ↔ ∀ k ∈ A, p k ≠ p i := by
    simp only [Set.disjoint_left, s, Set.mem_ofPred_eq]
    grind
  have h₃ : Disjoint (s (p i)) A →
      (s (p i) ⊆ insert i A ↔ ¬ ∃ j, j ≠ i ∧ p j = p i) := by
    simp only [Set.disjoint_left, s, Set.mem_ofPred_eq, Set.subset_def, Set.mem_insert_iff]
    grind
  change cost (s (p i)) (w (p i)) A < cost (s (p i)) (w (p i)) (insert i A) ↔ _
  rw [← h₂]
  by_cases hd : Disjoint (s (p i)) A
  · simp only [cost, h₀, h₁, hd, h₃ hd, ite_false, ite_true, and_true]
    split <;> grind
  · simp only [cost, h₀, h₁, hd, ite_false, and_false]
    split <;> grind

/-- For any block between two marked positions, detect the first hit of the left
endpoint's class at the right endpoint. -/
theorem next_iff (h : i ≠ j) (hi : i ∉ A) :
    (profile p w A < profile p w (insert i A) ∧
      profile p w (insert i (insert j A)) ≤ profile p w (insert j A)) ↔
      0 < w (p i) ∧ p j = p i ∧ ∀ k ∈ A, p k ≠ p i := by
  rw [increase_iff p w hi, ← not_lt, increase_iff p w (by simp [hi, h] : i ∉ insert j A)]
  simp only [Set.forall_mem_insert]
  grind

/-- Only intervals of one projected ordering are needed. Endpoints at the same
threshold are included or excluded as indicated by the interval notation. -/
theorem strip_next_iff {x : F → ℝ} (hx : Function.Injective x) (h : x i < x j) :
    (profile p w (x ⁻¹' Set.Ioo (x i) (x j)) < profile p w (x ⁻¹' Set.Ico (x i) (x j)) ∧
      profile p w (x ⁻¹' Set.Icc (x i) (x j)) ≤ profile p w (x ⁻¹' Set.Ioc (x i) (x j))) ↔
      0 < w (p i) ∧ p j = p i ∧ ∀ k, x i < x k → x k < x j → p k ≠ p i := by
  let A := x ⁻¹' Set.Ioo (x i) (x j)
  have he (k l : F) : x k = x l ↔ k = l := hx.eq_iff
  have hi : x ⁻¹' Set.Ico (x i) (x j) = insert i A := by
    ext k
    simp only [A, Set.mem_preimage, Set.mem_Ico, Set.mem_insert_iff, Set.mem_Ioo]
    grind
  have hj : x ⁻¹' Set.Ioc (x i) (x j) = insert j A := by
    ext k
    simp only [A, Set.mem_preimage, Set.mem_Ioc, Set.mem_insert_iff, Set.mem_Ioo]
    grind
  have hij : x ⁻¹' Set.Icc (x i) (x j) = insert i (insert j A) := by
    ext k
    simp only [A, Set.mem_preimage, Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioo]
    grind
  rw [hi, hj, hij, next_iff p w (ne_of_apply_ne x h.ne) (by simp [A] : i ∉ A)]
  simp [A]

end

end TDCSG.Tensor.PolygonCut
