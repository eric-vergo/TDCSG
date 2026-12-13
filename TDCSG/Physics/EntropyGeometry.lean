/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Entropy

/-!
# What labelled cut entropies determine

On a fixed labelled window, equality of all cut entropies is equivalent to equality of the
undirected edge multiplicities between distinct points. The multiplicity at i,j is half of
S(i) + S(j) - S(ij). Reversing every wire preserves all labelled cut entropies.
-/

@[expose] public section

namespace TDCSG.PermutationWires

noncomputable section

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The directed edges joining two labels, counted without distinguishing direction.
Only evaluated on distinct labels in the reconstruction theorem. -/
def multiplicity (f : Equiv.Perm X) (i j : X) : ℝ :=
  (if f i = j then 1 else 0) + (if f j = i then 1 else 0)

theorem multiplicity_comm (f : Equiv.Perm X) (i j : X) :
    multiplicity f i j = multiplicity f j i := add_comm _ _

private theorem sum_directed (f : Equiv.Perm X) (A B : Finset X) :
    (∑ i ∈ A, ∑ j ∈ B, if f i = j then (1 : ℝ) else 0) =
      (crossingSources f A B).card := by
  simp [crossingSources]

theorem renyiTwo_eq_sum (f : Equiv.Perm X) {A B : Finset X} (h : Disjoint A B) :
    renyiTwo (tensor f A B) = ∑ i ∈ A, ∑ j ∈ B, multiplicity f i j := by
  rw [renyiTwo_tensor f h, crossings, Nat.cast_add]
  simp only [multiplicity, Finset.sum_add_distrib]
  rw [sum_directed, Finset.sum_comm, sum_directed]

/-- On a fixed window s, label the first side by t. -/
def cutEntropy (f : Equiv.Perm X) (s t : Finset X) : ℝ :=
  renyiTwo (tensor f (s ∩ t) (s \ t))

theorem cutEntropy_eq_sum (f : Equiv.Perm X) (s t : Finset X) :
    cutEntropy f s t = ∑ i ∈ s ∩ t, ∑ j ∈ s \ t, multiplicity f i j :=
  renyiTwo_eq_sum f (by simp [Finset.disjoint_left]; grind)

theorem recover_multiplicity (f : Equiv.Perm X) {s : Finset X} {i j : X}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    (cutEntropy f s {i} + cutEntropy f s {j} - cutEntropy f s {i, j}) / 2 =
      multiplicity f i j := by
  let C := s \ {i, j}
  have h₁ : s \ {i} = insert j C := by ext x; simp [C]; grind
  have h₂ : s \ {j} = insert i C := by ext x; simp [C]; grind
  have h₃ : s ∩ {i, j} = {i, j} := Finset.inter_eq_right.mpr (by intro x hx; simp at hx; grind)
  simp only [cutEntropy_eq_sum, h₁, h₂, h₃,
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hi),
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hj), Finset.sum_singleton,
    Finset.sum_insert (show j ∉ C by simp [C]), Finset.sum_insert (show i ∉ C by simp [C]),
    Finset.sum_insert (show i ∉ ({j} : Finset X) by simp [hne]), multiplicity_comm f j i]
  unfold C
  ring

theorem cutEntropy_eq_iff (f g : Equiv.Perm X) (s : Finset X) :
    (∀ t, cutEntropy f s t = cutEntropy g s t) ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → multiplicity f i j = multiplicity g i j := by
  constructor
  · intro h i hi j hj hij
    rw [← recover_multiplicity f hi hj hij, ← recover_multiplicity g hi hj hij, h, h, h]
  · intro h t
    rw [cutEntropy_eq_sum, cutEntropy_eq_sum]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨his, hit⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
    exact h i his j hjs fun e ↦ hjt (e ▸ hit)

theorem cutEntropy_symm (f : Equiv.Perm X) (s t : Finset X) :
    cutEntropy f.symm s t = cutEntropy f s t := by
  apply (cutEntropy_eq_iff _ _ s).mpr _ t
  intro i _ j _ _
  simp only [multiplicity, Equiv.symm_apply_eq]
  simp [eq_comm, add_comm]

/-- A change of placement preserving the window's undirected multiplicities preserves entropy. -/
theorem renyiTwo_map (f : Equiv.Perm X) (g : Equiv.Perm Y) (e : X ↪ Y)
    {A B : Finset X} (h : Disjoint A B)
    (he : ∀ i ∈ A, ∀ j ∈ B, multiplicity g (e i) (e j) = multiplicity f i j) :
    renyiTwo (tensor g (A.map e) (B.map e)) = renyiTwo (tensor f A B) := by
  rw [renyiTwo_eq_sum g (by simpa using h), renyiTwo_eq_sum f h]
  simp only [Finset.sum_map]
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ he i hi j hj

end

end TDCSG.PermutationWires
